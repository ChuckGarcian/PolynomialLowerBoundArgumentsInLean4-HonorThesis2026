import Mathlib.Tactic.Rify
import Mathlib.InformationTheory.Hamming
import Mathlib.RingTheory.MvPolynomial.Basic

import Mathlib.Topology.Continuous
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.Order.Compact

import Mathlib.Data.Real.Sqrt
import Mathlib.Data.Real.Basic

import Mathlib.Order.Basic
import Mathlib.Order.Filter.Extr

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Polynomial

import PromiseOR.Symmetrization.minsky_papert_symmetrization
import PromiseOR.Approximation.markov_brothers_corollary
import PromiseOR.LowerBoundProofs.definitions


/-
Description: This file proves the Promise-OR lower bound argument.
Date: Fall 2026
Code author: Chuck Garcia

AI usage disclosure: AI usage was limited to Mathlib statement search via https://leansearch.net/,
symbol renaming, occasional parsing/explaining Lean error logs (Lean's error handling
is very unhelpful in its current state), and, finally, sporadic Google AI usage for various
Lean 4 mechanics questions. All other areas, unless otherwise indicated, were written
by me.

-/

/- Let α ∈ ℝ, such that α equals some natural number less than n. Then there is a
bit string whose hamming weight equals α. -/
@[simp, aesop safe apply]
lemma exists_func_eq_hamming_weight
  {n : ℕ}
  (α : ℝ)
  (hα : α ∈ ints_n n)
  : ∃ x : Fin n → ℝ, (∀ i : Fin n, x i = 0 ∨ x i = 1) ∧ hammingNorm x = α := by

    /- Since α is in ints_n, there is a natural number less than n equal to a. -/
    obtain ⟨a, ha⟩ := hα
    rw[ha.right]

    /- There exists a set of indices whose size is equal to a . -/
    obtain ⟨S, -, hS⟩ := Finset.exists_subset_card_eq  (show a ≤ (Finset.univ : Finset (Fin n)).card by aesop)

    /- Construct a bit vector that puts one for every index in S and zero otherwise. -/
    let xvec := fun i => if i ∈ S then (1 : ℝ) else 0
    refine ⟨xvec, ?_⟩

    /- The vector has only 1's and 0's by construction. -/
    constructor; intro i; aesop; grind

    /- The one norm of this vector is equal to the cardinality of S, which is exactly 'a'.
    This completes the proof. -/
    rw[hammingNorm]; norm_cast; unfold xvec; aesop

/-
Helper lemma: Let P be a multivariate polynomial that approximates PromiseOr and let Q be a
single variable polynomial that P reduces too (P and Q are equal on boolean strings),
then Q also approximates Promise-OR. -/
@[simp]
lemma polynomial_approximation_reduction  {n : ℕ} {hn : 1 ≤ n}
    /- Givens -/
    {P: MvPolynomial (Fin n) ℝ}
    {Q : Polynomial ℝ}

    /- Assumptions -/
    (hp : P ∈ symm_mln_vector_space n)
    (hp_approx : mvapproximates_promise_or P)
    (hequality : ∀ x : Fin n → ℝ,
          (∀ i, x i = 0 ∨ x i = 1) →
              Q.eval (hammingNorm x : ℝ) = P.eval x)

    /- Conclusion -/
    : uapproximates_promise_or (n:=n) Q := by

    constructor

    /- First let's show that Q approximates PromiseOr. -/
    · apply And.intro

      /- Case: Q(0) ≤ ⅓ -/
      · /- There is a bit string that has hamming weight 0. -/
        obtain ⟨ze_fn, hze_bits, hze_norm⟩ := exists_func_eq_hamming_weight (n:= n) 0 (by refine ⟨0, ?_⟩; aesop)
        norm_cast at hze_norm

        /- (1) P equals Q on bit string 'ze_fn'. -/
        specialize hequality ze_fn hze_bits

        /- (2) But P approximates PromiseOr. -/
        have main := hp_approx.approx ze_fn ⟨hze_bits, Or.inl hze_norm⟩

        /- By (1) (2), therefore Q approximates promiseOR. -/
        rw [← hequality] at main

        /- Promise Or is 0 for input 0. -/
        unfold promise at main
        aesop
        grind

      /- Case: Q(1) ≤ ⅔ -/
      · /- There is a bit string that has hamming weight 1. -/
        obtain ⟨ze_fn, hze_bits, hze_norm⟩ := exists_func_eq_hamming_weight (n := n) 1 (by refine ⟨1, ?_⟩; aesop)
        norm_cast at hze_norm

        /- (1) P equals Q on bit string 'ze_fn'. -/
        specialize hequality ze_fn hze_bits

        /- (2) But P approximates PromiseOr. -/
        have main := hp_approx.approx ze_fn ⟨hze_bits, Or.inr hze_norm⟩

        /- By (1) (2), therefore Q approximates promiseOR. -/
        rw [← hequality] at main

        /- Promise Or is 0 for input 0. -/
        unfold promise at main
        aesop; grind


    /- Now let's show since P is bounded, so is Q. -/
    · intro α hα

      obtain ⟨hp_approx, hp_bounded⟩ := hp_approx
      obtain ⟨xvec, xvec_bits, x_eq_α⟩ := exists_func_eq_hamming_weight α hα

      specialize hequality xvec xvec_bits
      specialize hp_bounded xvec xvec_bits

      rw[← hequality] at hp_bounded
      rw[x_eq_α] at hp_bounded
      exact hp_bounded


noncomputable section

variable (n : ℕ)

/- If P is a symmetric-multilinear polynomial such that P approximates
Promise-OR, then P has degree at least √n/2. -/
theorem main_promise_or_lower_bound
  /- Given -/
  {n : ℕ}
  {P : MvPolynomial (Fin n) ℝ}

  /- Assumptions -/
  (hn : 1 ≤ n)
  (hp : P ∈ symm_mln_vector_space n)
  (hp_approx : mvapproximates_promise_or P) :

  /- Conclusion -/
  √n/2 ≤ P.totalDegree := by

  /- FACT 1: Since P is a multilinear, symmetric multivariate polynomial, by the
  Minsky-Papert lemma, we obtain Q ∈ ℝ[X] such that Q agrees with P on Boolean
  inputs and such that deg(Q) ≤ deg(P). -/
  obtain ⟨Q, hsymm_uni⟩ := mlsym_exists_univariate hp
  have FACT1_q_deg_lower_bound_p : Q.natDegree ≤ P.totalDegree := hsymm_uni.degree_lower_bound

  /- Moreover, since P is bounded and approximates PromiseOR, Q is bounded and
  approximates PromiseOR. -/
  obtain ⟨hq_approx, hq_bounded⟩ := polynomial_approximation_reduction (hn := hn)
                                                                       (hp := hp)
                                                                       (hp_approx := hp_approx)
                                                                       (hequality := hsymm_uni.equality)

  /- The derivative magnitude of the polynomial function of Q, |dQ/dx (x)|,
  obtains a maximum on the interval [0, n]; call it c. -/
  let dQ_dx :=  Q.derivative.eval
  obtain ⟨c, hc_in_set, hc_is_max⟩ := IsCompact.exists_isMaxOn (α    := ℝ)
                                                               (β    := ℝ)
                                                               (s    := Set.Icc 0 n)
                                                               (hs   := isCompact_Icc)
                                                               (ne_s := by refine ⟨0, le_refl 0, ?_⟩; positivity)
                                                               (f    := |dQ_dx|)
                                                               (hf   := by apply ContinuousOn.abs; exact Q.derivative.continuousOn)

  /- FACT 2: Therefore, by the Markov brothers' inequality corollary, the
  degree of Q is bounded below by this maximum c. -/
  have FACT2_q_deg_lower_bound_mkv : Q.natDegree ≥ √((n * |dQ_dx c|) / (1 + |dQ_dx c|)) :=
                                markov_inequality_cor (hp_bounded   := hq_bounded)
                                                      (hc_arg       := hc_in_set)
                                                      (hc_is_max    := hc_is_max)

  /- FACT3: Now, let's show lower bound on markov corollary.-/
  have FACT3_hc_lower_bound : √ (n * |dQ_dx c| / (1 + |dQ_dx c|)) ≥ √n / 2  := by

    /- Observe, a lower bound on |dQ/dx (c)| is given by the mean value theorem.
      Namely, |dQ/dx (c)| ≥ 1/3.-/
    have hc_lower_bound : |dQ_dx (c)| ≥ 1/3 := by

      /- In particular, by mean value theorem, there is α ∈ ℝ such that
      0 < α < 1 and α satisfies dQ/dx (α) = Q(1) - Q(0). -/
      obtain ⟨α, hα⟩ := exists_deriv_eq_slope (f := Q.eval)
                                              (hab := by norm_num)
                                              (hfc := Q.continuousOn (s := Set.Icc 0 1))
                                              (hfd := Q.differentiableOn (s := Set.Ioo 0 1))


      /- Moreover, since Q approximates PromiseOR, dQ/dx (α) ≥ ⅔ - ⅓ = ⅓. -/
      have deriv_lower_bound : |dQ_dx α| ≥ 1/3 := by aesop; grind

      /- But the maximum maginitude of the derivative is atleast bigger. -/
      have α_upper_bound : |dQ_dx α| ≤ |dQ_dx c| := by

        /- Since α is in interval [0,n], and since c is the value which maximizes
        the derivative magnitude, we must have that |dQ/dx (α)| ≤ |dQ/dx (c)|. -/
        rw [isMaxOn_iff] at hc_is_max
        specialize
              hc_is_max α (show α ∈ Set.Icc 0 (n : ℝ) by
                                repeat (first | rify at hn | linarith | aesop ))
        exact hc_is_max

      /- Therefore, |dQ/dx (c)| ≥ 1/3. -/
      calc
        1/3 ≤ |dQ_dx α|    := deriv_lower_bound
        _   ≤ |dQ_dx c|    := α_upper_bound

    /- Thus, the markov brother's corollary quantity is lower bounded by √n /2 -/
    calc
      _  =  √(n * |dQ_dx c| / (1 + |dQ_dx c|))   := by rfl
      _  =  √(n - n / (1 + |dQ_dx c|))           := by field_simp; ring_nf
      _  ≥  √(n - n / (1 + 1 / 3 ))              := by grw[hc_lower_bound]
      _  ≥  √(n/4)                    := by grind
      _  ≥  √n / 2                    := by norm_num
                                            field_simp
                                            rw [show (4 : ℝ) = 2 ^ 2 by norm_num];
                                            grw[Real.sqrt_sq (x:=2) (by norm_num)]

  /- Putting this all together, we get the claim. -/
  calc
    √n / 2   ≤  √ (n * |dQ_dx c| / (1 + |dQ_dx c|)) := by simpa using FACT3_hc_lower_bound
    _        ≤ Q.natDegree                          := by simpa using FACT2_q_deg_lower_bound_mkv
    _        ≤ P.totalDegree                        := by simpa using FACT1_q_deg_lower_bound_p


/-
#print axioms

Hey Will!

Apologies, just saw this. Thanks for doing that :)! And Merry Christmas and Happy
New Year to you.

I wanted to touch base. I never heard from Dr. Chaterjee and am still assuming
I need to submit. I have completely polished and finished the code base,
particularly for promiseOr.

Most notably, I implemented a proof that shows the symmetric multilinear polynomials are a vector space with a basis given by
the elementary symmetric polynomials. I started work on this part shortly after
my defense, about three weeks ago. It was motivated by filling in a lemma that

we had initially said would be okay to keep as axiomatic, namely that multilinear
symmetric polynomials can always be written as a linear combination of the
elementary symmetric polynomials -- a necessary prequest to invoke minksey-papert.
One of the main reasons I originally hadn't done it is because it seemed to
require some deeper algebraic results, in particular the fundamental theorem of
elementary symmetric polynomials (a more general statement about composition on
any symmetric polynomial) and also because it is somehwat seemlingly trivial
and obvious fact.

It turns out there's actually a nice linear algebraic approach that works in this
special case, where we also have the condition of multilinearity. I ended up
formalizing the stronger fact that not only can they be expanded into the
elementary symmetric polynomials, but the elementary symmetric polynomials in
n variables form a basis for the vector space of all symmetric multilinear
polynomials. Also as a interesting connection, this proof is seemignly analgous
to the symmetric subspace proof with type vectors and count vectors
(here they called homogenous components and monomial degree).

Then from there, the expansion lemma falls out for free. I think this is really
cool haha.

Here is a link to an image of the lemma dependency graph of the completed PromiseOR
to see how it all comes together.


This completes everything I wanted to finish on the code base and hope to
finally finish the writeup by adding in the vector space basis proof.






In septemebr when we last discussed symmetrizaiton, and
the last time I worked on symmetrization formalization before thanksgiving, we
agreed I can it as an axom that symmetric-multlinear polynomials can be expanded as
a sum over the elementary polynomials -- this fact is necessary for minksey
papert symmetrization~~as it's argument relies on the fact that an elementary-symmetric
polynomial, when it is multilinear~~.
-/
