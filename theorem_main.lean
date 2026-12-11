/-
Description: This file proves the parity lower bound argument as given in Beals et al.
Date: Fall 2026
Code author: Chuck Garcia

AI usage disclosure: AI usage was limited to mathlib statement search via https://leansearch.net/,
 symbol renaming, ocasional parsing/explaining Lean error logs (Lean's error handling
is very unhelpful in its current state), and, finally, sporadic Google AI usage for various
Lean 4 mechanics questions. All other areas, unless otherwise indicated, where written
by me.
-/
import Mathlib.InformationTheory.Hamming
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.Topology.Continuous


import MyProject.multlinear_symmetric
import MyProject.AlternatingSignImpliesRoots

noncomputable section

/- Parity -/
def parity {n : ℕ} (x : Fin n → ℝ) : ℝ :=
  (((hammingNorm x) % 2 : ℕ) : ℝ)

/- A multivariate polynomial is said to approximate parity if it differs by no more than 1/3
on all bit strings.
-/
structure mvapproximates_parity {n : ℕ}
    (p : MvPolynomial (Fin n) ℝ) : Prop where
  approx : ∀ x : Fin n → ℝ,
    (∀ i, x i = 0 ∨ x i = 1) →
    |MvPolynomial.eval x p - parity x| ≤ (1 / 3 : ℝ)

variable (n : ℕ)

/- A univariate polynomial is said to approximate parity if it differs by no more than 1/3
on all bit strings.
-/
structure uapproximates_parity {n : ℕ}
    (q : Polynomial ℝ) : Prop where
  approx : ∀ x : Fin n → ℝ,
    (∀ i, x i = 0 ∨ x i = 1) →
    |Polynomial.eval (∑ i, x i) q - parity x| ≤ (1 / 3 : ℝ)


/- Let q be a polynomial that approximates parity. There exists a continous function that also -/
theorem translate_q_to_continous_func_with_alternating_behavior
  (n : ℕ)
  (q : Polynomial ℝ)
  (hp: uapproximates_parity q (n:= n))
  :
    ∃ f : ℝ → ℝ,
      Continuous f ∧
      (∀ x : Fin (n + 1),
        q.eval (x : ℝ) = f x) ∧
      (∀ x : Fin (n + 1),
        IsRootAlternatingSign f x) := by sorry


/- If P is a polynomial such that P approximates Parityₙ, then P has degree at
least n. -/
theorem main_parity_lower_bound
  /- Given -/
  (n : ℕ)
  (P : MvPolynomial (Fin n) ℝ)

  /- Assumptions -/
  (hn : 1 ≤ n)
  (hsym : MvPolynomial.IsSymmetric P)
  (hml : P ∈ MvPolynomial.restrictDegree (Fin n) ℝ 1)
  (hp : mvapproximates_parity P) :

  /- Conclusion -/
  n ≤ P.totalDegree := by

  /- Since P is a multilinear, symmetric multivariate polynomial, by the Minsky-Papert
  lemma, we obtain q ∈ ℝ[X] such that q agrees with P on Boolean inputs and such that
  deg(q) ≤ deg(P).
  -/
  obtain ⟨q, hq⟩ := mlsym_exists_univariate n P hsym hml
  have hqdeg : q.natDegree ≤ P.totalDegree := by
    let fz := fun x : Fin n => (0 : ℝ)
    have t1 : ∀ i : Fin n, fz i = 0 ∨ fz i = 1 := by
      intro i
      left
      rfl
    exact (hq fz t1).right

  /-
  Since q is a univariate polynomial that agrees with P on all bit strings, we get
  that q also approximates parity.
  -/
  have hqapprox : uapproximates_parity (n := n) q := by
    constructor
    intro x hx
    rw [(hq x hx).left]
    exact hp.approx x hx


  -- [nov: add note: below obtain a polynomial-function from g]

  /- Since q is a univariate polynomial that approximates parity, we get f: ℝ → ℝ such that
  f is continous and satisfies f(x) = q(x) for each x ∈ [0,n]
  -/
  obtain ⟨f, hf_cont, hf_eq, hf_alt⟩ := translate_q_to_continous_func_with_alternating_behavior n q hqapprox

  /-
  Since f is a continous function with alternating behavior, we get set S ⊆ [0,n] that |S| = n and satisfies
  f(x) = 0 for each x ∈ S.
  -/
  obtain ⟨S, hS⟩ :=
    alternatingSignRootTheorem f hf_cont n hn hf_alt

  /- Since f (x) = 0 for each x ∈ S and since f(x) = q(x) for each x ∈ [0,n]
  we get that q(x) = 0 for each x ∈ S -/
  have hqroots : ∀ x ∈ S, Polynomial.eval x q = 0 := by sorry

  /- Since q(x) = 0 for each x ∈ S, we get deg(q) ≥ |S| -/
  have hfinite_roots :
      ∃ Z : Finset ℝ, Z.card = n ∧ Z.val ⊆ q.roots := by sorry
  obtain ⟨Z, hZcard, hZroots⟩ := hfinite_roots
  obtain hroot_bound :=
    Polynomial.card_le_degree_of_subset_roots hZroots

  /- Since |S| = n and deg(q) ≥ |S| we get that deg (q) ≥ n -/
  obtain hnq : n ≤ q.natDegree := by omega

  /- Since n ≤ deg (q) and deg (q) ≤ deg (p) we get that n ≤ deg (p) -/
  obtain hresult := le_trans hnq hqdeg

  /- This concludes the proof. ▪ -/
  assumption
