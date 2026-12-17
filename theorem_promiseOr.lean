/-
Description: This file proves the parity lower bound argument as given in Beals et al.
Date: Fall 2026
Code author: Chuck Garcia

AI usage disclosure: AI usage was limited to Mathlib statement search via https://leansearch.net/,
symbol renaming, occasional parsing/explaining Lean error logs (Lean's error handling
is very unhelpful in its current state), and, finally, sporadic Google AI usage for various
Lean 4 mechanics questions. All other areas, unless otherwise indicated, were written
by me.
-/

import Mathlib.InformationTheory.Hamming
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.Topology.Continuous
import MyProject.symmetrization
import MyProject.AlternatingSignImpliesRoots

import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Data.Real.Basic
import Mathlib.Order.Basic

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Order.Filter.Extr
import Mathlib.Topology.Order.Compact
import Mathlib.Data.Real.Sqrt



noncomputable section

noncomputable def promise {n : ℕ} (x : Fin n → ℝ) : ℝ :=
  if hammingNorm x = 0 then
    0
  else if hammingNorm x = 1 then
    1
  else
    -1

/- A multivariate polynomial is said to approximate parity if it differs by no more than 1/3
on all bit strings.
-/
structure mvexact_promise_or {n : ℕ}
    (p : MvPolynomial (Fin n) ℝ) : Prop where
  -- If x is a bit string and x ∈ dom (f), then
  -- TODO: Rewrite the or statement for an abstraction of dom (f)
  exact : ∀ x : Fin n → ℝ,
    (∀ i, (x i = 0 ∨ x i = 1)) ∧ (hammingNorm x = 0 ∨ hammingNorm x = 1) →
    MvPolynomial.eval x p = promise x
  -- p is always a bounded polynomial
  bounded : ∀ x : Fin n → ℝ,
    MvPolynomial.eval x p ≤ 1 ∧ 0 ≤ MvPolynomial.eval x p

variable (n : ℕ)

/- A multivariate polynomial is said to approximate parity if it differs by no more than 1/3
on all bit strings.
-/
structure mvapproximates_promise_or {n : ℕ}
    (p : MvPolynomial (Fin n) ℝ) : Prop where
  -- If x is a bit string and x ∈ dom (f), then
  -- TODO: Rewrite the or statement for an abstraction of dom (f)
  approx : ∀ x : Fin n → ℝ,
    (∀ i, (x i = 0 ∨ x i = 1)) ∧ (hammingNorm x = 0 ∨ hammingNorm x = 1) →
    |MvPolynomial.eval x p - promise x| ≤ (1 / 3 : ℝ)
  -- p is always a bounded polynomial
  bounded : ∀ x : Fin n → ℝ,
    MvPolynomial.eval x p ≤ 1 ∧ 0 ≤ MvPolynomial.eval x p

/- A univariate polynomial is said to approximate parity if it differs by no more than 1/3
on all bit strings.
-/
structure uapproximates_promise_or {n : ℕ}
    (q : Polynomial ℝ) : Prop where
  -- If x is a bit string and x ∈ dom (f), then
  -- TODO: Rewrite the or statement for an abstraction of dom (f)
  approx : ∀ x : Fin n → ℝ,
    (∀ i, (x i = 0 ∨ x i = 1)) ∧ (hammingNorm x = 0 ∨ hammingNorm x = 1) →
    |Polynomial.eval (∑ i, x i) q - promise x| ≤ (1 / 3 : ℝ)
  -- q is always a bounded polynomial
  bounded : ∀ x : Fin n → ℝ,
    (∀ i, (x i = 0 ∨ x i = 1)) → 0 ≤ Polynomial.eval (∑ i, x i) q ∧ Polynomial.eval (∑ i, x i) q ≤ 1

variable (p : Polynomial ℝ)
variable (hab : (0:ℝ) < (1:ℝ))

#check Polynomial.continuous


def bounded (f : ℝ → ℝ) (n : ℕ) := ∀ x ∈ Set.Icc (0 : ℕ) n, f (x : ℝ) ∈ Set.Icc 0 1

/- Corollary of Markov's inequality -/
axiom markov_inequality_cor
  /- Given -/
  {c : ℝ}
  (p : Polynomial ℝ)
  (n : ℕ)
  (max_val : c ∈ Set.Icc (α := ℝ) 0 n)

  /- Assumptions -/
  (hp_bounded : ∀ x : Fin n → ℝ, (∀ i, (x i = 0 ∨ x i = 1)) → 0 ≤ Polynomial.eval (∑ i, x i) q ∧ Polynomial.eval (∑ i, x i) q ≤ 1)
  (hp_max_val : IsMaxOn p.derivative.eval (Set.Icc 0 n) c)

  /- Conclusion -/
  : p.natDegree ≥ √((n*(q.derivative.eval c))/(1 + (q.derivative.eval c))) := by sorry

  -- have : (∀ α ∈ Set.Icc 0 (n : ℝ), f α ∈ Set.Icc (-β) (β + 1))
  /- By Lemma 1, we have f(a) ∈ [−f′(c)/2, 1 + f′(c)/2] for a ∈ [0,n]. -/

  /- By Markov brothers' inequality, deg(f) ≥ √(f(x)′/m_sec) for any x ∈ [0, n]. -/

  /- Therefore, put m_sec = (1 + f′(c))/n, and thus deg(f) ≥ √(n·f′(c)/(1 + f′(c))). This completes the proof. ■ -/

/- If P is a polynomial such that P approximates Promise Or, then P has degree at
least √n/2. -/
theorem main_promise_or_lower_bound
  /- Given -/
  (n : ℕ)
  (P : MvPolynomial (Fin n) ℝ)

  /- Assumptions -/
  (hn : 1 ≤ n)
  (hsym : MvPolynomial.IsSymmetric P)
  (hml : P ∈ MvPolynomial.restrictDegree (Fin n) ℝ 1)
  (hp : mvapproximates_promise_or P) :

  /- Conclusion -/
  √n/2 ≤ P.totalDegree := by

  /- Since P is a multilinear, symmetric multivariate polynomial, by the Minsky-Papert
  lemma, we obtain q ∈ ℝ[X] such that q agrees with P on Boolean inputs and such that
  deg(q) ≤ deg(P).
  -/
  obtain ⟨q, hq_eq_p, hq_deg_leq_p⟩ := mlsym_exists_univariate n P hsym hml

  /-
  Since q is a univariate polynomial that agrees with P on all bit strings, we get
  that q also approximates promise or.
  -/
  have hqapprox : uapproximates_promise_or (n := n) q := by
    constructor
    · intro x hx
      rw [hq_eq_p x hx.left]
      exact hp.approx x hx
    · intro x hx
      rw [hq_eq_p x hx]
      have hb := hp.bounded x
      exact ⟨hb.right, hb.left⟩

  /- dq/dx (x) obtains a maximum on the interval [0, n]; call it c. -/
  have h_is_nonempty : (Set.Icc 0 (n:ℝ)).Nonempty := by refine ⟨0, le_refl 0, ?_⟩; positivity
  obtain ⟨c, hc_in_set, hc_is_max⟩ := IsCompact.exists_isMaxOn (α := ℝ)
                                                               (β := ℝ)
                                                               (s := Set.Icc 0 (n:ℝ))
                                                               (hs := isCompact_Icc)
                                                               (ne_s := h_is_nonempty)
                                                               (f := q.derivative.eval)
                                                               (hf := q.derivative.continuousOn)

  /- Therefore, by the Markov brothers' inequality, the q degree is bounded below
  by this maximum c. -/
  have q_deg_lower_bound_mkv : q.natDegree ≥ √(n * (q.derivative.eval c) / (1 + (q.derivative.eval c))) :=
                          markov_inequality_cor (c := c)
                                                (p := q)
                                                (n := n)
                                                (max_val := hc_in_set)
                                                (hp_bounded := hqapprox.bounded)
                                                (hp_max_val := hc_is_max)
  have hab : 0 < (1 : ℝ) := by norm_num

  /- Moreover, a lower bound on c is given by the mean value theorem. In particular,
  let's prove c ≥ 1/3. -/
  have hc_lower_bound : q.derivative.eval c ≥ 1/3 := by

    /- By the mean value theorem, there is α ∈ ℝ such that 0 < α < 1 and α satisfies f′(α) = f(1) - f(0). -/
    obtain ⟨α, hα⟩ := exists_deriv_eq_slope (f:= q.eval)
                                            (hab:= hab)
                                            (hfc := q.continuousOn (s := Set.Icc 0 1))
                                            (hfd := q.differentiableOn (s := Set.Ioo 0 1))


    /- But the derivative at α is bounded below by ⅓: p′(α) ≥ ⅓ -/
    have deriv_lower_bound : deriv (fun x ↦ Polynomial.eval x q) α ≥ 1/3 := by

      /- By definition of approximating q, we get q(0) ≤ ⅓ and q(1) ≥ ⅔. -/
      have hq_upper : Polynomial.eval 0 q ≤ 1/3 := by
        obtain ⟨approx, bounded⟩ := hqapprox

        let fz := fun x : Fin n => (0 : ℝ)
        have := approx fz
        have t1 : (∀ (i : Fin n), fz i = 0 ∨ fz i = 1) := by intro i; left; rfl
        have t2 : (hammingNorm fz = 0) := by   simp [hammingNorm, fz]
        have t4 := this ⟨t1, Or.inl t2⟩
        have t3 : ∑ i, fz i = 0 := by simp [fz]
        rw [t3] at t4
        rw [promise] at t4
        rw [ite_eq_left ?_] at t4
        simp at t4
        have t5 := (bounded fz t1).right
        rw [t3] at t5
        rw [abs_le] at t4
        simp
        exact t4.right
        exact t2

      have hq_lower : Polynomial.eval 1 q ≥ 2/3 := by sorry

      simp only [sub_zero, div_one] at hα

      /- Since q(0) ≤ ⅓ and q(1) ≥ ⅔, we get that q(1) - q(0) ≥ ⅓. -/
      have hq_bound : Polynomial.eval 1 q - Polynomial.eval 0 q ≥ 1/3 := by sorry -- Use a transitive statement here
      have ⟨h1, h2⟩ := hα
      rw [h2]
      exact RCLike.ofReal_le_ofReal.mp hq_bound

    /- Expand the definition of maximum of the derivative on interval [0,n]-/
    rw [isMaxOn_iff] at hc_is_max

    /- Since α ∈ (0, 1), we get  that  α ∈ [0,n]-/
    have t2 : α ∈ Set.Ioo 0 1 → α ∈ Set.Icc 0 (n : ℝ) := by
      intro hα
      have hn_real : (1 : ℝ) ≤ (n : ℝ) := by
        rw [← Nat.cast_one]
        exact Nat.cast_le.mpr hn
      constructor
      exact le_of_lt hα.left
      exact le_trans (le_of_lt hα.right) hn_real


    /-Since α in interval [0,n] then the derivative must be bigger: f′(α) ≤ f′(c) -/
    have t3 := hc_is_max α (t2 hα.left)
    rw [← Polynomial.deriv q] at t3
    nth_rw 1 [ge_iff_le]
    rw [ge_iff_le] at deriv_lower_bound

    calc
      1 / 3 ≤ deriv (fun x ↦ Polynomial.eval x q) α := by exact deriv_lower_bound
      _ ≤ Polynomial.eval c (Polynomial.derivative q) := by exact t3


  have main : Real.sqrt (↑n * Polynomial.eval c (Polynomial.derivative q) / (1 + Polynomial.eval c (Polynomial.derivative q))) ≥
      Real.sqrt ((↑n * (1/3)) / (1 + 1/3)) := by
    have h : (1/3 : ℝ) ≤ Polynomial.eval c (Polynomial.derivative q) := by
      linarith
    apply Real.sqrt_le_sqrt
    apply (div_le_div_iff₀ (by norm_num) (by linarith)).2
    have := mul_le_mul_of_nonneg_left h
      (show (0 : ℝ) ≤ (n : ℝ) by positivity)
    nlinarith

  /- Simplify fractions -/
  norm_num only at main
  field_simp at main
  norm_num at main

  /- Show sqrt of 4 is 2 -/
  rw [← one_div_mul_eq_div √4 √↑n] at main
  rw [show 1/Real.sqrt 4 = 1/2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num]; simp] at main
  rw [one_div_mul_eq_div 2 √↑n] at main

  /- Conclude the proof with transitivity of inequalities -/
  calc
    √↑n / 2 ≤ √(↑n * Polynomial.eval c (Polynomial.derivative q) / (1 + Polynomial.eval c (Polynomial.derivative q))) := by exact main
    _ ≤ ↑q.natDegree := by exact q_deg_lower_bound_mkv
    _ ≤ P.totalDegree := by simpa using hq_deg_leq_p
