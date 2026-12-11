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
import MyProject.multlinear_symmetric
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

variable (n : ℕ)

def bounded' (q : Polynomial ℝ) (n : ℕ) := ∀ x : Fin n → ℝ, (∀ i, (x i = 0 ∨ x i = 1)) → 0 ≤ Polynomial.eval (∑ i, x i) q ∧ Polynomial.eval (∑ i, x i) q ≤ 1

-- ∀ x : Fin n → ℝ, (∀ i, (x i = 0 ∨ x i = 1)) → 0 ≤ Polynomial.eval (∑ i, x i) q ∧ Polynomial.eval (∑ i, x i) q ≤ 1

def bounded (f : ℝ → ℝ) (n : ℕ) := ∀ x ∈ Set.Icc (0 : ℕ) n, f (x : ℝ) ∈ Set.Icc 0 1

def m_sec (f : ℝ → ℝ) (i y : ℝ) := (f i - f y) / (i - y)

def ints_n (n : ℕ) : Set ℝ := fun (x : ℝ) => ∃ k : ℕ, k ≤ n ∧ x = (k : ℝ)

variable (x : ℝ)

#check Int.floor x

example : ∃ a : ℤ, (a : ℝ) ≤ x ∧ x < (a : ℝ) + 1 := by
  refine ⟨Int.floor x, ?_, ?_⟩
  exact Int.floor_le x
  exact Int.lt_floor_add_one x

#check abs_of_pos

example (a b c : ℝ)
      (h2 : 0 < a - b)
      : |a - b| = a - b := by exact abs_of_pos h2

example (x a b : ℝ) (hax : a > x) (hax2 : a - x < b) (hx : x > 0) : |a - x| := by positivity
example (x : ℝ) (hx : x > 0) : 0 ≤ ⌊x⌋ := by positivity

/- First, let's show there is an integer in {0, 1, …, n} that is at most 1/2 away from w. -/
  -- obtain ⟨j, hj, hj_le_1_2⟩ := show ∃ i ∈ ints_n n, |i - w| ≤ 1/2 by

lemma helper'
      (w : ℝ)
      (hw : w ∈ Set.Icc 0 (n : ℝ))
      (h_ne : ∀ i ∈ ints_n n, i ≠ w)
      : ∃ i ∈ ints_n n, |i - w| ≤ 1/2 := by

      /- Expand definitions on w. -/
      rw [Set.mem_Icc] at hw
      obtain ⟨hw_le_ze, hw_le_n⟩ := hw

      have hw_ne_ze : 0 < w := by
        specialize h_ne 0
        rw [show 0 ∈ ints_n n ↔ ∃ k : ℕ, k ≤ n ∧ 0 = (k : ℝ) by rfl] at h_ne
        have : ∃ k ≤ n, 0 = (k : ℝ) := ⟨0, Nat.zero_le n, Nat.cast_zero.symm⟩
        specialize h_ne this
        rw [ne_iff_gt_or_lt] at h_ne
        rcases h_ne with h_lt | h_gt
        · linarith
        · assumption

      /- Floor helper hypotheses -/
      have hfloor_le_w : (⌊w⌋ : ℝ) ≤ w := by exact Int.floor_le w
      have hfloor_addone_w : w < (⌊w⌋ : ℝ) + 1 := Int.lt_floor_add_one w
      have hfloor_pos : 0 ≤ ⌊w⌋ := by positivity
      have hfloor_in_ints_n : (⌊w⌋ : ℝ) ∈ ints_n n := by sorry
      have hfloorsec_in_ints_n : (⌊w⌋ + 1 : ℝ) ∈ ints_n n := by sorry

      /- Let's split into cases depending on whether the fractional part of w is at most 1/2 or bigger. -/
      by_cases h : w - ⌊w⌋ ≤ 1/2

      /- Assume the fractional part of w is no more than 1/2. -/
      case pos =>

        /- Let's show that ⌊w⌋ satisfies the claim. -/
        refine ⟨⌊w⌋, ?_, ?_⟩
        exact hfloor_in_ints_n
        rw [abs_sub_comm (↑⌊w⌋) w]
        have hwflrw_diff_ge_ze : 0 < w - ⌊w⌋ := by sorry
        rw [show |w - ⌊w⌋| = w - ⌊w⌋ by exact abs_of_pos hwflrw_diff_ge_ze]
        exact h

      case neg =>
        /- Let's show that ⌊w⌋ satisfies the claim. -/
        refine ⟨⌊w⌋ + 1, ?_, ?_⟩
        exact h_max_fprimeoorsec_in_ints_n

        sorry

lemma helper
      (w : ℝ)
      (hw : w ∈ Set.Icc 0 (n : ℝ))
      (h_ne : ∀ i ∈ ints_n n, i ≠ w)
      : ∃ i ∈ ints_n n, |i - w| < 1/2 := by

      /- Expand definitions on w. -/
      rw [Set.mem_Icc] at hw
      obtain ⟨hw_le_ze, hw_le_n⟩ := hw

      have hw_ne_ze : 0 < w := by
        specialize h_ne 0
        rw [show 0 ∈ ints_n n ↔ ∃ k : ℕ, k ≤ n ∧ 0 = (k : ℝ) by rfl] at h_ne
        have : ∃ k ≤ n, 0 = (k : ℝ) := ⟨0, Nat.zero_le n, Nat.cast_zero.symm⟩
        specialize h_ne this
        rw [ne_iff_gt_or_lt] at h_ne
        rcases h_ne with h_lt | h_gt
        · linarith
        · assumption

      /- Floor helper hypotheses -/
      have hfloor_le_w : (⌊w⌋ : ℝ) ≤ w := by exact Int.floor_le w
      have hfloor_addone_w : w < (⌊w⌋ : ℝ) + 1 := Int.lt_floor_add_one w
      have hfloor_pos : 0 ≤ ⌊w⌋ := by positivity
      have hfloor_in_ints_n : (⌊w⌋ : ℝ) ∈ ints_n n := by sorry
      have hfloorsec_in_ints_n : (⌊w⌋ + 1 : ℝ) ∈ ints_n n := by sorry

      /- Let's split into cases depending on whether the fractional part of w is at most 1/2 or bigger. -/
      by_cases h : w - ⌊w⌋ ≤ 1/2

      /- Assume the fractional part of w is no more than 1/2. -/
      case pos =>

        /- Let's show that ⌊w⌋ satisfies the claim. -/
        refine ⟨⌊w⌋, ?_, ?_⟩
        exact hfloor_in_ints_n
        rw [abs_sub_comm (↑⌊w⌋) w]
        have hwflrw_diff_ge_ze : 0 < w - ⌊w⌋ := by sorry
        rw [show |w - ⌊w⌋| = w - ⌊w⌋ by exact abs_of_pos hwflrw_diff_ge_ze]
        exact h

      case neg =>
        /- Let's show that ⌊w⌋ satisfies the claim. -/
        refine ⟨⌊w⌋ + 1, ?_, ?_⟩
        exact h_max_fprimeoorsec_in_ints_n


example (d c m : ℝ) (hd_pos : d ≥ 0) (hm : m > 0)
    (h : c ≤ d^2 * m) : d ≥ √(c / m) := by
  calc d = √(d ^ 2)           := (Real.sqrt_sq hd_pos).symm
    _ = √((d ^ 2 * m) / m)    := by rw [mul_div_assoc, div_self (ne_of_gt hm), mul_one]
    _ ≥ √(c / m)              := by gcongr


/- Markov brothers' inequality: If a polynomial with real coefficients p is bounded to a rectangular box,
[y₀, y₁], [x₀, x₁], then it is upper bounded by the derivative. Conversely,
how big the derivative gets is lower bounded by its degree: A polynomial in a
box can only move so fast.
-/
theorem markov_brothers_inequality
    /- Givens -/
    (p : Polynomial ℝ)
    (y₁ y₀ : ℝ)
    (x₀ x₁ : ℝ)

    /- Assumptions -/
    (hrange_interval : ∀ x ∈ Set.Icc x₀ x₁, (p.eval x) ∈ Set.Icc y₀ y₁) -- The polynomial is contained in the box (x₀, x₁) (a, b).

    -- (hdom_interval : ∀ x : ℝ, x ∈ Set.Icc x₀ x₁)

    -- (hm_sec : m_sec = (y₁ - y₀) / (x₁ - x₀)) -- Secant line from (x₀, y₀) to (x₁, y₁)

    /- Conclusions -/
    : ∀ α ∈ Set.Icc x₀ x₁, p.natDegree ≥ √(|p.derivative.eval α| * (x₁ - x₀) / (y₁ - y₀)) := by
  sorry


/- Let w be a fixed number in [0, n]. Then the maximum derivative magnitude is
   bigger than any secant line formed by w and any arbitrary integer j ∈ {0, 1, …, n}. -/
lemma max_abs_deriv_gt_secant_slopes
    /- Givens -/
    (n : ℕ)
    (f : ℝ → ℝ)
    (max : ℝ)
    (f_prime : ℝ → ℝ)
    (β : ℝ)

    /- Assumptions -/
    (hn : 1 ≤ (n : ℝ))
    (hβ_gez : β > 0)

    /- f is continuous, differentiable and bounded on [0, n]. -/
    (hf : bounded f n)
    (hfc : Continuous f)
    (hfd : Differentiable ℝ f)

    /- Fixed domain value w -/
    (w : ℝ)
    (hw : w ∈ Set.Icc 0 ↑n)
    (h : f w ∉ Set.Icc (-β) (β + 1))

    /- The maximum derivative magnitude of f -/
    (h_f_prime : f_prime = fun (x : ℝ) => deriv f x)
    (h_max_fprime : IsMaxOn (fun x => |f_prime x|) (Set.Icc 0 (n : ℝ)) max)

    : ∀ j ∈ ints_n n, |f_prime max| > |m_sec f j w| := by

    /- Assume 0 ≤ j ≤ n. -/
    intro j hj

    /- Proof that f_prime is indeed equal to the definition of the derivative of f -/
    have h_f_prime_is_deriv : ∀ x, f_prime x = deriv f x := fun x => by rw [h_f_prime]

    /- Let d denote the maximum derivative magnitude. -/
    set d := |f_prime max|

    /- Fact 1: Since d is the maximum, d is at least as big as df/dx(x)
       for 0 ≤ x ≤ n. -/
    have fact_1_d_is_max : ∀ x ∈ Set.Icc 0 (n : ℝ), d ≥ |f_prime x| := by
      intro i hi
      rw [isMaxOn_iff] at h_max_fprime
      unfold d
      specialize h_max_fprime i hi
      assumption

    replace fact_1_d_is_max : ∀ x ∈ Set.Ioo 0 ↑n, d > |f_prime x| := by sorry

    /- Fact 2: Let's prove that for i = 0, 1, …, n, there's an element in the domain of df/dx, say y,
       such that df/dx(y) equals the secant line slope formed by (i, f i) and (w, f w). -/
    have fact_2_mean_val : ∀ i ∈ ints_n n, ∃ y ∈ Set.Ioo 0 (n : ℝ), |f_prime y| = |m_sec f i w| := by
      intro i hi
      unfold m_sec

      /- Let's split into cases depending on whether i < w or i ≥ w. -/
      by_cases h : i < w

      /- Assume i < w. -/
      case pos =>

        /- Continuous and differentiable on the subset -/
        have hfc : ContinuousOn f (Set.Icc i w) := hfc.continuousOn
        have hfd : DifferentiableOn ℝ f (Set.Ioo i w) := hfd.differentiableOn

        /- By the mean value theorem applied to the case i < w -/
        obtain ⟨candidate, h_can_int, h_can⟩ := exists_deriv_eq_slope f h hfc hfd

        /- Give a witness and proof to Lean for this case. -/
        apply Exists.intro
        case w =>
          /- Take candidate to be our existence choice. -/
          exact candidate
        case h =>

          /- First, let's show that candidate is contained in (0, n) -/
          have hsub' : Set.Ioo i w ⊆ Set.Ioo 0 (n : ℝ) := by
            intro x hx
            obtain ⟨k, hk, hik⟩ := (show ∃ k : ℕ, k ≤ n ∧ i = (k : ℝ) from hi)
            have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
            exact ⟨by linarith [hx.1], by linarith [hx.2, hw.2]⟩

          /- Since (i,)(i, w) is -/
          specialize hsub' h_can_int

          /- Now, let's show our candidate solution works by showing the
             derivative evaluated at candidate equals the secant line. -/
          apply_fun abs at h_can
          specialize h_f_prime_is_deriv candidate
          apply_fun abs at h_f_prime_is_deriv
          rw [h_can] at h_f_prime_is_deriv
          refine ⟨hsub', ?_⟩

          have h : |(f w - f i) / (w - i)| = |(f i - f w) / (i - w)| := by
            calc |(f w - f i) / (w - i)|
                = |(-1 * (f i - f w)) / (-1 * (i - w))| := by congr 2 <;> ring
              _ = |(f i - f w) / (i - w)| := by rw [mul_div_mul_left _ _ (by norm_num : (-1 : ℝ) ≠ 0)]

          rw [h_f_prime_is_deriv]
          exact h

      /- Assume i ≥ w. -/
      case neg =>
        push Not at h

        /- Continuous and differentiable on the subset -/
        have hfc : ContinuousOn f (Set.Icc w i) := hfc.continuousOn
        have hfd : DifferentiableOn ℝ f (Set.Ioo w i) := hfd.differentiableOn

        /- Since w is not an integer and satisfies 0 < w < n,
           and since i is an integer and satisfies 0 ≤ i ≤ n, we can rewrite
           w ≤ i as w < i. -/
        replace h : w < i := by sorry

        /- By the mean value theorem applied to the case i ≥ w -/
        obtain ⟨candidate, h_can_int, h_can⟩ := exists_deriv_eq_slope f h hfc hfd

        have hsub' : Set.Ioo w i ⊆ Set.Ioo 0 (n : ℝ) := by sorry

        /- Give a witness and proof to Lean for this case. -/
        apply Exists.intro
        case w =>
          /- Take candidate to be our existence choice. -/
          exact candidate
        case h =>
          /- Now, let's show our candidate solution works by showing the
             derivative evaluated at candidate equals the secant line. -/
          specialize hsub' h_can_int
          apply_fun abs at h_can
          specialize h_f_prime_is_deriv candidate
          apply_fun abs at h_f_prime_is_deriv
          rw [h_can] at h_f_prime_is_deriv
          refine ⟨hsub', ?_⟩

          have h : |(f w - f i) / (w - i)| = |(f i - f w) / (i - w)| := by
            calc |(f w - f i) / (w - i)|
                = |(-1 * (f i - f w)) / (-1 * (i - w))| := by congr 2 <;> ring
              _ = |(f i - f w) / (i - w)| := by rw [mul_div_mul_left _ _ (by norm_num : (-1 : ℝ) ≠ 0)]

          /- This completes the second case. -/
          rw [h_f_prime_is_deriv]

    /- Now, let's prove the main claim. -/

    /- By Fact 2, there is a value, call it y, in the domain for which the
       derivative, df/dx, evaluates to the secant line slope magnitude formed
       by points (w, f w) and (j, f j). -/
    specialize fact_2_mean_val j hj
    obtain ⟨y_val, fact_2_mean_val, h_div_eq_msec⟩ := fact_2_mean_val

    /- By Fact 1, d is larger than df/dx evaluated at y. -/
    rw [← h_div_eq_msec]
    specialize fact_1_d_is_max y_val
    exact fact_1_d_is_max fact_2_mean_val

#check exists_deriv_eq_slope

theorem bounded_function_has_bounded_range
    /- Givens -/
    (n : ℕ)
    (f : ℝ → ℝ)
    (max : ℝ)
    (f_prime : ℝ → ℝ)
    (β : ℝ)

    /- Assumptions -/
    (hn : 1 ≤ (n : ℝ))
    (hβ_gez : β > 0)

    /- f is continuous, differentiable and bounded on [0, n]. -/
    (hf : bounded f n)
    (hfc : Continuous f)
    (hfd : Differentiable ℝ f)

    /- The maximum derivative magnitude of f -/
    (h_f_prime : f_prime = fun (x : ℝ) => deriv f x)
    (h_max_fprime : IsMaxOn (fun x => |f_prime x|) (Set.Icc 0 (n : ℝ)) max)

    /- Conclusion -/
    : β ≥ (|f_prime max|) / 2 → (∀ α ∈ Set.Icc 0 (n : ℝ), f α ∈ Set.Icc (-β) (β + 1)) := by
    -- (∃ α, (f α < - β) ∨ (f α > β + 1)) → β ≤ sSup (Set.image (fun x => |f_prime x|) (Set.Icc 0 (n : ℝ))) / 2 := by

    contrapose

    push Not

    set d := |f_prime max|
    intro h_exists
    obtain ⟨w, hw, h⟩ := h_exists

    /- Since f is in [0, 1] at every integer in [0, n] and f w is not in [-β, β + 1],
       w is not one of those integers. -/
    have h_ne : ∀ i ∈ ints_n n, i ≠ w := by
      intro i hi hiw
      rw [← hiw] at h
      apply h
      obtain ⟨h0, h1⟩ := hf (i : ℕ)
      sorry

    /- Fact 1: Let's lower bound d by any secant line formed by (w, f w) and
       any point in {(0, f 0), (1, f 1), …, (n, f n)}. -/
    have fact1_max_abs_deriv_lwr_bnd : ∀ j ∈ ints_n n, d > |m_sec f j w| := by exact max_abs_deriv_gt_secant_slopes n f max f_prime β hn hβ_gez hf hfc hfd w hw h h_f_prime h_max_fprime

    /- Fact 2: There is a point in {(0, f 0), (1, f 1), …, (n, f n)} for which the secant line
       formed with (w, f w) has a bigger slope than beta. -/
    have fact2_msec_lwr_bnd : ∃ i ∈ ints_n n, |m_sec f i w| > 2 * β := by
      unfold m_sec

      /- There is an integer in {0, 1, …, n} less than 1/2 away from w. -/
      obtain ⟨j, hj, h_denom_le⟩ := helper n w hw h_ne

      /- The numerator is bigger than beta. -/
      have h_num_ge : |f j - f w| > β := by sorry
        -- rw [abs_of_pos ?_]
        -- /- Since j ∈ ints_n n, we get that f j ∈ [0, 1] and therefore 0 ≤ f j ≤ 1. -/
        -- have h1 : f j ∈ Set.Icc 0 1 := by sorry

        -- simp only [Set.mem_Icc, not_and_or, not_le] at h
        -- simp only [Set.mem_Icc] at h1

        -- cases h with
        -- | inl h =>
        -- | inr hQ =>
        -- sorry

      /- Now, let's show the secant line from our chosen i to w is at least as big as 2β. -/
      apply Exists.intro

      case w =>
        exact j
      case h =>
        /- Distribute absolute value bars and change inequality directions. -/
        rw [abs_div, gt_iff_lt]
        refine ⟨hj, ?_⟩

        /- Since the denominator is smaller than 1/2 and the numerator is bigger
           than beta, we get the claim. -/
        calc 2 * β
            = β / (1 / 2) := by ring
          _ < |f j - f w| / |j - w| := by gcongr; exact abs_sub_pos.mpr (h_ne j hj)

    /- Putting this all together, the maximal derivative value on [0, n] is lower bounded by any secant,
       and there exists a particular secant lower bounded by beta. -/
    obtain ⟨i, hi_in_s, h_msec⟩ := fact2_msec_lwr_bnd
    specialize fact1_max_abs_deriv_lwr_bnd i hi_in_s
    replace fact1_max_abs_deriv_lwr_bnd := show (1 / 2) * d > (1 / 2) * |m_sec f i w| by linarith
    replace h_msec := show (1 / 2) * |m_sec f i w| > β by linarith

    /- Reorient inequality direction. -/
    rw [gt_iff_lt] at h_msec
    rw [gt_iff_lt] at fact1_max_abs_deriv_lwr_bnd

    /- Clear fractions. -/
    field_simp at fact1_max_abs_deriv_lwr_bnd
    field_simp
    field_simp at h_msec

    /- By transitivity of inequalities, we get the claim. -/
    calc
      β * 2 < |m_sec f i w| := by exact h_msec
      _ < d := by exact fact1_max_abs_deriv_lwr_bnd


/- Corollary of Markov's inequality -/
theorem markov_inequality_cor
  /- Givens -/
  (p : Polynomial ℝ)
  (n : ℕ)
  (c_arg : ℝ)
  (hn_ge_one : 1 ≤ (n : ℝ))

  /- Assumptions -/
  (hp_bounded : bounded p.eval n)
  -- (hp_bounded' : ∀ x : Fin n → ℝ, (∀ i, (x i = 0 ∨ x i = 1)) → 0 ≤ Polynomial.eval (∑ i, x i) q ∧ Polynomial.eval (∑ i, x i) q ≤ 1)
  -- (∀ x : Fin n → ℝ, Polynomial.evbounded_function_has_bounded_rangeal (x : ℝ) p ≤ 1)) -- TODO: Mean value theorem

  -- (hp_max_val : ∀ x ∈ Set.Icc (α:=ℝ) 0 1, c ≥ p.derivative.eval x)
  (hp_max_val : IsMaxOn p.derivative.eval (Set.Icc 0 n) c_arg)

  /- The maximum derivative magnitude of f -/
  (hc_arg : c_arg ∈ Set.Icc 0 (n : ℝ))
  (hc : IsMaxOn (fun x => |p.derivative.eval x|) (Set.Icc 0 (n : ℝ)) c_arg)

  /- Conclusion -/
  : p.natDegree ≥ √((n * (|p.derivative.eval c_arg|)) / (1 + (|p.derivative.eval c_arg|))) := by

  set c := |p.derivative.eval c_arg| with h
  have hc_pos : c / 2 > 0 := by sorry

  /- By Lemma 1, we have f(a) ∈ [−f′(c)/2, 1 + f′(c)/2] for a ∈ [0, n]. -/
  have hrange_in_deriv_interval : (∀ x ∈ Set.Icc 0 (n : ℝ), p.eval x ∈ Set.Icc (-(c / 2)) (c / 2 + 1)) := by exact bounded_function_has_bounded_range n p.eval c_arg (p.derivative.eval) (c / 2) hn_ge_one hc_pos hp_bounded p.continuous p.differentiable (by sorry) hc (by rfl)

  /- By Markov brothers' inequality, deg(f) ≥ √(f′(x)/m_sec) for any x ∈ [0, n]. -/
  /- Therefore, put m_sec = (1 + f′(c))/n, and thus deg(f) ≥ √(n·f′(c)/(1 + f′(c))). -/
  have main := markov_brothers_inequality
              (p := p)
              (x₀ := 0)
              (x₁ := n)
              (y₀ := -c / 2)
              (y₁ := c / 2 + 1)
              (hrange_interval := (by simpa [neg_div] using hrange_in_deriv_interval))
              c_arg hc_arg

  /- Get the main result from Markov and simplify. -/
  rw [← h] at main
  field_simp at main
  ring_nf at main
  rw [show c * (n : ℝ) * (2 + c * 2)⁻¹ = c * (n : ℝ) * (2 * (1 + c))⁻¹ by congr 2 <;> ring] at main -- Factors out 2
  field_simp at main

  /- Main simplified is what we wanted. This completes the proof. -/
  rw [ge_iff_le]
  rw [Nat.cast_comm n c]
  exact main
