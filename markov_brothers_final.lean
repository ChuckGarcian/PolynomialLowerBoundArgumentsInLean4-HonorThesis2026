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
import Std.Tactic.BVDecide

open Classical

noncomputable section

variable (n : ℕ)
variable (x : ℝ)

/- ******** Definitions ******** -/

/- Secant line slope formula. -/
def m_sec (f : ℝ → ℝ) (i y : ℝ) := (f i - f y) / (i - y)

/- Integers between 0 and n (inclusive) of type real. -/
def ints_n (n : ℕ) : Set ℝ := fun (x : ℝ) => ∃ k : ℕ, k ≤ n ∧ x = (k : ℝ)

/- A function, f, real valued function is said to be bounded if to each integer
between 0 and n, f maps into the interval [0,1]. -/
def bounded (f : ℝ → ℝ) (n : ℕ) := ∀ x ∈ ints_n n, f (x : ℝ) ∈ Set.Icc 0 1

/- ******** Axioms ******** -/

/- Markov brothers' inequality: If a polynomial with real coefficients p is bounded to a rectangular box,
[y₀, y₁], [x₀, x₁], then it is upper bounded by the derivative. Conversely,
how big the derivative gets is lower bounded by its degree: A polynomial in a
box can only move so fast.
-/
axiom markov_brothers_inequality
    /- Givens -/
    (p : Polynomial ℝ)
    (y₁ y₀ : ℝ)
    (x₀ x₁ : ℝ)

    /- Assumptions -/
    (hrange_interval : ∀ x ∈ Set.Icc x₀ x₁, (p.eval x) ∈ Set.Icc y₀ y₁) -- The polynomial is contained in the box (x₀, x₁) (a, b).

    /- Conclusions -/
    : ∀ α ∈ Set.Icc x₀ x₁, p.natDegree ≥ √(|p.derivative.eval α| * (x₁ - x₀) / (y₁ - y₀))

/- **** Lemma's and helper theorems **** -/

/- First, let's show there is an integer in {0, 1, …, n} that is at most 1/2 away from w. -/
  -- obtain ⟨j, hj, hj_le_1_2⟩ := show ∃ i ∈ ints_n n, |i - w| ≤ 1/2 by
lemma helper
      (w : ℝ)
      (hw : w ∈ Set.Icc 0 (n : ℝ))
      (hw_nint : ∀ i ∈ ints_n n, i ≠ w)
      : ∃ i ∈ ints_n n, |i - w| ≤ 1/2 := by

      /- Expand definitions on w. -/
      rw [Set.mem_Icc] at hw
      obtain ⟨hw_le_ze, hw_le_n⟩ := hw

      have hw_ne_ze : 0 < w := by
        specialize hw_nint 0
        rw [show 0 ∈ ints_n n ↔ ∃ k : ℕ, k ≤ n ∧ 0 = (k : ℝ) by rfl] at hw_nint
        have : ∃ k ≤ n, 0 = (k : ℝ) := ⟨0, Nat.zero_le n, Nat.cast_zero.symm⟩
        specialize hw_nint this
        rw [ne_iff_gt_or_lt] at hw_nint
        rcases hw_nint with h_lt | h_gt
        · linarith
        · assumption

      /- Floor helper hypotheses -/
      have hfloor_le_w : (⌊w⌋ : ℝ) ≤ w := by exact Int.floor_le w
      have hfloor_addone_w : w < (⌊w⌋ : ℝ) + 1 := Int.lt_floor_add_one w
      have hfloor_pos : 0 ≤ ⌊w⌋ := by positivity


      /- Let's split into cases depending on whether the fractional part of w is at most 1/2 or bigger. -/
      by_cases h : w - ⌊w⌋ < 1/2

      /- Assume the fractional part of w is smaller than 1/2. -/
      case pos =>

        /- Let's show that ⌊w⌋ satisfies the claim. -/
        refine ⟨⌊w⌋, ?_, ?_⟩

        /- First, let's show ⌊w⌋ is in {0, 1, …, n} -/
        exact show (⌊w⌋ : ℝ) ∈ ints_n n from by
          unfold ints_n at *

          /- Take k = [w] -/
          refine ⟨⌊w⌋.toNat, ?_, ?_⟩

          /- Let's show it's less than n -/
          exact show ⌊w⌋.toNat ≤ n from by exact_mod_cast (
            calc
              ((⌊w⌋.toNat : ℕ):ℝ) ≤ w := by rw [Int.floor_toNat w]; exact Nat.floor_le hw_le_ze
              _ ≤ n := by exact hw_le_n)

          /- Let's show indeed that k = [w] -/
          exact show (⌊w⌋: ℝ) = ⌊w⌋.toNat from by
            norm_cast
            rw [Int.floor_toNat w]
            exact Eq.symm (Int.natCast_floor_eq_floor hw_le_ze)


        rw [abs_sub_comm (↑⌊w⌋) w] -- takes out a negative from absolute value

        /- The difference between w and w's fractional part is positive -/
        have hwflrw_diff_ge_ze : 0 < w - ⌊w⌋ := by
          have hcast : (⌊w⌋.toNat : ℝ) = (⌊w⌋ : ℝ) := by
            exact_mod_cast Int.toNat_of_nonneg hfloor_pos

          have hmem : (⌊w⌋ : ℝ) ∈ ints_n n := by
            unfold ints_n
            refine ⟨⌊w⌋.toNat, ?_, hcast.symm⟩
            exact_mod_cast (
              calc
                (⌊w⌋.toNat : ℝ) = (⌊w⌋ : ℝ) := hcast
                _ ≤ w := hfloor_le_w
                _ ≤ n := hw_le_n)

          have hne := hw_nint (⌊w⌋ : ℝ) hmem
          by_contra hnot
          apply hne
          linarith

        rw [abs_of_pos hwflrw_diff_ge_ze]
        exact le_of_lt h

      case neg =>
        /- Let's show that ⌊w⌋ satisfies the claim. -/
        refine ⟨⌊w⌋ + 1, ?_, ?_⟩

        · unfold ints_n
          refine ⟨⌊w⌋.toNat + 1, ?_, ?_⟩

          · have hcast : (⌊w⌋.toNat : ℝ) = (⌊w⌋ : ℝ) := by
              exact_mod_cast Int.toNat_of_nonneg hfloor_pos
            have hlt : ⌊w⌋.toNat < n := by
              exact_mod_cast (
                show (⌊w⌋.toNat : ℝ) < (n : ℝ) from by
                  rw [hcast]
                  push_neg at h
                  linarith)
            omega

          · have hcast : (⌊w⌋.toNat : ℝ) = (⌊w⌋ : ℝ) := by
              exact_mod_cast Int.toNat_of_nonneg hfloor_pos
            push_cast
            rw [hcast]

        · rw [abs_of_nonneg (by
            linarith : 0 ≤ (⌊w⌋ : ℝ) + 1 - w)]
          push_neg at h
          linarith

/- Let w be a fixed number in [0, n]. Then the maximum derivative magnitude is atleast as big as any
slope of a secant line formed by w and any arbitrary integer j ∈ {0, 1, …, n}. -/
lemma max_abs_deriv_ge_secant_slopes
    /- Givens -/
    (n : ℕ)
    (f : ℝ → ℝ)
    (f_prime : ℝ → ℝ)
    (max : ℝ)

    /- Assumptions -/

    /- f is continuous, differentiable and bounded on [0, n]. -/
    (hfc : Continuous f)
    (hfd : Differentiable ℝ f)

    /- Fix a real number w ∉ ℤ satisfying 0 ≤ w ≤ n.-/
    (w : ℝ)
    (hw : w ∈ Set.Icc 0 ↑n)
    (hw_nint : ∀ i ∈ ints_n n, i ≠ w)

    /- The maximum derivative magnitude of f -/
    (h_f_prime : f_prime = fun (x : ℝ) => deriv f x)
    (h_max_fprime : IsMaxOn (fun x => |f_prime x|) (Set.Icc 0 (n : ℝ)) max)

    : ∀ j ∈ ints_n n, |f_prime max| ≥ |m_sec f j w| := by

    /- Assume j ∈ Z, 0 ≤ j ≤ n. -/
    intro j hj

    /- Proof that f_prime is indeed equal to the definition of the derivative of f -/
    have h_f_prime_is_deriv : ∀ x, f_prime x = deriv f x := fun x => by rw [h_f_prime]

    /- Let d denote the maximum derivative magnitude. -/
    set d := |f_prime max|

    /- Fact 1: Since d is the maximum, d is at least as big as df/dx(x)
       for 0 < x < n. -/
    have fact_1_d_is_max : ∀ x ∈ Set.Ioo 0 (n : ℝ), d ≥ |f_prime x| := by
      intro i hi
      rw [isMaxOn_iff] at h_max_fprime
      unfold d
      have : Set.Ioo 0 (n : ℝ) ⊆ Set.Icc 0 (n : ℝ) := by exact Set.Ioo_subset_Icc_self
      specialize h_max_fprime i (this hi)
      assumption

    /- Fact 2: Let's prove that for i = 0, 1, …, n, there's an element in the domain of df/dx, say y,
       such that df/dx(y) equals the secant line slope formed by (i, f i) and (w, f w). -/
    have fact_2_mean_val : ∀ i ∈ ints_n n, ∃ y ∈ Set.Ioo 0 (n : ℝ), |f_prime y| = |m_sec f i w| := by
      intro i hi
      unfold m_sec

      /- Let's split into cases depending on whether i < w or i ≥ w. -/
      by_cases h : i < w

      /- CASE 1: Assume i < w. -/
      case pos =>

        /- Continuous and differentiable on the subset -/
        have hfc : ContinuousOn f (Set.Icc i w) := hfc.continuousOn
        have hfd : DifferentiableOn ℝ f (Set.Ioo i w) := hfd.differentiableOn

        /- By the mean value theorem applied to the case i < w, we get ''candidate ∈ ℝ'
        such that candidate ∈ (w, i) and such that f`(candidate) = (f i - f w) / (i - w). -/
        obtain ⟨candidate, h_can_int, h_can⟩ := exists_deriv_eq_slope f h hfc hfd

        /- We will now show our candidate works. -/
        apply Exists.intro
        case w =>

          /- Take candidate to be our existence choice. -/
          exact candidate
        case h =>

          /- First, let's show that candidate is contained in (0, n) -/

          /- (i, w) is a subset of (0, n) by the following. -/
          have hsub' : Set.Ioo i w ⊆ Set.Ioo 0 (n : ℝ) := by

            /- Assume x ∈ (i, w); we will show that x ∈ (0, n). -/
            intro x hx

            /- Since x ∈ (i, w), we get that i < x and x < w  -/
            refine Set.mem_Ioo.mpr ?_
            rw [← Set.Ioo_def i w] at hx
            rw [Set.mem_ofPred] at hx

            /- But, since w ∈ (0,n) and i ∈ {0, …, n} we get w < n and 0 ≤ i.-/
            have h1 : w ≤ n := by grind only [= Set.mem_Icc]
            have h2 : 0 ≤ i := by rw [show i ∈ ints_n n ↔ ∃ k : ℕ, k ≤ n ∧ i = (k : ℝ) by rfl] at hi; grind

            /- Therefore, 0 < x and x < n and thus x ∈ (0, n). -/
            grind only

          /- Since (i, w) ⊆ (0, n) and since candinate ∈ (i, w) we get
          candidate ∈ (0, n). -/
          specialize hsub' h_can_int

          /- Now, let's show our candidate solution works by showing the
             derivative evaluated at candidate equals the secant line. -/
          apply_fun abs at h_can
          specialize h_f_prime_is_deriv candidate
          apply_fun abs at h_f_prime_is_deriv
          rw [h_can] at h_f_prime_is_deriv
          refine ⟨hsub', ?_⟩

          /- Complete the proof by transitivity -/
          have h : |(f w - f i) / (w - i)| = |(f i - f w) / (i - w)| := by
            calc |(f w - f i) / (w - i)|
                = |(-1 * (f i - f w)) / (-1 * (i - w))| := by congr 2 <;> ring
              _ = |(f i - f w) / (i - w)| := by rw [mul_div_mul_left _ _ (by norm_num : (-1 : ℝ) ≠ 0)]

          /- This completes the first case. -/
          rw [h_f_prime_is_deriv]
          exact h

      /- CASE 2: Assume i ≥ w. -/
      case neg =>
        push Not at h

        /- Continuous and differentiable on the subset -/
        have hfc : ContinuousOn f (Set.Icc w i) := hfc.continuousOn
        have hfd : DifferentiableOn ℝ f (Set.Ioo w i) := hfd.differentiableOn

        /- Since w is not an integer and satisfies 0 < w < n,
           and since i is an integer and satisfies 0 ≤ i ≤ n, we can rewrite
           w ≤ i as w < i. -/
        replace h : w < i := by grind

        /- By the mean value theorem applied to the case i ≥ w, we get 'candiate'
        such that candidate ∈ (w, i) and such that f`(candidate) = (f i - f w)/ (i - w). -/
        obtain ⟨candidate, h_can_int, h_can⟩ := exists_deriv_eq_slope f h hfc hfd

        /- Let's show  this works. Give a witness and proof to Lean for this case. -/
        apply Exists.intro
        case w =>
          /- Take candidate to be our existence choice. -/
          exact candidate
        case h =>

          /- First, let's show that candidate is contained in (0, n) -/
          /- (w,i) is a subset of (0, n)-/
          have hsub' : Set.Ioo w i ⊆ Set.Ioo 0 (n : ℝ) := by
            intro x hx
            obtain ⟨k, hk, hik⟩ := (show ∃ k : ℕ, k ≤ n ∧ i = (k : ℝ) from hi)
            have hkn : (k : ℝ) ≤ n := Nat.cast_le.mpr hk
            exact ⟨by linarith [hx.1, hw.1], by linarith [hx.2]⟩

          /- Since (w, i) ⊆ (0, n) and since candinate ∈ (i, w) we get
          candidate ∈ (0, n)-/
          specialize hsub' h_can_int

          /- Now, let's show our candidate solution works by showing the
             derivative evaluated at candidate equals the secant line. -/
          apply_fun abs at h_can
          specialize h_f_prime_is_deriv candidate
          apply_fun abs at h_f_prime_is_deriv
          rw [h_can] at h_f_prime_is_deriv
          refine ⟨hsub', ?_⟩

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

    /- Together, this completes the proof. ▪ -/
    exact fact_1_d_is_max fact_2_mean_val


theorem bounded_function_has_bounded_range
    /- Givens -/
    (n : ℕ)
    (f : ℝ → ℝ)
    (max : ℝ)
    (f_prime : ℝ → ℝ)
    (β : ℝ)

    /- Assumptions -/
    (hβ_gez : β ≥ 0)

    /- f is continuous, differentiable and bounded on [0, n]. -/
    (hf_is_bounded: bounded f n)
    (hfc : Continuous f)
    (hfd : Differentiable ℝ f)

    /- The maximum derivative magnitude of f -/
    (h_f_prime : f_prime = fun (x : ℝ) => deriv f x)
    (h_max_fprime : IsMaxOn (fun x => |f_prime x|) (Set.Icc 0 (n : ℝ)) max)

    /- Conclusion -/
    : β ≥ (|f_prime max|) / 2 → (∀ α ∈ Set.Icc 0 (n : ℝ), f α ∈ Set.Icc (-β) (β + 1)) := by

    /- Let's prove the claim by contraposition -/
    contrapose
    push Not

    /- Assume there is a w ∈ [0,n] for which f w is outside of [-β, β + 1]. -/
    intro h_exists
    obtain ⟨w, hw, h⟩ := h_exists

    /- Let d denote the magnitude of the maximum derivative. -/
    set d := |f_prime max|

    /- w is not an integer in [n]. -/
    have hw_nint : ∀ i ∈ ints_n n, i ≠ w := by
      /- High level: Since f is bounded,  for every integer in [0, n], f maps to [0, 1].
      Therefore, since f w is not in [-β, β + 1] and 0 ≤ w ≤ n, w is not an integer [0, n]. -/

      /- Fix i ∈ ints_n n -/
      intro i hi

      /- Assume the contradiction; that is, assume f ∈ [-β, β + 1]. -/
      apply byContradiction
      push Not
      intro hcontra

      /- It suffices to show f w ∈ [-β, β + 1] since by hypothesis f w ∉ [-β, β + 1]. -/
      suffices f w ∈ Set.Icc (-β) (β + 1) from absurd this h

      /- Since f w ∈ [0, 1] and [0, 1] ⊆ [-β, β + 1], we get the claim. -/
      have hf_in01 : f w ∈ Set.Icc 0 (1: ℝ) := by subst i; exact hf_is_bounded w hi
      have hsubset : Set.Icc 0 (1: ℝ) ⊆ Set.Icc (-β) (β + 1) := by gcongr <;> linarith
      exact show f w ∈ Set.Icc (-β) (β + 1) from hsubset hf_in01

    /- Fact 1: Let's lower bound d by any secant line formed by (w, f w) and
       any point in {(0, f 0), (1, f 1), …, (n, f n)}. -/
    have fact1_max_abs_deriv_lwr_bnd : ∀ j ∈ ints_n n, d ≥ |m_sec f j w| := by exact max_abs_deriv_ge_secant_slopes n f f_prime max hfc hfd w hw hw_nint h_f_prime h_max_fprime


    /- Fact 2: There is a point in {(0, f 0), (1, f 1), …, (n, f n)} for which the secant line
       formed with (w, f w) has a bigger slope than beta. -/
    have fact2_msec_lwr_bnd : ∃ i ∈ ints_n n, |m_sec f i w| > 2 * β := by
      unfold m_sec

      /- There is an integer in {0, 1, …, n} at most 1/2 away from w. -/
      obtain ⟨j, hj, h_denom_le⟩ := helper n w hw hw_nint

      /- The numerator is bigger than beta. -/
      have h_num_ge : |f j - f w| > β := by grind [= bounded, = ints_n]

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
          _ < |f j - f w| / |j - w| := by gcongr; exact abs_sub_pos.mpr (hw_nint j hj)

    /- Putting this all together, the maximal derivative value on [0, n] is lower bounded by any secant,
       and there exists a particular secant lower bounded by beta. -/
    obtain ⟨i, hi_in_s, h_msec⟩ := fact2_msec_lwr_bnd
    specialize fact1_max_abs_deriv_lwr_bnd i hi_in_s
    replace fact1_max_abs_deriv_lwr_bnd := show (1 / 2) * d ≥ (1 / 2) * |m_sec f i w| by linarith
    replace h_msec := show (1 / 2) * |m_sec f i w| > β by linarith

    /- Reorient inequality direction. -/
    rw [gt_iff_lt] at h_msec
    rw [ge_iff_le] at fact1_max_abs_deriv_lwr_bnd

    /- Clear fractions. -/
    field_simp at fact1_max_abs_deriv_lwr_bnd
    field_simp
    field_simp at h_msec

    /- By transitivity of inequalities, we get the claim. -/
    calc
      β * 2 < |m_sec f i w| := by exact h_msec
      _ ≤ d := by exact fact1_max_abs_deriv_lwr_bnd


/- ******** Primary Theorem of this file. ******** -/

/- Corollary of Markov's inequality -/
theorem markov_inequality_cor
  /- Givens -/
  (p : Polynomial ℝ)
  (n : ℕ)
  (c_arg : ℝ)
  (hn_ge_one : 1 ≤ (n : ℝ))

  /- Assumptions -/
  (hp_bounded : bounded p.eval n)
  (hp_max_val : IsMaxOn p.derivative.eval (Set.Icc 0 n) c_arg)

  /- The maximum derivative magnitude of f -/
  (hc_arg : c_arg ∈ Set.Icc 0 (n : ℝ))
  (hc : IsMaxOn (fun x => |p.derivative.eval x|) (Set.Icc 0 (n : ℝ)) c_arg)

  /- Conclusion -/
  : p.natDegree ≥ √((n * (|p.derivative.eval c_arg|)) / (1 + (|p.derivative.eval c_arg|))) := by

  /- Let c denote the maximum value obtained by the maginitude of the derivative for any x in the interval [0,n] -/
  set c := |p.derivative.eval c_arg| with h
  have hc_pos : c / 2 ≥ 0 := by positivity

  /- By Lemma 1, we have f(a) ∈ [−f′(c)/2, 1 + f′(c)/2] for a ∈ [0, n]. -/
  have hrange_in_deriv_interval
    : (∀ x ∈ Set.Icc 0 (n : ℝ), p.eval x ∈ Set.Icc (-(c / 2)) (c / 2 + 1))
      := bounded_function_has_bounded_range
          (n:= n)
          (f := p.eval)
          (f_prime := p.derivative.eval)
          (max := c_arg)
          (β := c / 2)
          (hβ_gez := hc_pos)
          (hf_is_bounded:= hp_bounded)
          (hfc := p.continuous)
          (hfd := p.differentiable)
          (h_f_prime := (by ext x; exact (Polynomial.deriv p).symm))
          (h_max_fprime := hc)
          (by rfl) -- c/2 ≥ c/2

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


/-

Hi Will,

Hope you’re doing well! I wanted to follow up on our conversation about a recommendation letter for UT’s integrated CS master’s program. My application is due January 5, and the program administrators will reach out to you directly about the letter. I just wanted to give you a heads-up so you know to expect their email.

Thanks so much for your help and for mentoring me this semester. I’ve learned so much working with you on the thesis! I’ll send you it along to the necessary people, when it (of which I am very nearly done).

Cheers,
Chuck

should be reaching out to you about my recmendation

UT’s integrated CS master’s program
Thanks again for all your help with my thesis! I’m applying to , and the department gave me an extension on the recommender nomination deadline. Would you be willing to write a letter of recommendation for me?

Since you supervised my independent study and advised my thesis, I thought you’d be in a good position to speak to how my research developed. If you’re up for it, I’d be happy to send you my CV and a short summary of what I’m applying for.

Thanks!
Chuck

----

Hi Nick,

Thanks again for being on undergrad thesis comitee -- my defense was very fun and auxirarting haha!

I’m applying to the UTCS integrated 5 year master’s program and wanted to ask if you’d Would you be willing to be a recommender for my application.



be willing to write me a letter of recommendation.


Since you’ve seen my work in Quantum Information Theory and at my defense, I thought you’d be a good person to ask.

My application is due January 5. If you’re able to write a letter, the program administrators will reach out to you directly, and I’d be happy to send you my CV or any other information you might need.

Thanks!
Chuck

-/
