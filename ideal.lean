import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.Polynomial.Degree.Defs
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Data.Complex.Basic
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.LinearAlgebra.Complex.Module
import Mathlib.Tactic.LinearCombination
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.Polynomial.Degree.Defs
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic
import Mathlib.Algebra.Divisibility.Basic

open Polynomial Finset


open Complex Polynomial

universe u
variable (α : Type u)
variable (R : Type*) [CommRing R] (P Q: R[X]) (x : R)

-- example : (∀ x, p x → q x) → (∀ x, p x) → (∀ x, q x) := exact?
example : p → q → p := by
  intro ah hp
  exact ah

example : p → q → p := fun x : p ↦ fun hq : q ↦ x

#check And.intro

example (hp : p) (hq : q) : p ∧ q :=  And.intro hp hq

example (hp : p) (hq : q) : p ∧ q := by
  exact ⟨hp, hq⟩


variable (R : Type*) [CommRing R]


/-
For all a b : R, the polynomial a·X² + b·X + 3 in R[X], evaluated at 1,
equals a + b + 3.
-/
example (a b : R) : (a • X^2 + b • X + 3 : R[X]).eval 1 = a + b + 3 := by
  simp only [eval_add, eval_smul, eval_pow, eval_X, one_pow, smul_eq_mul, mul_one, eval_ofNat]

/-
The square of a ring element is equivalent to the ring element together with
itself under the ring operation
-/
example (G : Type*) [CommRing G] (a : G) : a^2 = a * a := by
  exact pow_two a


/-
for all a b : R, the constant polynomial C (a * b²) equals C a * C b * C b
in R[X].
-/
example (a b : R) : C (a * b^2) = C a * C b * C b:= by

#check dvd_def
#check Exists.intro
/-
For all a b c : R, if a ∣ b then a ∣ b * c.
-/
example {a b c : R} (h : a ∣ b) : a ∣ (b * c) := by
  rw [dvd_def] at h
  obtain ⟨ha, hp⟩ := h
  rw [dvd_def]

  refine ⟨c * ha, ?_⟩
  rw [hp]
  ring

/-
Difference of squares: (a² - b²) = (a - b)(a + b)
For all l : R, the polynomial (X - C l) divides (X² - C l ²) in R[X].
-/
example (l : R)
        (p q : R[X] )
        (h₁ : p  = (X - C l))
        (h₂ : q = X^2 - (C l)^2 ) :
        p ∣ q := by sorry

#check Finset.sum_range_succ
#eval Finset.sum (Finset.range 3) (fun k => k^2)


/-
The sum over k ∈ range 3 of (k : ℤ)² equals 5.
-/
example : Finset.sum (Finset.range 3) (fun k => k^2) = 5 := by sorry


#check Finset.sum_congr


/-
For all f g : ℕ → R, if f k = g k for every k ∈ range 10, then the sums of
f and of g over range 10 are equal.
-/
example
  (f g : ℕ → R)
  (h₂ : ∀ x ∈ Finset.range 10, f x = g x) :
  Finset.sum (Finset.range 10) (fun x => f x) = Finset.sum (Finset.range 10) (fun x => g x)
  := by

  -- Show the indivual summands are equal
  apply Finset.sum_congr
  · rw [eq_self (range 10)]
    simp

  -- Since every element in the range 10 are equal, we get the claim
  intro x hx
  have := h₂ x hx
  exact this
