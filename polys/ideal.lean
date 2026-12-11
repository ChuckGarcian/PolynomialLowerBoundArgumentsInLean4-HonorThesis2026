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

open Complex Polynomial

universe u
variable (α : Type u)
variable (R : Type*) [CommRing R] (P Q: R[X]) (x : R)

-- example : (∀ x, p x → q x) → (∀ x, p x) → (∀ x, q x) := exact?
example : p → q → p :=
example (hp : p) (hq : q) : p ∧ q :=
-- example (h : p ∧ q) : q ∧ p  :=
