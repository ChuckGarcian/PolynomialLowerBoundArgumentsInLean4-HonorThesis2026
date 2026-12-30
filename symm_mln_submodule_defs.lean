import Mathlib.Data.Real.Basic

import Mathlib.Data.Finset.Sum
import Mathlib.Data.Finset.Filter

import Mathlib.Data.Finsupp.Multiset
import Mathlib.Data.Finsupp.Defs
import Mathlib.Data.Finsupp.Fintype
import Mathlib.Data.Finsupp.Basic

import Mathlib.LinearAlgebra.Basis.Basic
import Mathlib.LinearAlgebra.LinearIndependent.Defs
import Mathlib.LinearAlgebra.LinearIndependent.Basic
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset

import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs
import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-
  Author: Chuck Garcia

  Description: This file defines multilinear symmetric polynomials as a vector
  space. A basis for this vector space is shown in 'symm_mln_submodule_basis.lean'.

  AI-Usage: This code file was written entirely by the author.
  Lemmas and theorems were searched primarly searched through

      - https://leansearch.net/
      - https://www.leanexplore.com/
      - Google search AI
      - ChatGPT for lemma search only.

-/

open Nat hiding log
open Finset
open Set Finset
open MvPolynomial BigOperators Finset Fintype Polynomial
open scoped Pointwise
open scoped Classical
open Finsupp Fintype
open Module MvPolynomial

noncomputable section

attribute [local simp] Submodule.coe_sum Submodule.coe_smul
  Submodule.coe_zero

/- A predicate that asserts that a polynomial with real coefficients is
both multilinear and symmetric. -/
structure is_symm_mln_polynomial {n : ℕ} (p : MvPolynomial (Fin n) ℝ) : Prop where
  hsym : p.IsSymmetric
  hmln : p ∈ restrictDegree (Fin n) ℝ 1

/- Defines the set of multilinear and symmetric polynomials as a vector space. -/
/- TODO: Is there a way to declare this submodule/vector space in a way that is
similar to how Mathlib does it for the submodule of polynomials with restricted
degree, here: https://leansearch.net/doc/Mathlib.RingTheory.MvPolynomial.Basic.html#MvPolynomial.restrictDegree

The way they do it seems simpler.

The following can be thought of as analogous to the symmetric subspace.
-/
@[simp]
def symm_mln_vector_space (n : ℕ) : Submodule ℝ (MvPolynomial (Fin n) ℝ) where
  /- The set of polynomials that are multilinear and symmetric. -/
  carrier := {p | is_symm_mln_polynomial p}

  /- The set of multilinear symmetric polynomials is closed under addition. -/
  add_mem' := by
    /- Assume a and b are symmetric, multilinear polynomials. -/
    intro a b

    /- Let's show they are closed under addition. -/

    /- Since a and b are in the set of multilinear symmetric polynomials, they
    are both individually symmetric and multilinear. -/
    rintro ⟨hsym_a, hmln_a⟩ ⟨hsym_b, hmln_b⟩

    /- It is sufficient to show that a + b is also symmetric and multilinear. -/
    refine ⟨?_, ?_⟩

    /- First, the sum of two symmetric polynomials is symmetric. Thus, a + b is also
    symmetric. -/
    · exact IsSymmetric.add hsym_a hsym_b

    /- Secondly, since the set of multilinear polynomials is itself a vector space and since
    a and b are both individually multilinear, we get that a + b must also be multilinear. -/
    · exact (restrictDegree (Fin n) ℝ 1).add_mem hmln_a hmln_b

  /- The set contains a zero element. -/
  zero_mem' := by
    /- This is true since 0 is both symmetric and multilinear. -/
    exact ⟨IsSymmetric.zero, (restrictDegree (Fin n) ℝ 1).zero_mem⟩

  /- The set is closed under multiplication by constants in ℝ. -/
  smul_mem' := by
    /- Assume x is in the set of multilinear, symmetric polynomials and let c be
    a real number. Let's prove that c • x is also in the set of multilinear symmetric
    polynomials. -/
    intro c x hx

    /- It is sufficient to show that cx is also symmetric and multilinear. -/
    change is_symm_mln_polynomial (c • x)

    /- Since x is in the set of multilinear symmetric polynomials, it is symmetric and multilinear. -/
    obtain ⟨hsym_x, hmln_x⟩ := hx

    /- By the properties of symmetric polynomials, a constant multiple of a symmetric polynomial
    is still a symmetric polynomial. -/
    refine ⟨IsSymmetric.smul c hsym_x, ?_⟩

    /- Since the set of multilinear polynomials is a vector space and since x is in such a set,
    cx must also be a multilinear polynomial. -/
    exact (restrictDegree (Fin n) ℝ 1).smul_mem c hmln_x

lemma mem_mln_symm (n : ℕ) (p : MvPolynomial (Fin n) ℝ)
    (hsym : p.IsSymmetric) (hmln : p ∈ restrictDegree (Fin n) ℝ 1) :
    p ∈ symm_mln_vector_space n :=
  show is_symm_mln_polynomial p from ⟨hsym, hmln⟩

lemma esymm_mem (n k : ℕ) :
    esymm (Fin n) ℝ k ∈ symm_mln_vector_space n := by
  constructor
  · exact esymm_isSymmetric (Fin n) ℝ k
  · intro a h
    aesop
    push_neg at h


    have := (MvPolynomial.mem_restrictTotalDegree (σ := Fin n) (R := ℝ) 1)
    sorry
    specialize this MvPolynomial.esymm (Fin n) ℝ



    rw [esymm_eq_sum_monomial (Fin n) ℝ k] at h


    simp_all only [AddMonoidAlgebra.coeff_sum, coe_finsetSum, Finset.sum_apply,
      MvPolynomial.coeff_monomial, sum_boole, ne_eq, cast_eq_zero, Finset.card_eq_zero,
      filter_eq_empty_iff, mem_powersetCard, Finset.subset_univ, true_and, not_forall, not_imp,
      Decidable.not_not]
