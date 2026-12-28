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

import MyProject.homogeneous_component_helper_lemmas
import MyProject.symm_mln_vectorspace_defs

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
variable {n : ℕ}


@[simp]
def esymm_basis' (k : Fin (n + 1)) : symm_mln_vector_space n :=
  ⟨esymm (Fin n) ℝ k, esymm_mem n k⟩

/-
Let A = ∪ₖ Aₖ, where Aₖ ∩ Aⱼ = ∅ when k ≠ j. Then ∑k ∑x∈Aₖ, f x = ∑x ∈ A, f x.
-/
theorem powerset_eq_union_powersetCard -- This was a really bad idea; it made shit so much harder later on when proving coefficients are zero in esymm_indep.
    {α : Type*}
    [AddCommMonoid α]
    (f : Finset (Fin n) → (Fin (n + 1)) → α)
    :
    -- Sum over k = 0, ..., n, then sum over all subsets of size k of f.
    (Finset.univ : Finset (Fin (n + 1))).sum (fun k => (Finset.powersetCard k (Finset.univ : Finset (Fin n))).sum (fun t => f t k))
    =
    (Finset.powerset (Finset.univ : Finset (Fin n))).sum (fun t => (f t (⟨t.card, Nat.lt_succ_of_le (card_finset_fin_le t)⟩ : Fin (n + 1)))) := by
      simp only [Finset.sum_powerset, Finset.card_univ, Fintype.card_fin, Finset.sum_range]

      /- The sums are equal only if the summands of the inner sum are equal. -/
      apply Finset.sum_congr rfl
      intro x hx

      /- The sums of the inner summands are equal only if the functions evaluated at the same i are equal. -/
      apply Finset.sum_congr rfl
      intro y hy
      grind


@[simp] -- Elementary symmetric polynomials are a basis for multivariate polynomials.
-- Elementary symmetric polynomials are independent in ℝ[x₁, …, xₙ].
lemma esymm_indep (n : ℕ) : LinearIndependent ℝ (fun k : Fin (n + 1) => esymm (Fin n) ℝ k) := by

      /- A set of vectors is said to be independent provided that the zero vector can only be made with zero coefficients. -/
      rw [Fintype.linearIndependent_iff]
      intro f h a

      /- Expand each elementary symmetric polynomial as a sum of monomials. -/
      simp only [MvPolynomial.esymm_eq_sum_monomial (Fin n) ℝ] at h
      simp only [Finset.smul_sum, MvPolynomial.smul_monomial, smul_eq_mul, mul_one] at h

      /- Write each summand as a function g(x, y). -/
      let g := fun (x1: Finset (Fin n)) (x2 : Fin (n + 1)) => (monomial (∑ i ∈ x1, Finsupp.single i 1)) (f x2)
      change ∑ k, ∑ t ∈ _, g t k = 0 at h

      /- h can be reindexed as a single sum over the power set of {0, 1, …, n}. -/
      have hflatten_sum := powerset_eq_union_powersetCard
        (α := MvPolynomial (Fin n) ℝ)
        (n := n)
        (f:= g)

      rw[hflatten_sum] at h
      unfold g at h

      -- The monomials are a basis.
      have hindep := (basisMonomials (Fin n) ℝ).linearIndependent.comp
        (f := fun (x : Finset (Fin (n))) => ∑ s ∈ x, Finsupp.single s 1)
        (hf := by
          intro x y h
          ext a
          rw [Finsupp.ext_iff] at h
          specialize h a
          simp only [Finsupp.finset_sum_apply, Finsupp.single_apply] at h
          simp at h
          grind
          )

      -- Simplify the injective map to match the summands of h.
      rw [coe_basisMonomials (Fin n) ℝ] at hindep
      rw [Function.comp_def (fun s ↦ (MvPolynomial.monomial s) 1) fun x ↦ ∑ s ∈ x, Finsupp.single s 1] at hindep

      -- Factor out the coefficient.
      simp_rw [show ∀ (s : Fin n →₀ ℕ) k, monomial s (f k) = f k • monomial s (1 : ℝ) from fun s k => by rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one]] at h

      -- By the linear independence of the monomials, the coefficients are all zero.
      have hg := Fintype.linearIndependent_iff.mp hindep _ h

      -- Since every coefficient indexed by {0, …, n} is zero, then 'a' must be zero.
      /- f(|s|) = 0 for any s ⊆ {0, 1, …, n}. -/
      /- But for any s ⊆ {0, 1, …, n}, |s| ∈ {0, …, n + 1}. -/
      /- Thus, there is a λ ∈ {0, 1, …, n}, such that |s| = λ. -/
      have helper : a ≤ (Finset.univ : Finset (Fin n)).card := by simp; exact Fin.is_le a
      obtain ⟨w , hw1, hw2⟩ := Finset.exists_subset_card_eq (hns := helper)

      specialize hg w
      have : f a = 0 := by simpa [hw2] using hg
      exact this


lemma b_indep : LinearIndependent ℝ (esymm_basis' (n := n)) :=
  LinearIndependent.of_comp
    (symm_mln_vector_space n).subtype (esymm_indep n)

-- Same as above, but using the special character '⊤', defined by Submodule,
-- that represents the top module (in this case, symm_mln_vs n).
lemma b_indep' : LinearIndependent ℝ (esymm_basis' (n := n)) := by
  apply LinearIndependent.of_comp (symm_mln_vector_space n).subtype
  change LinearIndependent ℝ (fun k : Fin (n + 1) => esymm (Fin n) ℝ k)
  rw [Fintype.linearIndependent_iff]
  intro f h a

  obtain ⟨s, -, hs⟩ := Finset.exists_subset_card_eq
    (show a.val ≤ (Finset.univ : Finset (Fin n)).card by
      simp [Nat.le_of_lt_succ a.isLt])

  simpa [MvPolynomial.esymm_eq_sum_monomial, MvPolynomial.coeff_sum,
    MvPolynomial.coeff_smul, ← Finsupp.toMultiset_eq_iff,
    Multiset.toFinsupp_eq_iff, Finsupp.toMultiset_sum_single,
    hs, Fin.val_eq_val, mul_ite] using
    congrArg (MvPolynomial.lcoeff ℝ s.val.toFinsupp) h



open MvPolynomial


@[simp] -- The two sets are equal.
lemma esymm_span_eq (n : ℕ) :
    Submodule.span ℝ
      (Set.range (fun k : Fin (n + 1) => esymm (Fin n) ℝ k)) =
    symm_mln_vector_space n := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨k, rfl⟩
    apply esymm_mem
  ·
    /- Assume p is multlinear and symmetric -/
    intro p hp
    rw [Submodule.mem_span_range_iff_exists_fun]

    /- Since it is multilinear and symmetric, every homogenius component k has
    the same coefficents. -/
    choose c hc using MvPolynomial.mlnSymm.homogeneousComponent_eq_C_mul_esymm p hp
    refine ⟨c, ?_⟩

    have : p = ∑ k : Fin (n + 1), homogeneousComponent k p := by sorry
    rw [this]

    -- Since both sums have summands that are equal when indexed at the same value, we get the claim
    apply Finset.sum_congr rfl
    intro k hk

    -- Obtain the c values
    obtain ⟨hcomponent_eq, hcoeff_eq_zero⟩ := hc k

    -- Condition dependening on wether kth coefficient cₖ is zero or not
    by_cases h : homogeneousComponent k p = 0

    /- Assume c = 0 -/
    ·
      rw[h]
      have := hcoeff_eq_zero h
      rw[this]
      simp
    ·
      rw[hcomponent_eq, k_homogeneous_component_is_esymm hp h]
    

/- See MvPolynomial.IsHomogeneous.totalDegree and MvPolynomial.IsHomogeneous.totalDegreeLe
that might help conclude about degree

-/
    -- by_cases




-- #check Finset.sum_congr


lemma b_spans' :
    ⊤ ≤ Submodule.span ℝ (Set.range (esymm_basis' (n := n))) := by

  rw [Submodule.top_le_span_range_iff_forall_exists_fun]
  intro p
  obtain ⟨p, hp ⟩ := p

#check Multiset.map
#check X
#check Multiset.map X

#check Finsupp.linearCombination
#check  Finsupp.linearCombination ℝ Subtype.val


@[simp]
-- This lemma was generated by ChatGPT, 6.3 Astra, one of the few places ChatGPT was used in the codebase.
lemma mem_span_esymm_basis_iff {n : ℕ} (x : symm_mln_vector_space n) :
    x ∈ Submodule.span ℝ (Set.range esymm_basis') ↔
    (x : MvPolynomial (Fin n) ℝ) ∈ Submodule.span ℝ
      (Set.range fun k : Fin (n + 1) ↦ esymm (Fin n) ℝ k) := by
  rw [← Submodule.apply_mem_span_image_iff_mem_span
        (symm_mln_vector_space n).injective_subtype,
      ← Set.range_comp] <;> rfl


@[simp]
-- Every symm_mln_vector is in the span of the basis.
lemma b_spans' :
    ⊤ ≤ Submodule.span ℝ (Set.range (esymm_basis' (n := n))) := by
      have := esymm_span_eq n
      rw [Submodule.ext_iff] at this
      rintro x hx
      rw [← Submodule.submoduleOf_self (symm_mln_vector_space n)] at hx
      have := (this x).mpr hx
      exact (mem_span_esymm_basis_iff x).mpr this

@[simp]
def symm_mln_basis : Basis (Fin (n + 1)) ℝ (symm_mln_vector_space n) :=
  Basis.mk (v := esymm_basis' (n := n)) b_indep b_spans'

@[simp] -- ChatGPT
lemma coe_esymm_basis' {n : ℕ} (k : Fin (n + 1)) :
    (esymm_basis' k : MvPolynomial (Fin n) ℝ) =
      esymm (Fin n) ℝ k := rfl


@[simp] -- ChatGPT
lemma coe_symm_mln_basis {n : ℕ} (k : Fin (n + 1)) :
    (symm_mln_basis k : MvPolynomial (Fin n) ℝ) =
      esymm (Fin n) ℝ k := by
  rw [symm_mln_basis, Basis.mk_apply]
  rfl

lemma symm_mln_basis_eq (k : Fin (n + 1)) :
    symm_mln_basis k = ⟨esymm (Fin n) ℝ k, esymm_mem n k⟩ :=
  Basis.mk_apply b_indep b_spans' k

@[simp]
lemma symm_mln_basis_apply (k : Fin (n + 1)) :
    (symm_mln_basis k : MvPolynomial (Fin n) ℝ) = esymm (Fin n) ℝ k :=
  congrArg Subtype.val (symm_mln_basis_eq p)

theorem expand_symm_mln_vector_space
    (n : ℕ)
    (p : symm_mln_vector_space n) :
    ((symm_mln_basis.repr p).sum fun k c => c • esymm_basis' k) = p := by
  simpa only [Finsupp.linearCombination_apply, symm_mln_basis, Basis.mk_apply] using
    symm_mln_basis.linearCombination_repr p

theorem expand_basisEsymm
    (n : ℕ)
    (p : MvPolynomial (Fin n) ℝ)
    (hp : p ∈ symm_mln_vector_space n) :
    ((symm_mln_basis.repr ⟨p, hp⟩).sum fun k c =>
      c • esymm (Fin n) ℝ k) = p := by
  have h := congrArg Subtype.val
    (symm_mln_basis.linearCombination_repr ⟨p, hp⟩)
  rw [Finsupp.linearCombination_apply, Finsupp.sum] at h
  push_cast at h
  simp only [symm_mln_basis_apply] at h
  simpa [Finsupp.sum] using h

end
