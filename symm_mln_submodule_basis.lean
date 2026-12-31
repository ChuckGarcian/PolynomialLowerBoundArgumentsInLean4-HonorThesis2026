import Mathlib.Data.Real.Basic

import Mathlib.Data.Finset.Sum
import Mathlib.Data.Finset.Filter
import Mathlib.Data.Fintype.Card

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
import MyProject.symm_mln_submodule_defs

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
lemma symm_mln_submodule.esymm_indep (n : ℕ) : LinearIndependent ℝ (fun k : Fin (n + 1) => esymm (Fin n) ℝ k) := by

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


lemma symm_mln_submodule.b_indep : LinearIndependent ℝ (esymm_basis' (n := n)) :=
  LinearIndependent.of_comp
    (symm_mln_vector_space n).subtype (esymm_indep n)

-- Same as above, but using the special character '⊤', defined by Submodule,
-- that represents the top module (in this case, symm_mln_vs n).
lemma symm_mln_submodule.b_indep' : LinearIndependent ℝ (esymm_basis' (n := n)) := by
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

@[simp]
lemma MvPolynomial.mlnSymm.exists_esymm_expansion
    {n : ℕ}
    {p : MvPolynomial (Fin n) ℝ}
    (hp : p ∈ symm_mln_vector_space n) :
    ∃ c : Fin (n + 1) → ℝ,
      (∑ i, c i • esymm (Fin n) ℝ ↑i) = p ∧
      ∀ (k : Fin (n + 1)),
        (homogeneousComponent ↑k) p =
          c k • (homogeneousComponent ↑k) (∑ x ∈ p.support, (MvPolynomial.monomial x) 1) ∧
        ((homogeneousComponent ↑k) p = 0 → c k = 0) := by

    /- We need to show there exists n total coefficients, {c₀, c₁, …, cₙ}, such that the polynomial p
    can be written as a sum over the n elementary symmetric polynomials, {e₀, e₁, …, eₙ},
    with exactly these weights. -/

    /- Polynomial p can be expanded into a sum of n total
    distinct homogeneous components. -/
    rw [symm_mln_submodule.homogeneousComponent.mln_n_components hp.hmln]

    /- Since p multilinear and symmetric, all monomials in the kth homogeneous
    component of p have the same the real valued coefficent, cₖ. -/
    choose c hc using MvPolynomial.mlnSymm.homogeneousComponent_eq_C_mul p hp

    /- Take exactly these c's. Let's show our choice of c's work. -/
    refine ⟨c, ?_⟩

    apply And.intro
    ·
      /- Consider the kth summand in both sums. -/
      apply Finset.sum_congr rfl

      intro k hk
      obtain ⟨hcomponent_eq, hcoeff_eq_zero⟩ := hc k

      /- Condition depending on wether the kth coefficient cₖ is zero or not. -/
      by_cases h : homogeneousComponent k p = 0

      /- Assume c = 0 -/
      · rw[h, hcoeff_eq_zero h, zero_smul ℝ (esymm (Fin n) ℝ ↑k)]

      /- Assume c ≠  0 -/
      ·
        /- From earlier, every monomial in homComp k of p has the same coefficient
        and therefore can be factored out. Then by lemma, what remains on the
        right handside is exactly equal to the kth elementary symmetric polynomial.
        -/
        rw[hcomponent_eq, MvPolynomial.mlnSymm.khomogeneous_component_is_esymmk hp h]
    ·
      rw [symm_mln_submodule.homogeneousComponent.mln_n_components hp.hmln] at hc
      exact hc



@[simp] -- The two sets are equal.
lemma symm_mln_submodule.esymm_span_eq (n : ℕ) :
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
    have := MvPolynomial.mlnSymm.exists_esymm_expansion hp
    refine ⟨this.choose, this.choose_spec.left⟩



-- This lemma was generated by ChatGPT, 6.3 Astra, one of the few places ChatGPT was used in the codebase.
@[simp]
lemma symm_mln_submodule.mem_span_esymm_basis_iff
  {n : ℕ}
  (x : symm_mln_vector_space n)
  : x ∈ Submodule.span ℝ (Set.range esymm_basis') ↔
    (x : MvPolynomial (Fin n) ℝ) ∈ Submodule.span ℝ
      (Set.range fun k : Fin (n + 1) ↦ esymm (Fin n) ℝ k) := by
  rw [← Submodule.apply_mem_span_image_iff_mem_span
        (symm_mln_vector_space n).injective_subtype,
      ← Set.range_comp] <;> rfl


@[simp]
-- Every symm_mln_vector is in the span of the basis.
lemma symm_mln_submodule.b_spans' :
    ⊤ ≤ Submodule.span ℝ (Set.range (esymm_basis' (n := n))) := by
      have := esymm_span_eq n
      rw [Submodule.ext_iff] at this
      rintro x hx
      rw [← Submodule.submoduleOf_self (symm_mln_vector_space n)] at hx
      have := (this x).mpr hx
      exact (mem_span_esymm_basis_iff x).mpr this

@[simp]
def symm_mln_submodule.symm_mln_basis : Basis (Fin (n + 1)) ℝ (symm_mln_vector_space n) :=
  Basis.mk (v := esymm_basis' (n := n)) b_indep b_spans'

@[simp]
lemma symm_mln_submodule.coe_esymm_basis' {n : ℕ} (k : Fin (n + 1)) :
    (esymm_basis' k : MvPolynomial (Fin n) ℝ) =
      esymm (Fin n) ℝ k := rfl


@[simp]
lemma symm_mln_submodule.coe_symm_mln_basis {n : ℕ} (k : Fin (n + 1)) :
    (symm_mln_basis k : MvPolynomial (Fin n) ℝ) =
      esymm (Fin n) ℝ k := by
  rw [symm_mln_basis, Basis.mk_apply]
  rfl

lemma symm_mln_submodule.symm_mln_basis_eq (k : Fin (n + 1)) :
    symm_mln_basis k = ⟨esymm (Fin n) ℝ k, esymm_mem n k⟩ :=
  Basis.mk_apply b_indep b_spans' k

@[simp]
lemma symm_mln_submodule.symm_mln_basis_apply (k : Fin (n + 1)) :
    (symm_mln_basis k : MvPolynomial (Fin n) ℝ) = esymm (Fin n) ℝ k :=
  congrArg Subtype.val (symm_mln_basis_eq k)

theorem symm_mln_submodule.expand_symm_mln_vector_space
    (n : ℕ)
    (p : symm_mln_vector_space n) :
    ((symm_mln_basis.repr p).sum fun k c => c • esymm_basis' k) = p := by
  simpa only [Finsupp.linearCombination_apply, symm_mln_basis, Basis.mk_apply] using
    symm_mln_basis.linearCombination_repr p

theorem symm_mln_submodule.expand_basisEsymm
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

#check (symm_mln_submodule.symm_mln_basis (n:= n)).repr.toFun

variable {M : Type*} [Zero M] {m n : ℕ} (h : m < n)


/-
theorem symm_mln_submodule.mlSym_sum_expansion {n : ℕ}
  (p : MvPolynomial (Fin n) ℝ)
  (hp : p ∈ symm_mln_vector_space (n := n)) :
  ∃ a : Fin (p.totalDegree+1) →₀ℝ,
    p = ∑ k : Fin (p.totalDegree + 1),
      MvPolynomial.C (a k) * MvPolynomial.esymm (Fin n) ℝ k
-/


theorem symm_mln_submodule.mlSym_sum_expansion {n : ℕ}
  (p : MvPolynomial (Fin n) ℝ)
  (hp : p ∈ symm_mln_vector_space (n := n)) :
  ∃ a : Fin (p.totalDegree+1) →₀ ℝ,
    p = ∑ k : Fin (p.totalDegree + 1),
      MvPolynomial.C (a k) * MvPolynomial.esymm (Fin n) ℝ k := by


      /- Since {esymmₖ}ₖ form a  basis for multilinear and symmetric polynomials,
      we get coefficients cₖ such that p can be expanded. -/
      simp_rw[MvPolynomial.C_mul']

      /- Since p multilinear and symmetric, all monomials in the kth homogeneous
      component of p have the same the real valued coefficent, cₖ. -/
      have := MvPolynomial.mlnSymm.exists_esymm_expansion hp
      obtain ⟨w, h1, h2⟩ := MvPolynomial.mlnSymm.exists_esymm_expansion hp
      let coeffs_nsupp := (Finsupp.equivFunOnFinite.symm w)

      /-
      1. 'coeffs_n' is a function with domain fin (n + 1).
      2. The target asks for a function with domain fin (p.deg + 1)
      3. But p.deg + 1 < n + 1
          Thus we need projection map to degree of p
      -/
      have hleq : p.totalDegree + 1 ≤ n + 1 := by grind [symm_mln_submodule.max_degree_leq_n hp.hmln]



      let fn_to_p  : Fin (p.totalDegree + 1) →₀ ℝ := coeffs_nsupp.comapDomain  (Fin.castLEEmb hleq) (by simp)


      /- Take exactly these c's. Let's show our choice of c's work. -/
      refine ⟨fn_to_p, ?_⟩
      conv => lhs; rw[symm_mln_submodule.homogeneousComponent.mln_n_components hp.hmln]
      rw [sum_fin_eq_sum_range fun i ↦ (homogeneousComponent ↑i) p]

      have : (∑ i ∈ Finset.range (n + 1), if h : i < n + 1 then (homogeneousComponent i) p else 0) = (∑ i ∈ Finset.range (p.totalDegree + 1), if h : i < (p.totalDegree + 1) then (homogeneousComponent i) p else 0) :=  by
            simp only [dite_eq_ite]
            rw [Finset.sum_ite_of_true, Finset.sum_ite_of_true]
            · symm
              apply Finset.sum_subset
              · grind
              · apply symm_mln_submodule.homogeneousComponent.eq_zero_ge_deg_p hp.hmln
            · grind
            · grind

      rw[this]
      simp

      rw [Finset.sum_ite_of_true]
      ·
        rw [sum_range fun i ↦ (homogeneousComponent i) p]
        apply Finset.sum_congr rfl
        intro x hx

        have := (Fin.castLEEmb hleq ) x
        specialize h2 (Fin.castLEEmb hleq x)
        have xval : (Fin.castLEEmb hleq) x = x.val := by aesop

        simp [xval] at h2
        obtain ⟨left, right⟩ := h2
        rw[left]
        unfold fn_to_p
        simp
        unfold coeffs_nsupp
        simp


        by_cases h_ne_ze : (homogeneousComponent ((Fin.castLEEmb hleq) x)) p ≠ 0
        ·
          -- nth_rw 1 [smul_right_inj ?_]
          have := MvPolynomial.mlnSymm.khomogeneous_component_is_esymmk hp (k:= (Fin.castLEEmb hleq) x) (n:=n) h_ne_ze
          rw[xval] at this
          rw[← this]
          simp
        ·
          push_neg at h_ne_ze
          specialize right h_ne_ze
          rw[← xval]
          aesop

      · grind


end
