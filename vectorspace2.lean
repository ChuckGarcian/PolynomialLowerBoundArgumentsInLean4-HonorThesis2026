import Mathlib.Data.Real.Basic
import Mathlib.Data.Finsupp.Multiset
import Mathlib.LinearAlgebra.Basis.Basic
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs

open Module MvPolynomial

noncomputable section

attribute [local simp] Submodule.coe_sum Submodule.coe_smul
  Submodule.coe_zero

/- A predicate that asserts a polynomial with real coefficients is
both multilinear and symmetric. -/
structure is_symm_mln_polynomial {n : ℕ} (p : MvPolynomial (Fin n) ℝ) : Prop where
  hsym : p.IsSymmetric
  hmln : p ∈ restrictDegree (Fin n) ℝ 1

-- ∑ t ∈ powerset Finset.univ, ∏ i ∈ t, MvPolynomial.X i = ↑((hammingNorm x).choose k)

/- Defines the set of multilinear and symmetric polynomials as a vector space. -/
/- TODO: Is there a way to declare this submodule/vector space in a way that is
similar to how Mathlib does it for the submodule of polynomials with restricted
degree, here: https://leansearch.net/doc/Mathlib.RingTheory.MvPolynomial.Basic.html#MvPolynomial.restrictDegree

The way they do it seems simpler.

The below can be thought of as analogous to the symmetric subspace.
the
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
    a real number. Let's prove that c•x is also in the set of multilinear symmetric
    polynomials. -/
    intro c x hx

    /- It is sufficient to show that cx is also symmetric and multilinear. -/
    change is_symm_mln_polynomial (c • x)

    /- Since x is in the set of multilinear symmetric polynomials, it is symmetric and multilinear. -/
    obtain ⟨hsym_x, hmln_x⟩ := hx

    /- By properties of symmetric polynomials, a constant multiple of a symmetric polynomial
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
  sorry

variable {n : ℕ}


@[simp]
def esymm_basis' (k : Fin (n + 1)) : symm_mln_vector_space n :=
  ⟨esymm (Fin n) ℝ k, esymm_mem n k⟩

@[simp] -- Elementary symmetric polynomials are a basis for mvpolynomials
lemma esymm_indep (n : ℕ) :
    LinearIndependent ℝ
      (fun k : Fin (n + 1) => esymm (Fin n) ℝ k) := by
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


lemma b_indep : LinearIndependent ℝ (esymm_basis' (n := n)) :=
  LinearIndependent.of_comp
    (symm_mln_vector_space n).subtype (esymm_indep n)

-- Same as above, but using the special character, 'T', defined by submodule that represents the top module (in this case symm_mln_vs n
attribute [local simp] Submodule.coe_sum Submodule.coe_smul
  Submodule.coe_zero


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


@[simp] -- two sets are equal
lemma esymm_span_eq (n : ℕ) :
    Submodule.span ℝ
      (Set.range (fun k : Fin (n + 1) => esymm (Fin n) ℝ k)) =
    symm_mln_vector_space n := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨k, rfl⟩
    apply esymm_mem
  · intro p hp
    sorry


@[simp]
-- This lemma was generated by chaptgpt, 6.3 astra, one of the few places chatgpt was used in the code base.
lemma mem_span_esymm_basis_iff {n : ℕ} (x : symm_mln_vector_space n) :
    x ∈ Submodule.span ℝ (Set.range esymm_basis') ↔
    (x : MvPolynomial (Fin n) ℝ) ∈ Submodule.span ℝ
      (Set.range fun k : Fin (n + 1) ↦ esymm (Fin n) ℝ k) := by
  rw [← Submodule.apply_mem_span_image_iff_mem_span
        (symm_mln_vector_space n).injective_subtype,
      ← Set.range_comp] <;> rfl


@[simp]
-- every symm_mln_vector is in the span of the basis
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

@[simp] -- chatpgpt
lemma coe_esymm_basis' {n : ℕ} (k : Fin (n + 1)) :
    (esymm_basis' k : MvPolynomial (Fin n) ℝ) =
      esymm (Fin n) ℝ k := rfl


@[simp] -- chatpgpt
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
  congrArg Subtype.val (symm_mln_basis_eq k)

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
