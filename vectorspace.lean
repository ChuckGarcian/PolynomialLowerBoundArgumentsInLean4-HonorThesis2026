import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Polynomial.Basis
import Mathlib.LinearAlgebra.Basis.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.Data.Set.Operations
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

open Polynomial Module MvPolynomial Set BigOperators

noncomputable section

#check Basis.linearCombination_repr

def esymm_is_basis'
  (b : ℕ → ℝ[X])
  (b_indep : LinearIndependent ℝ b)
  (b_spans : ∀ v, v ∈ Submodule.span ℝ (Set.range b))
  : Basis ℕ ℝ ℝ[X] := Basis.mk b_indep (fun v _ ↦ b_spans v)

variable (p : ℝ [X])

-- #check ((basisMonomials ℝ).repr p)

-- theorem expand_basisMonomials (p : ℝ[X]) :
--     (((basisMonomials ℝ).repr p).sum fun n a => a • monomial n 1) = p := by
--   have := (basisMonomials ℝ).linearCombination_repr p

--   -- apply this
--   rw [Finsupp.linearCombination_apply] at this

--   rw [coe_basisMonomials] at this

#check Polynomial.basisMonomials ℝ

  /-
  Here is my infoview:

    p : ℝ[X]
    this : (((basisMonomials ℝ).repr p).sum fun i a ↦ a • (basisMonomials ℝ) i) = p
    ⊢ (((basisMonomials ℝ).repr p).sum fun n a ↦ a • (Polynomial.monomial n) 1) = p

  -- How does lean4 know to transform (basisMonomials ℝ) into monomial n?

  -- -/

/- A predicate that asserts a polynomial with real coefficients is
both multilinear and symmetric. -/
structure is_symm_mln_polynomial {n : ℕ}
    (p : MvPolynomial (Fin n) ℝ) : Prop where
    hsym : MvPolynomial.IsSymmetric p
    hmln : p ∈ MvPolynomial.restrictDegree (Fin n) ℝ 1

-- ∑ t ∈ powerset Finset.univ, ∏ i ∈ t, MvPolynomial.X i = ↑((hammingNorm x).choose k)

#check ∑ S ∈ (Finset.univ : Finset (Fin (n + 1))).powerset, ∏ i ∈ S, MvPolynomial.X i


#check Submodule.span

/- Defines the set of multilinear and symmetric polynomials as a vector space. -/
/- TODO: Is there a way to declare this submodule/vector space in a way that is
similar to how Mathlib does it for the submodule of polynomials with restricted
degree, here: https://leansearch.net/doc/Mathlib.RingTheory.MvPolynomial.Basic.html#MvPolynomial.restrictDegree

The way they do it seems simpler.

-/
def symm_mln_vector_space (n : ℕ): Submodule ℝ (MvPolynomial (Fin n) ℝ) where
  /- The set of polynomials that are multilinear and symmetric. -/
  carrier := {p | is_symm_mln_polynomial p}

  /- The set of multilinear symmetric polynomials is closed under addition. -/
  add_mem' := by
    /- Assume a and b are symmetric, multilinear polynomials. -/
    intro a b ha hb

    /- Let's show they are closed under addition. -/

    /- Since a and b are in the set of multilinear symmetric polynomials, they
    are both individually symmetric and multilinear. -/
    rw [mem_ofPred] at ha
    rw [mem_ofPred] at hb

    obtain ⟨hsym_a, hmln_a⟩ := ha
    obtain ⟨hsym_b, hmln_b⟩ := hb

    /- It is sufficient to show that a + b is also symmetric and multilinear. -/
    refine mem_ofPred.mpr ?_
    refine { hsym := ?_, hmln := ?_ }

    /- First, the sum of two symmetric polynomials is symmetric. Thus, a + b is also
    symmetric. -/
    (expose_names; exact IsSymmetric.add hsym_a hsym_b)


    /- Secondly, since the set of multilinear polynomials is itself a vector space and since
    a and b are both individually multilinear, we get that a + b must also be multilinear. -/
    rw [Submodule.add_mem_iff_left (restrictDegree (Fin n) ℝ 1) ?_]
    repeat assumption

  /- The set contains a zero element. -/
  zero_mem' := by
    /- This is true since 0 is both symmetric and multilinear. -/
    refine mem_ofPred.mpr ?_
    refine { hsym := ?_, hmln := ?_ }
    exact IsSymmetric.zero
    exact Submodule.zero_mem (restrictDegree (Fin n) ℝ 1)

  /- The set is closed under multiplication by constants in ℝ. -/
  smul_mem' := by
    /- Assume x is in the set of multilinear, symmetric polynomials and let c be
    a real number. Let's prove that c•x is also in the set of multilinear symmetric
    polynomials. -/
    intro c x hx

    /- It is sufficient to show that cx is also symmetric and multilinear. -/
    refine mem_ofPred.mpr ?_
    refine { hsym := ?_, hmln := ?_ }

    /- Since x is in the set of multilinear symmetric polynomials, it is symmetric and multilinear. -/
    rw [mem_ofPred] at hx
    obtain ⟨hsym_x, hmln_x⟩ := hx

    /- By properties of symmetric polynomials, a constant multiple of a symmetric polynomial
    is still a symmetric polynomial. -/
    exact IsSymmetric.smul c hsym_x

    /- Since the set of multilinear polynomials is a vector space and since x is in such a set,
    cx must also be a multilinear polynomial. -/
    refine Submodule.smul_mem (restrictDegree (Fin n) ℝ 1) c ?_
    exact hx.hmln

-- @[simp]
-- def esymm_vecs (n : ℕ) : ℕ → MvPolynomial (Fin n) ℝ := esymm (Fin n) ℝ x

/- Elementary symmetric polynomials are a basis for the submodule spanned by them  -/

@[simp]
lemma esymm_indep
  (n : ℕ)
  : LinearIndependent ℝ (esymm (Fin n) ℝ) (M :=MvPolynomial (Fin n) ℝ) := by sorry

-- @[simp]
-- lemma esymm_spans
--   (n : ℕ)
--   : ∀ v, v ∈ Submodule.span ℝ (Set.range (esymm (Fin n) ℝ)) := by sorry

-- lemma esymm_spans'
--   (n : ℕ)
--   : ∀ v, v ∈ Submodule.span ℝ {esymm (Fin n) ℝ k | k : ℕ } := by sorry

example : {esymm (Fin n) ℝ k | k : ℕ } = (Set.range (esymm (Fin n) ℝ)) := by rfl

@[simp]
def esymm_is_basis
  (n : ℕ)
  : Basis ℕ ℝ (Submodule.span ℝ (Set.range (esymm (Fin n) ℝ))) := Module.Basis.span (esymm_indep n)  -- where we use the fact that a linear independent set of vectors also spans a submodule

variable {K : Type*} [Field K] {V : Type*} [AddCommGroup V] [Module K V]

section

variable {ι : Type*} (B : Basis ι K V) (v : V) (i : ι)

-- The basis vector with index ``i``
#check (B i : V)

-- the linear isomorphism with the model space given by ``B``
#check (B.repr : V ≃ₗ[K] ι →₀ K)

#check @B

-- the component function of ``v``
#check (B.repr v : ι →₀ K)

-- the component of ``v`` with index ``i``
#check (B.repr v i : K)

variable {K : Type*} [Field K] {V : Type*} [AddCommGroup V] [Module K V]

variable (n: ℕ)

#check esymm (Fin n) ℝ

#check esymm_is_basis n

/- Two vector spaces are equal -/

lemma MS_le_E : (symm_mln_vector_space n) ≤ Submodule.span ℝ (Set.range (esymm (Fin n) ℝ)) := by sorry
lemma E_le_MS : Submodule.span ℝ (Set.range (esymm (Fin n) ℝ)) ≤ symm_mln_vector_space n := by sorry

@[simp]
lemma esymm_eq_mln_symm : symm_mln_vector_space n  = Submodule.span ℝ (Set.range (esymm (Fin n) ℝ)) := le_antisymm (MS_le_E (n:=n)) (E_le_MS (n:=n))

@[simp]
theorem coe_basisEsymm (n : ℕ) : (fun k : ℕ => ((esymm_is_basis n k) : MvPolynomial (Fin n) ℝ)) = fun s => (esymm (Fin n) ℝ s)  := by simpa [funext_iff]
-- theorem coe_basisEsymm' (n : ℕ) : ((esymm_is_basis n) : ℕ → (MvPolynomial  (Fin n) ℝ)) = fun s => (esymm (Fin n) ℝ s)  := by simpa [funext_iff]

-- example (U : SunLike : FunLike (Basis ι R M) ι M where
  -- coe b i := b.repr.symm (Finsupp.single i 1)
  -- coe_injective f g h := repr_injective <| Libmodule K V) : Module K U := inferInstance
-- example (U : Submodule K V) : Module K {x : V // x ∈ U} := inferInstance


#print Subtype
#check Subtype.mk

-- #check FinsuFinsupppp.linearCombination_apply
#check (esymm_is_basis n).repr

#check (Submodule.span ℝ (Set.range (esymm (Fin n) ℝ))).subtype

example
    (n : ℕ)
    (p : MvPolynomial (Fin n) ℝ)
    (hp : p ∈ Submodule.span ℝ (Set.range (esymm (Fin n) ℝ))) :
    (Submodule.span ℝ (Set.range (esymm (Fin n) ℝ))) := ⟨p, hp⟩

theorem expand_basisEsymm_as_exists
    (n : ℕ)
    (p : MvPolynomial (Fin n) ℝ)
    (hp : p ∈ Submodule.span ℝ
      (Set.range (esymm (Fin n) ℝ))) :
    ∃ a : ℕ →₀ ℝ,
      a.sum (fun x c => c • esymm (Fin n) ℝ x) = p := by exact Finsupp.mem_span_range_iff_exists_finsupp.mp hp

theorem expand_from_submodule_esymm
    (n : ℕ)
    (p : MvPolynomial (Fin n) ℝ)
    (hp : p ∈ Submodule.span ℝ
      (Set.range (esymm (Fin n) ℝ))) :
    ∃ a : ℕ →₀ ℝ,
      a.sum (fun x c => c • esymm (Fin n) ℝ x) = p := by exact Finsupp.mem_span_range_iff_exists_finsupp.mp hp

theorem expand_from_submodule_mln_symm
    (n : ℕ)
    (p : MvPolynomial (Fin n) ℝ)
    (hp : p ∈ symm_mln_vector_space n):
    ∃ a : ℕ →₀ ℝ,
      a.sum (fun x c => c • esymm (Fin n) ℝ x) = p := by
      suffices p ∈ Submodule.span ℝ (Set.range (esymm (Fin n) ℝ)) from Finsupp.mem_span_range_iff_exists_finsupp.mp this
      simp_all only [esymm_eq_mln_symm]


theorem expand_basisEsymm
    (n : ℕ)
    (p : MvPolynomial (Fin n) ℝ)
    (hp : p ∈ Submodule.span ℝ (Set.range (esymm (Fin n) ℝ)))
    : (((esymm_is_basis n).repr  ⟨p, hp⟩).sum fun x a => a • (esymm (Fin n) ℝ x)) = p := by

    -- rw[(esymm_is_basis n).linearCombination_repr ⟨p, hp⟩]
    have h1 := ((esymm_is_basis n).linearCombination_repr ⟨p, hp⟩)

    -- simp
    -- have:= (Submodule.span ℝ (Set.range (esymm (Fin n) ℝ))).subtype ⟨p , hp⟩
    have h := (esymm_is_basis n).linearCombination_repr ⟨p, hp⟩

    rw [Finsupp.linearCombination_apply] at h
    rw[Finsupp.sum] at h


    have := congrArg (fun x => (Submodule.span ℝ (Set.range (esymm (Fin n) ℝ))).subtype x) h

    rw[Submodule.subtype_apply] at this
    simp at this

    rw[Finsupp.sum]
    simp
    exact this



#exit

/-
    have := (coe_basisEsymm n)

    n : ℕ
p : MvPolynomial (Fin n) ℝ
this✝ : (((esymm_is_basis n).repr p).sum fun i a ↦ a • (esymm_is_basis n) i) = p
this : esymm_vecs n =
⊢ (((esymm_is_basis n).repr p).sum fun x a ↦ a • esymm (Fin n) ℝ x) = p






theorem expand_basisEsymm'
    (n : ℕ)
    (p : MvPolynomial (Fin n) ℝ)
    : ∑ x ∈ ((esymm_is_basis n).repr p).support, (((esymm_is_basis n).repr p) x) • (esymm (Fin n) ℝ x) = p := expand_basisEsymm n p

#check Submodule.span


#exit

#check Submodule.span

/--
**Helper Lemma: Sum of difference functions equals zero**

When we have two linear combinations that are equal, the sum of their
difference over the union of their supports equals zero.

This technical lemma supports the proof of linear combination uniqueness.
-/

lemma sum_diff_eq_zero_of_equal_combinations
  (s t : Finset V) (f g : V → K)
  (hf0 : ∀ v ∉ s, f v = 0) (hg0 : ∀ v ∉ t, g v = 0)
  (heq : Finset.sum s (fun v => f v • v) = Finset.sum t (fun v => g v • v)) :
  (Finset.sum (s ∪ t) fun v => (f - g) v • v) = 0 := by
  -- Use the distributive property of subtraction over scalar multiplication
  simp only [Pi.sub_apply, sub_smul]

  -- Split the sum in two
  rw[sum_sub_distrib]

  -- Use subset properties to convert the sums back to the original sets
  have hs_sub : s ⊆ s ∪ t := by simp
  have ht_sub : t ⊆ s ∪ t := by simp
  rw [(sum_subset hs_sub (fun v _ h => by rw[hf0 v h]; simp [zero_smul])).symm]
  rw [(sum_subset ht_sub (fun v _ h => by rw[hg0 v h]; simp [zero_smul])).symm]

  -- Use the fact that the two sums are equal to finish the proof
  rw[heq]
  simp

-/
