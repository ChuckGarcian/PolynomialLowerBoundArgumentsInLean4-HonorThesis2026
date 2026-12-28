import Mathlib.Data.Real.Basic
import Mathlib.Data.Finsupp.Multiset
import Mathlib.LinearAlgebra.Basis.Basic
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs
import Mathlib.LinearAlgebra.LinearIndependent.Defs
import Mathlib.Data.Finset.Sum
import Mathlib.LinearAlgebra.LinearIndependent.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.LinearAlgebra.Span.Basic

import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Real.Basic
import Mathlib.InformationTheory.Hamming
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.Polynomial.Degree.Defs
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.RingTheory.Polynomial.Pochhammer
import Mathlib.RingTheory.Binomial
import Mathlib.Topology.Defs.Basic
import Mathlib.Topology.UniformSpace.Real
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Continuous
import Mathlib.Tactic.Cases
import Mathlib.Data.Finset.Range
import Mathlib.Data.Finset.Sort
import Mathlib.Algebra.Group.Even
import Mathlib.Tactic.Basic
import Mathlib.SetTheory.Cardinal.Finite
import Init.Classical
import Mathlib.Data.Set.Card
import Mathlib.Logic.Function.Basic
import Mathlib.Tactic.Common
import Mathlib.Algebra.Ring.Parity
import Mathlib.Data.Finsupp.Defs
import Mathlib.Data.Finsupp.Indicator
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
import Mathlib.Combinatorics.Additive.AP.Three.Behrend
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Set.Card.Arithmetic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.InnerProductSpace.Convex
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Combinatorics.Additive.AP.Three.Defs
import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Data.Fintype.Fin
import Mathlib.Algebra.Notation.Indicator
import Mathlib.Data.Finsupp.Defs
import Mathlib.Data.Finsupp.Fintype
import Mathlib.Data.Finsupp.Basic
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Logic.Equiv.Fintype
import Mathlib.Algebra.Order.Group.End

import MyProject.symm_mln_vectorspace_defs


open Equiv Equiv.Perm

open Finsupp Fintype




open Nat hiding log
open Finset Metric Real WithLp
open Set Finset
open MvPolynomial BigOperators Finset Fintype Polynomial
open Equiv (Perm)
open scoped Pointwise


open Finset Finsupp

open Module MvPolynomial

noncomputable section

@[simp]
lemma lma1226
  {n d : ℕ}
  (p : MvPolynomial (Fin n) ℝ)
  (hpsymm : IsSymmetric p)
  (hpdeg : p ∈ restrictDegree (Fin n) ℝ 1)
  : p.totalDegree = d + 1 →
  ∀ b ∈ powersetCard (d + 1) Finset.univ, (∑ x ∈ b, single x 1) ∈ p.support
    := by

    classical
    by_contra

    push_neg at this

    unfold IsSymmetric at hpsymm

    obtain ⟨hdeq, b, hb, hbneqsupp⟩ := this
    simp_all only [mem_powersetCard, Finset.subset_univ, true_and, MvPolynomial.mem_support_iff,
      ne_eq, Decidable.not_not]
    sorry

@[simp]
/- Two finitely supported functions with binary values, x and y, (bit vectors) if they
have the same hamming weight, then they are permutation invariant. -/
/- Todo: It seems that this lemma can significantly be reduced by using
'Equiv.Perm.exists_map_finset_eq' -- as I essentially reprove that here by first
prinicipals. -/
lemma eq_deg_iff_perm_inv
    {n : ℕ}
    (x : Fin n →₀ ℕ)
    (y : Fin n →₀ ℕ)
    (hx : ∀ i ∈ x.support, x i = 1)
    (hy : ∀ i ∈ y.support, y i = 1) :
    x.degree = y.degree ↔
      ∃ τ : Perm (Fin n), Finsupp.equivMapDomain τ x = y := by

      -- Helper fact that will make using grind easier
      /- Fix a monomial m in p. The sum of all the exponents in m equals the
      number of non-zero exponents of m (the cardinality of the support of m's exponent vector).
      -/
      have hcardx : (∑ i ∈ x.support, x i) = x.support.card := by
          rw [Finset.card_eq_sum_ones x.support]
          apply Finset.sum_congr
          grind
          apply hx

      have hcardy : (∑ i ∈ y.support, y i) = y.support.card := by
          rw [Finset.card_eq_sum_ones y.support]
          apply Finset.sum_congr
          grind
          apply hy

      replace hcardx : ∑ i ∈ x.support, x i = #x.support := by grind
      replace hcardy : ∑ i ∈ y.support, y i = #y.support := by grind

      /- Now let's prove the claim -/
      apply Iff.intro
      ·
        intro h

        /- Simplify assumption to fact about their cardinalities -/
        rw [degree_apply y] at h
        rw [degree_apply x] at h
        have hcard : (#x.support = #y.support) := by grind

        /- Since x and y have the same hammingweight, there exists some bijective map betweeen them. -/
        /- Define canidate permutation map, by using fact their cardinalities are equal  -/
        let τ : Perm (Fin n) :=   ((Finset.equivOfCardEq hcard).symm.extendSubtype).symm

        /- Helper that shows 'Equiv.extendSubtype' commutes with 'Equiv.symm',
        for values in Supp (x). -/
        have τhelper : ∀ i ∈ x.support,
              (Finset.equivOfCardEq hcard).symm.extendSubtype.symm i =
                  (Finset.equivOfCardEq hcard).extendSubtype i := by
                /- Assume i ∈ Supp (x) -/
                intro i hi

                /- Show τ i ∈ Supp (y) -/
                rw [symm_apply_eq (Finset.equivOfCardEq hcard).symm.extendSubtype,
                Equiv.extendSubtype_apply_of_mem (Finset.equivOfCardEq hcard) i hi]

                /- Let j = τ(i) ∈ Supp (y) -/
                set j := (Finset.equivOfCardEq hcard) ⟨i, hi⟩
                have hj : (j : Fin n) ∈ y.support := by apply SetLike.coe_mem

                /- Finally, show τ⁻¹(j) = i -/
                rw[Equiv.extendSubtype_apply_of_mem (Finset.equivOfCardEq hcard).symm j hj]
                unfold j
                simp

        /- Let' show our choice of τ works. -/
        refine ⟨τ, ?_⟩
        apply Finsupp.ext

        intro i
        rw [Finsupp.equivMapDomain_apply]
        unfold τ
        simp

        have : ∀ i : Fin n, (Equiv.symm τ) i ∈ x.support ↔ i ∈ y.support := by
          intro i

          apply Iff.intro
          /- Assume τ⁻¹ i ∈ Supp (x) -/
          ·
            -- Rewrite the goal in terms of  j ∈ Supp (x) such that τ (j) = i
            obtain ⟨j, hj⟩ := show (∃ j, τ j = i) by refine ⟨τ.symm i, τ.apply_symm_apply i⟩
            rw[← hj]
            simp only [symm_apply_apply]

            intro h
            unfold τ

            -- Transforms goal into a proof that an element of type '↥y.support' is in y.support
            specialize τhelper j h
            rw[τhelper]
            rw[Equiv.extendSubtype_apply_of_mem (Finset.equivOfCardEq hcard) j h]
            simp

          /- Assume i ∈ Supp (y) -/
          ·
            intro h
            rw[Equiv.symm_symm]
            simpa using
                    by simp_rw[Equiv.extendSubtype_apply_of_mem (Finset.equivOfCardEq hcard).symm i h]; grind

        grind

      /- Backward direction -/
      ·
        /- Assume there is a permutation such that τ x = y -/
        intro h
        obtain ⟨τ, h⟩ := h


        /- by Definition of degree, our goal is equivelent to the task of
        showing the sum over the supports of x and y are equal. -/
        rw [← equivCongrLeft_apply τ x] at h
        rw [degree_eq_sum x]
        rw [degree_eq_sum y]


        /- The permutation map acts as a an bijective equivlence between the supports
        of both x and y, therefore the sums must be equal since the range of x and y
        are constrained to zero and one. -/
        apply Finset.sum_equiv τ
        ·
          intro i
          grind
        ·
          intro i hi
          rw[← Equiv.eq_symm_apply] at h
          rw [Finsupp.ext_iff] at h
          specialize h i
          exact h


theorem MvPolynomial.IsSymmetric.homogeneousComponent {σ R : Type*} [CommSemiring R]
    {p : MvPolynomial σ R} (hp : p.IsSymmetric) (k : ℕ) :
    (homogeneousComponent k p).IsSymmetric := fun e => by rw [rename_homogeneousComponent]; rw[hp e]

    -- but this does not work by rw [rename_homogeneousComponent hp e]

/- Fact: All exponent vectors of a multlinear are binary bit vectors -/
lemma hbit
    {ψ : MvPolynomial (Fin n) ℝ}
    (hψ_mln : ψ ∈ restrictDegree (Fin n) ℝ 1)
    {α : Fin n →₀ ℕ}
    (hα : α ∈ ψ.support)
    : ∀ i ∈ α.support, α i = 1 := by
      intro i hi
      rw [mem_restrictDegree (Fin n) ψ 1] at hψ_mln
      specialize hψ_mln α hα i
      grind

lemma MvPolynomial.mlnSymm.homogeneousComponent_eq_C_mul_esymm
    {n : ℕ}
    (p : MvPolynomial (Fin n) ℝ)
    (hp : p ∈ symm_mln_vector_space n)
    (k : Fin (n + 1))
    :
    ∃ c : ℝ,
      homogeneousComponent k p = c • homogeneousComponent k (∑ x ∈ p.support, monomial x 1)
      ∧
      (homogeneousComponent k p = 0 → c = 0)
    := by

  obtain ⟨hp_symm, hp_mln⟩ := hp

  -- have hq_symm: (homogeneousComponent k p).IsSymmetric := MvPolynomial.IsSymmetric.homogeneousComponent hp_symm k
  -- have hq_mln : (homogeneousComponent k p) ∈ restrictDegree (Fin n) ℝ 1 := by  sorry
  -- have hq_deg_eq_k : (homogeneousComponent k p).totalDegree = k := by sorry

  /- Fix a monomial m in p. The sum of all the exponents in m equals the
  number of non-zero exponents of m (the cardinality of the support of m's exponent vector).
  -/
  have hcard : ∀ m ∈ p.support,
      (∑ i ∈ m.support, m i) = m.support.card :=
      fun m hm => by
      rw [Finset.card_eq_sum_ones m.support]
      exact Finset.sum_congr rfl (by apply hbit hp_mln hm)

  /- Choose an arbitrary coefficient in homogenuous component k of polynomial p. -/
  let c : ℝ := if h : {m ∈ p.support | m.degree = k.val}.Nonempty then p.coeff h.choose else 0

  /- Let's show every monomial in q has the same coefficient c -/

  /- Let's show every exomponent vector in Supp(p) with equal hamming weight
  also have equal coefficients. -/
  have hqcoeffs_all_eq :
    ∀ m ∈ {s ∈ p.support | s.degree = k.val},
      ∀ n ∈ {s ∈ p.support | s.degree = k.val},
        p.coeff m = p.coeff n := by

      /- Fix any two exponent vectors, x and y,
      in the support of the the homogenius component k of polynomial p. -/
      suffices ∀ y ∈ p.support, ∀ x ∈ p.support, y.degree = x.degree → p.coeff y = p.coeff x from by grind
      intro y hy x hx heq
      /- (1) Since they have equal hamming weights, there exists a permutation map τ, such that
      τ (x) = y
      -/
      have h : ∃ τ, equivMapDomain τ y = x := (eq_deg_iff_perm_inv y x (hbit hp_mln hy) (hbit hp_mln hx)).mp heq
      obtain ⟨τ, hτ⟩ := h

      /- (2) Let's first show that τ (y) = x implies cₓ = c_y where cₓ and c₞ are
      the monomial coefficients, of polynomial p, that are indexed by x and y respectively.  -/
      have : Finsupp.equivMapDomain τ y = x → p.coeff y = p.coeff x := by
        intro a
        /- Fact about Coeffcients under renaming of their variables -/
        have := (MvPolynomial.coeff_rename_mapDomain
                (f:=τ)
                (hf := τ.injective)
                p
                )

        unfold IsSymmetric at hp_symm

        -- Using the fact that p is symmetric, we can simplify
        specialize hp_symm τ
        specialize this y

        -- Coefficients under a map
        rw[hp_symm] at this
        rw [← equivMapDomain_eq_mapDomain τ y] at this
        rw[← this]
        rw[a]


      /- By (1) and (2) we get the claim. -/
      exact this hτ

  have hc : ∀ m ∈ {m ∈ p.support | m.degree = k.val}, p.coeff m = c := by
    intro m hm
    unfold c

    /- We discuss the two cases depending on whether S is empty or not -/
    split

    /- Assume S is not empty -/
    case isTrue hS_nempty =>
      apply hqcoeffs_all_eq m hm hS_nempty.choose hS_nempty.choose_spec

    /- Assume S is empty; this is a contradiction since p has degree k -/
    case isFalse hS_empty => grind

  /- Finally, we show our choice of c works -/
  refine ⟨c, ?_⟩

  -- The k degree homogeneous component of p (all monomials of p with degree k)
  rw[homogeneousComponent_apply]

  -- We can show the left
  sorry
/-
  homogeneousComponent_C_mul
  calc
    _ = ∑ d ∈ {m ∈ p.support | m.degree = k.val}, c • (monomial d) (1 : ℝ) := by sorry
    _ = c • ∑ d ∈ {m ∈ p.support | m.degree = k.val}, (monomial d) 1 := by simp only [MvPolynomial.smul_eq_C_mul, Finset.mul_sum, MvPolynomial.monomial_eq, Finsupp.prod_pow]
    _ = c • esymm (Fin n) ℝ k.val := by rw[k_homogeneous_component_is_esymm p (by sorry) (by sorry) (k:= k)]
-/
/-
  calc
    _ = ∑ d ∈ {m ∈ p.support | m.degree = k.val}, (monomial d) c := by exact Finset.sum_congr rfl fun d hd => by rw [hc d hd]
    _ = c • ∑ d ∈ {m ∈ p.support | m.degree = k.val}, ∏ a, MvPolynomial.X a ^ d a := by simp only [MvPolynomial.smul_eq_C_mul, Finset.mul_sum, MvPolynomial.monomial_eq, Finsupp.prod_pow]
    _ = c • esymm (Fin n) ℝ k.val := by rw[k_homogeneous_component_is_esymm p (by sorry) (by sorry) (k:= k)]
-/


/-
lemma k_homogeneous_component_is_esymm
    {n k : ℕ}
    (p : MvPolynomial (Fin n) ℝ)
    (hbit : ∀ m ∈ p.support, ∀ i ∈ m.support, m i = 1)
    (hcard : ∀ m ∈ p.support,
      (∑ i ∈ m.support, m i) = m.support.card)
    (hfull : ∀ b ∈ powersetCard (k) Finset.univ,
      (∑ x ∈ b, Finsupp.single x 1) ∈ p.support) :
    ∑ x ∈ {m ∈ p.support | m.degree = k},
      ∏ a, MvPolynomial.X a ^ x a =
        esymm (Fin n) ℝ (k) := by
-/

/- Homogeneous component of polynomial p that is multlinear and has a n choose k
monomials is exactly the kth elementary polynomial. -/
lemma k_homogeneous_component_is_esymm
    {n : ℕ}
    {k : Fin (n + 1)}
    {p : MvPolynomial (Fin n) ℝ}
    (hp : p ∈ symm_mln_vector_space n)
    (h_ne_ze : homogeneousComponent k p ≠ 0)
    : homogeneousComponent k (∑ x ∈ p.support, monomial x 1) = esymm (Fin n) ℝ k := by sorry

#exit

  -- simp_rw[degree_eq_sum]
  have h (x : Fin n →₀ ℕ) :
    ∑ i ∈ x.support, x i = ∑ i, x i := Finsupp.sum_fintype x (fun _ a => a) (fun _ => rfl)

  simp only [← h]

  -- Let's show there is a bijection between the sets sets that both polynomiasl sum over
  unfold esymm
  refine Finset.sum_bij ?_ ?_ ?_ ?_ ?_

  -- map from support of input polynomial to support of esymmm
  · exact fun a _ => a.support

  --  function is Well-defined
  · intro a ha
    grind

  -- Injectivity
  · intro a1 ha1 a2 ha2 heq
    grind


  -- Surjectivity
  · intro b hb
    simp only [mem_filter, MvPolynomial.mem_support_iff, ne_eq, exists_prop]

    -- Let's prove that the exponent vector that puts 1 for every i ∈ b works
    refine ⟨Finsupp.indicator b (fun i _ => 1), ?_, ?_⟩
    · apply And.intro

      -- Prove that the coefficent of our choice in p is non-zero
      · simpa [indicator_eq_sum_single b fun x ↦ 1] using
          (hfull b hb)

      -- Prove that indeed the total degree of the monomial given by choice vector is equal to k
      · simp
        rw [indicator_eq_sum_single b fun x ↦ 1,
        show (∑ x ∈ b, single x 1).support =  b by
          ext α;
          rw [support_sum_eq_biUnion b ?_];
          grind; simp]
        grind

    -- Prove that the support of our chosen vector equals b
    · aesop

  -- Equality of summands
  · simp
    intro α h1 h2
    simp_all only [MvPolynomial.mem_support_iff, ne_eq, Finsupp.mem_support_iff, not_false_eq_true]

    -- Rewrite rhs into a conditional product that sets each factor to either 1 or k dependeing on wether k ∈ a.support, for k =0,1,2…, n
    rw [← Fintype.prod_ite_mem α.support MvPolynomial.X]

    -- Left hand side can be written as a product as i ranges from 0 to n, of conditional factors such that each factor is X^{aᵢ} only if a ∈ a.support, and 1 other wise
    have : ∏ i : Fin n, ((MvPolynomial.X (σ := Fin n) (R:=ℝ)) i )^ α i =  ∏ i : Fin n, if (i ∈ α.support) then MvPolynomial.X i else 1 := by
      /- Let i ∈ {0,1, …, n}, let's show x^{αᵢ} = condtional -/
      simp; congr; funext i; split

      /- Deconstruct conditional function by cases. -/
      /- Assume αᵢ = 0. -/
      case isTrue hze =>
        simp_all only [not_false_eq_true, pow_zero]

      /- Now assume αᵢ > 0 -/
      case isFalse hnze =>
        simp_all only [not_false_eq_true, one_ne_zero, pow_one]

    grind
