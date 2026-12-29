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

/-
Two ideas for generalizations:

~~1. Assume p is in symm_mln: x and y eq deg iff x and y both in supp homogenus component k of p~~
2. Assume p is in symm_mln: x and y both in supp homogenus component k of p, then p.coef x = p.ceoff y.
-/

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

  /- Let's first show every exponent vector in Supp(p) with equal hamming weight
  also has equal coefficients. -/
  have hqcoeffs_all_eq :
    ∀ m ∈ {s ∈ p.support | s.degree = k.val},
      ∀ n ∈ {s ∈ p.support | s.degree = k.val},
        p.coeff m = p.coeff n := by

      /- Fix any two exponent vectors, x and y,
      in the support of the the homogenius component k of polynomial p. -/
      suffices ∀ y ∈ p.support, ∀ x ∈ p.support, y.degree = x.degree → p.coeff y = p.coeff x from by grind
      /-
      (1) Every element the support of p has same degree then their coefficients are equal.
      (2) By h the kth homognenus component of p is nonzero, this means there is is some vector w
      in p with with degree equal to k and that has coefficient not zero.


      -/
      intro y hy x hx heq
      /- (1) Since they have equal hamming weights, there exists a permutation map τ, such that
      τ (x) = y. -/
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


lemma MvPolynomial.mlnSymm.powersetCard_mem_supp
    {n : ℕ}
    {k : Fin (n + 1)}
    {p : MvPolynomial (Fin n) ℝ}
    (hp : p ∈ symm_mln_vector_space n)
    (h_ne_ze : homogeneousComponent k p ≠ 0)
    : ∀ b ∈ powersetCard k Finset.univ,
      (∑ x ∈ b, Finsupp.single x 1) ∈ p.support := by

/-
TODO: Refactor this into two parts: the core insight of this proof is the following ∀ τ : Perm (Fin n), d ∈ (homogeneousComponent k p).support ↔ equivMapDomain τ d ∈ (homogeneousComponent k p).support
That is: Let p be a symmetric multilinear polynomial, for any permutation map on
n indices, τ ∈ Sₙ, we have v ∈ HomogeneousCompₖ (p) iff  R_τ (v) ∈ HomogeneousCompₖ (p).
-/
      obtain ⟨hp_symm, hp_mln⟩ := hp

      intro s hs
      /-
    Proof Idea:
      We need to show any bit vector, with hamming weight k, is in the support of p
      for k = 0,1,…, n. Fix a bit vector hamming weight k, call it u. Perform the following:
              0. Assume u ∉ Supp (p) and w ∈ Supp (p), with |w| = k
              1. τ (w) = u , then u ∉ Supp (p),
              2. Thus w ∉ Supp (τ p)
              3. Since P is symmetric, w ∉ Supp (p)
              4. By (0) and (3), this is absurd
      -/

      /- Since the kth homogeneous component of p is not zero, there is some
      non-zero coefficient in p with degree equal to k. Call such an element v.-/
      rw [ne_zero_iff] at h_ne_ze
      obtain ⟨w, h⟩ :=  h_ne_ze
      set  v := ∑ x ∈ s, single x 1

      /- Unfold facts about w -/
      have w_supp_hc : w ∈ ((homogeneousComponent k) p).support := by grind
      have w_supp_p : w ∈ p.support := by rw[support_homogeneousComponent] at w_supp_hc; aesop
      have w_deg_eq : w.degree = k := by rw[support_homogeneousComponent] at w_supp_hc; aesop

      /- Since Since s is a subset of {0,…, n} and is of size n, and since v is a sum
      of finitely supported functions with a one at the indices in s, Deg(v) = k. -/
      have hv_deg : v.degree = k := by
        unfold v
        have s_card := (Finset.mem_powersetCard.mp hs).right
        rw [map_sum Finsupp.degree (fun x ↦ single x 1) s]
        aesop

      -- v has only ones
      have : ∀ i ∈ v.support, v i = 1 := by
        intro i hi;
        unfold v at hi; unfold v;
        rw [← indicator_eq_sum_single s fun x ↦ 1]
        aesop
        grind


      /- Assume v ∉ p -/
      by_contra h_contra
      simp at h_contra


      /- Since they have equal degree, there exists some permutation that pew_deg_eqrmutes d into v. -/
      have h : ∃ τ, equivMapDomain τ v = w := (eq_deg_iff_perm_inv v w (this) (hbit hp_mln w_supp_p)).mp  (by rw[← w_deg_eq] at hv_deg; exact hv_deg)
      obtain ⟨τ, hτ⟩ := h

      /- If a permutation map exists Rₜ such that Rₜ (v) = w but v ∉ Supp (p), then w ∉ Supp p -/


      /- By lemma, the claim is true in general for some map on any finite support function . -/
      -- TODO: I need to factor this out as it's own independent result and call it 'Equiv.equiv_coeff_rename_eq_zero'
      have hrename := coeff_rename_eq_zero τ p w
      have : (∀ (u : Fin n →₀ ℕ), mapDomain (⇑τ) u = w → p.coeff u = 0) := by

        intro u hu
        rw [← equivMapDomain_eq_mapDomain τ u] at hu

        /- It remains to show that the condition that the map be a permutation map forces
        only u = v -/
        have : u = v:= by

          /- Assume u ≠ v -/
          by_contra hh_contra
          push_neg at hh_contra


          /- By assumption the images of u and v are equal under the permutation map Rτ -/
          have images_eq : equivMapDomain τ u = equivMapDomain τ v := by rw[hτ.symm] at hu; exact hu

          /- However, Rτ is injective -/
          have hinj : Function.Injective (fun (x : Fin n →₀ ℕ) => (equivMapDomain τ x)) := by

            have τ_inj : Function.Injective τ.toFun := τ.injective
            have := Finsupp.mapDomain_injective (f:=τ) τ.injective (M:= ℕ)

            have final : mapDomain ⇑τ (M:= ℕ) = equivMapDomain τ := by funext x ; exact (Finsupp.equivMapDomain_eq_mapDomain τ x).symm
            rw[final] at this
            exact this

          /- This is a contradiction. -/
          absurd hinj.ne hh_contra images_eq
          simp

        /- By assumption v ∉ Supp (p) -/
        rw[this]
        exact h_contra

      /- This means that w is not in the support of the polynomial obtained by
      permuting the coefficients by the permutation τ. -/
      specialize hrename this

      /- But p is symmetric, thus w ∉ Supp (p). This is a contradiction. -/
      unfold IsSymmetric at hp_symm
      specialize hp_symm τ
      aesop




/- The kth homogeneous component of polynomial p that is multilinear, symmetric
and with bit value coefficients, is exactly equal to kth elementary symmetric polynomial. -/
theorem MvPolynomial.mlnSymm.khomogeneous_component_is_esymmk
    {n : ℕ}
    {k : Fin (n + 1)}
    {p : MvPolynomial (Fin n) ℝ}
    (hp : p ∈ symm_mln_vector_space n)
    (h_ne_ze : homogeneousComponent k p ≠ 0)
    : homogeneousComponent k (∑ x ∈ p.support, monomial x 1) = esymm (Fin n) ℝ k := by

  /-Rewrite goal as single sum over monomials. -/
  have : (homogeneousComponent ↑k) (∑ x ∈ p.support, (MvPolynomial.monomial x) 1) =
   ∑ d ∈ {m ∈ p.support | m.degree = k.val}, (monomial d) (1 : ℝ)  := by simp [map_sum,homogeneousComponent_apply, support_monomial,
    Finset.sum_filter, coeff_monomial]
  rw[this]
  simp_rw[degree_eq_sum]

  /- Fix goal. -/
  have this (x : Fin n →₀ ℕ) :
    ∑ i ∈ x.support, x i = ∑ i, x i := Finsupp.sum_fintype x (fun _ a => a) (fun _ => rfl)
  simp only [← this]
  clear this

  have hp := hp
  obtain ⟨hp_symm, hp_mln⟩ := hp

  /- Every exponent vector (bit vector) in p has hamming weight equal to
  the cardinality of its support. -/
  have hcard : ∀ m ∈ p.support,
      (∑ i ∈ m.support, m i) = m.support.card := by
      intro m hm
      rw [Finset.card_eq_sum_ones m.support]
      apply Finset.sum_congr
      rfl
      apply hbit hp_mln
      exact hm


  /- We now prove the claim by showing there is bijection between the monomials in
  their respective monomial expansion. -/
  unfold esymm
  refine Finset.sum_bij ?_ ?_ ?_ ?_ ?_

  /- Take the bijection map to be the map that maps the support of input polynomial
  directly to support of esymmm. -/
  · exact fun a _ => a.support

  /- Our choice of function is Well-defined -/
  · intro β hβ
    grind

  /- We now show it is indeed a bijection.  -/

  -- Injectivity
  · intro α hα β hβ heq
    grind [hbit]


  -- Surjectivity
  · intro β hβ
    simp only [mem_filter, MvPolynomial.mem_support_iff, ne_eq, exists_prop]

    -- Let's prove that the exponent vector that puts 1 for every i ∈ b works
    refine ⟨Finsupp.indicator β (fun i _ => 1), ?_, ?_⟩
    · apply And.intro

      -- Prove that the coefficent of our choice in p is non-zero
      · simpa [indicator_eq_sum_single β fun x ↦ 1] using
          (MvPolynomial.mlnSymm.powersetCard_mem_supp hp h_ne_ze β hβ)

      -- Prove that indeed the total degree of the monomial given by choice vector is equal to k
      · simp
        rw [indicator_eq_sum_single β fun x ↦ 1,
        show (∑ x ∈ β, single x 1).support =  β by
          ext α;
          rw [support_sum_eq_biUnion β ?_];
          grind; simp]
        grind

    -- Prove that the support of our chosen vector equals b
    · aesop

  -- Equality of summands
  · simp
    intro α h1 h2
    simp_all only [MvPolynomial.mem_support_iff, ne_eq, Finsupp.mem_support_iff, not_false_eq_true]

    -- Rewrite rhs into a conditional product that sets each factor to either 1 or k depending on wether k ∈ a.support, for k =0,1,2…, n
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
        have hbit : ∀ m ∈ p.support, ∀ i ∈ m.support, m i = 1 := fun x hx => hbit hp_mln hx
        simp_all only [symm_mln_vector_space, Submodule.mem_mk, AddSubmonoid.mem_mk,
          AddSubsemigroup.mem_mk, mem_ofPred_eq, map_sum, mem_support_iff, ne_eq, not_false_eq_true,
          Finsupp.mem_support_iff, one_ne_zero, pow_one]


    rw[←this]
    rw[MvPolynomial.prod_X_pow]
    aesop


/-




      ---

      /- Assume the indicator vector of s is not in support of p. -/
      by_contra h_contra
      set  v := ∑ x ∈ s, single x 1


      /- Since Since s is a subset of {0,…, n} and is of size n, and since v is a sum
      of finitely supported functions with a one at the indices in s, Deg(v) = k. -/
      have hv_deg : v.degree = k := by
        unfold v
        have s_card := (Finset.mem_powersetCard.mp hs).right
        rw [map_sum Finsupp.degree (fun x ↦ single x 1) s]
        aesop

      /- No element in Support of p has degree equal to degree of v -/
      have h_ne_mem :  ∀ d : Fin n →₀ ℕ, d ∈ p.support → d.degree ≠ v.degree := by
        by_contra
        push_neg at this
        obtain ⟨d, hd⟩ := this

        -- v has only ones
        have : ∀ i ∈ v.support, v i = 1 := by
          intro i hi;
          unfold v at hi; unfold v;
          rw [← indicator_eq_sum_single s fun x ↦ 1]
          aesop
          grind

        -- Since they have equal degree, there exists some permutation that permutes d into v.
        have h : ∃ τ, equivMapDomain τ d = v := (eq_deg_iff_perm_inv d v (hbit d hd.left) (this)).mp hd.right
        obtain ⟨τ, hτ⟩ := h

        have := ha τ

        have names  : ∀ τ : Perm (Fin n), d ∈ (homogeneousComponent k p).support ↔ equivMapDomain τ d ∈ (homogeneousComponent k p).support := by sorry
        have names  : ∀ τ : Perm (Fin n), d ∈ (homogeneousComponent k p).support → equivMapDomain τ d ∈ (homogeneousComponent k p).support := by sorry


        have names  : ∀ σ : Perm (Fin n), equivMapDomain σ d ∈ p.support := by sorry

        specialize names τ
        rw[hτ] at names

        absurd h_contra names



        -- h_contra : p.coeff v = 0

      /- By assumption, w ∈ Supp (p) and  has degree k-/
      have w_supp_s : w ∈ p.support := by sorry
      have w_deg_eq : w.degree = k := by sorry

      /- Thus, deg(v) ≠ k, a contradiction -/
      specialize h_ne_mem w w_supp_s
      rw[w_deg_eq] at h_ne_mem

      absurd h_ne_mem.symm hv_deg; simp




      -- have ∑ x ∈ s, single x 1 ∈ p.support

-/
