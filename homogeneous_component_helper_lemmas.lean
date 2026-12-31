import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finsupp.Basic
import Mathlib.Data.Finsupp.Defs
import Mathlib.Data.Finsupp.Indicator
import Mathlib.Data.Real.Basic

import Mathlib.Logic.Equiv.Fintype

import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs

import MyProject.symm_mln_submodule_defs

/-
Description: This file [finish]
-/

open Equiv Equiv.Perm Finsupp Fintype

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
lemma Finsupp.eq_deg_iff_perm_inv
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


/- Fact: All exponent vectors of a multlinear are binary bit vectors -/
@[simp]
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

@[simp]
lemma homogeneousComponent.sum_singles
    (n : ℕ)
    (p : MvPolynomial (Fin n) ℝ)
    (k : Fin (n + 1)) :
    (homogeneousComponent k) (∑ x ∈ p.support, (MvPolynomial.monomial x) 1)
    =
    ∑ d ∈ (homogeneousComponent k p).support, (monomial d) (1 : ℝ)  := by
      rw [support_homogeneousComponent (↑k) p]
      simp [map_sum,homogeneousComponent_apply]
      simp [MvPolynomial.support_monomial, Finset.sum_filter, MvPolynomial.coeff_monomial]


/-  Every monomial in the kth homogeneous component of a symmetric multilinear polynomial has equal coefficients
has equal coefficients. -/
lemma MvPolynomial.mlnSymm.homogeneousComponent_eq_coeffs
    {n : ℕ}
    {k : Fin (n + 1)}
    {p : MvPolynomial (Fin n) ℝ}
    (hp : p ∈ symm_mln_vector_space n)
    :
    ∀ m ∈ (homogeneousComponent k p).support,
      ∀ n ∈ (homogeneousComponent k p).support,
        p.coeff m = p.coeff n := by

      obtain ⟨hp_symm, hp_mln⟩ := hp

      rw [support_homogeneousComponent]

      /- Fix any two exponent vectors, x and y,
      in the support of the the homogenius component k of polynomial p. -/
      suffices ∀ y ∈ p.support, ∀ x ∈ p.support, y.degree = x.degree → p.coeff y = p.coeff x from by grind
      /-
      (1) Every element the support of p has same degree than their coefficients are equal.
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


lemma MvPolynomial.mlnSymm.homogeneousComponent_eq_C_mul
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

  have hp := hp
  obtain ⟨hp_symm, hp_mln⟩ := hp

  /- Fix a monomial m in p. The sum of all the exponents in m equals the
  number of non-zero exponents of m (the cardinality of the support of m's exponent vector).
  -/
  have hcard : ∀ m ∈ p.support,
      (∑ i ∈ m.support, m i) = m.support.card :=
      fun m hm => by
      rw [Finset.card_eq_sum_ones m.support]
      exact Finset.sum_congr rfl (by apply hbit hp_mln hm)

  /- Choose an arbitrary coefficient in homogenuous component k of polynomial p. -/
  let c : ℝ := if h : (homogeneousComponent k p).support.Nonempty then p.coeff h.choose else 0

  /- Let's show every monomial in the kth homComp of p has the same coefficient c -/
  have hc : ∀ m ∈ (homogeneousComponent k p).support, p.coeff m = c := by
    intro m hm
    unfold c

    /- Let S denote the support of the kth homComp of polynomial p.
    We discuss the two cases depending on whether S is empty or not. -/
    split

    /- Assume S is not empty -/
    case isTrue hS_nempty =>
      apply MvPolynomial.mlnSymm.homogeneousComponent_eq_coeffs hp m hm hS_nempty.choose hS_nempty.choose_spec

    /- Assume S is empty; Since it is empty, the coefficients are all zero. -/
    case isFalse hS_empty => grind

  /- Finally, we show our choice of c works -/
  refine ⟨c, ?_⟩

  apply And.intro
  ·
    /- Let's show the expansions are equal -/
    rw[homogeneousComponent_apply]

    /- Subsitute in p.coeff d = c for every d. -/
    have : ∑ d ∈ p.support with Finsupp.degree d = ↑k, (monomial d) (p.coeff d) = ∑ d ∈ p.support with Finsupp.degree d = ↑k, (monomial d) c := by
      apply Finset.sum_congr rfl
      intro x hx
      congr
      apply hc x
      rw [support_homogeneousComponent (↑k) p]
      exact hx

    rw[this]

    /-Rewrite goal as single sum over monomials. -/
    rw [show ∑ d ∈ p.support with Finsupp.degree d = ↑k, (MvPolynomial.monomial d) c = c • ∑ d ∈ p.support with Finsupp.degree d = ↑k, (MvPolynomial.monomial d) (1 : ℝ) by simp only [Finset.smul_sum, MvPolynomial.smul_monomial, smul_eq_mul, mul_one]]
    rw[homogeneousComponent.sum_singles, support_homogeneousComponent (↑k) p]

  ·
    /- Let's show the coeffient c is zero whenever the kth homComp has zero support -/
    intro h_eq_ze
    aesop


/-a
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
              1. Since |w| = |u| = k, there is τ ∈ Sₙ, Rτ (w) = u
              2. By (0) and (1), w ∉ Supp (p ∘ τ)
              3. Since P is symmetric, and using (2), w ∉ Supp (p)
              4. By (0) and (3), this is absurd
      -/

      /- Since the kth homogeneous component of p is not zero, there is some
      non-zero coefficient in p with degree equal to k. Call such an element v.-/
      rw [ne_zero_iff] at h_ne_ze
      obtain ⟨w, h⟩ :=  h_ne_ze
      set  v := ∑ x ∈ s, single x 1

      /- Unfold facts about w -/
      have w_supp_hc : w ∈ (homogeneousComponent k p).support := by grind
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

  /- Every exponent vector (bit vector) in p has hamming weight equal to
  the cardinality of its support. -/
lemma symm_mln_submodule.homogeneousComponent.mln_n_card
  {n : ℕ}
  {p : MvPolynomial (Fin n) ℝ}
  (hmln : p ∈ restrictDegree (Fin n) ℝ 1)
  : ∀ m ∈ p.support,  (∑ i ∈ m.support, m i) = m.support.card := by

      intro m hm
      rw [Finset.card_eq_sum_ones m.support]
      apply Finset.sum_congr
      rfl
      apply hbit hmln
      exact hm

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
  rw[homogeneousComponent.sum_singles, support_homogeneousComponent (↑k) p]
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
      (∑ i ∈ m.support, m i) = m.support.card := symm_mln_submodule.homogeneousComponent.mln_n_card hp_mln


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
        aesop


    rw[←this]
    rw[MvPolynomial.prod_X_pow]
    aesop

@[aesop safe apply]
lemma symm_mln_submodule.mln_deg_leq_n
  {n : ℕ}
  {p : MvPolynomial (Fin n) ℝ}
  (hmln : p ∈ restrictDegree (Fin n) ℝ 1)
  : ∀ m ∈ p.support, m.degree ≤  n := by
        intro m hm

        have : m.degree = m.support.card := by
          have := hbit hmln hm
          have hcardy : (∑ i ∈ m.support, m i) = m.support.card := by
              rw [Finset.card_eq_sum_ones m.support]
              apply Finset.sum_congr
              grind
              exact this
          aesop

        rw[this]
        apply card_finset_fin_le

/- If a polynomial is multilinear, then it's total degree is no more than then the
number of variables. -/
@[aesop safe apply]
lemma symm_mln_submodule.max_degree_leq_n
  {n : ℕ}
  {p : MvPolynomial (Fin n) ℝ}
  (hmln : p ∈ restrictDegree (Fin n) ℝ 1)
  : p.totalDegree ≤ n := by
  have : ∀ m ∈ p.support, m.degree ≤  n := symm_mln_submodule.mln_deg_leq_n hmln
  aesop
  unfold totalDegree
  simp_all only [not_false_eq_true, Finset.sup_le_iff, MvPolynomial.mem_support_iff, ne_eq]
  intro x hx
  push_neg at hx
  apply this x hx

@[simp, aesop safe apply]
/- The kth homogeneous component of polynomial p is zero for any k greater than the degree of p. -/
lemma symm_mln_submodule.homogeneousComponent.eq_zero_ge_deg_p
  {n : ℕ}
  {p : MvPolynomial (Fin n) ℝ}
  (hmln : p ∈ restrictDegree (Fin n) ℝ 1)
  : ∀ k ∈ Finset.range (n + 1), k ∉ (Finset.range (p.totalDegree + 1)) → (homogeneousComponent k) p = 0 := by
    /- Assume k ∈ {0,1, …, n}, but k ∉ {0,1 …, deg (p)}-/
    intro k mem_n ne_mem_pdeg

    /- The kth homeneous component of polynomial p is the zero polynomial.
    whenever for any k > deg (p).
    -/
    apply homogeneousComponent_eq_zero

    /- By assumption k > deg (p). -/
    rw [Finset.mem_range] at ne_mem_pdeg
    push_neg at ne_mem_pdeg
    exact add_one_le_iff.mp ne_mem_pdeg


/- Any multilinear polynomial with n variables can be expanded as a sum of n
distinct homogeneous components. -/
@[aesop safe apply]
lemma symm_mln_submodule.homogeneousComponent.mln_n_components
  {n : ℕ}
  {p : MvPolynomial (Fin n) ℝ}
  (hmln : p ∈ restrictDegree (Fin n) ℝ 1)
  : p = ∑ k : Fin (n + 1), homogeneousComponent k p  := by

    /- The left hand side, p, can be expanded as a sum over Deg (p) + 1 distinct homComps. -/
    conv => lhs; rw[← sum_homogeneousComponent p]

    /- The lhs sum can be extended to a sum over 0 < i < n. This is exactly
    equal to the right hand side. This completes the proof.  -/
    rw[Finset.sum_subset (fun x hx => by aesop; grw [hx]; apply symm_mln_submodule.max_degree_leq_n hmln) (symm_mln_submodule.homogeneousComponent.eq_zero_ge_deg_p hmln)]
    rw [sum_range fun i ↦ (homogeneousComponent i) p]
