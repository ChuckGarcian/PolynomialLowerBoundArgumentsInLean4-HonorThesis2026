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

open Equiv Equiv.Perm

open Finsupp Fintype


open Nat hiding log
open Finset Metric Real WithLp
open Set Finset
open MvPolynomial BigOperators Finset Fintype Polynomial
open Equiv (Perm)
open scoped Pointwise
open scoped Classical


noncomputable section

variable (n : ℕ)

open MvPolynomial

theorem split_by_totalDegree
    (n d : ℕ)
    (p : MvPolynomial (Fin n) ℝ)
    (hd : p.totalDegree = d) :
    p =
      (∑ m ∈ p.support with ∑ i ∈ m.support, m i < d,
        monomial m (p.coeff m)) +
      (∑ m ∈ p.support with ∑ i ∈ m.support, m i = d,
        monomial m (p.coeff m)) := by
  sorry

theorem split_by_d
    (n d : ℕ)
    (p : MvPolynomial (Fin n) ℝ)
    :
    p =
      (∑ m ∈ p.support with m.sum (fun _ e => e) < d,
        monomial m (p.coeff m)) +
      (∑ m ∈ p.support with m.sum (fun _ e => e) ≥ d,
        monomial m (p.coeff m)) := by
  sorry


-- def esymm_in_esymm_mln_vpsace {n : ℕ} (k : ℕ) : symm_mln_vector_space n := ⟨MvPolynomial.esymm (Fin n) ℝ k, by unfold symm_mln_vector_space n; sorry⟩

-- A proof of this is also given by [Gopalan, section 2.2, proposition 2.12, page 34](https://sites.cc.gatech.edu/people/home/parik/RESEARCH/thesis.pdf).

-- lemma mlSym_sum_expansion {n : ℕ}
--   (p : MvPolynomial (Fin n) ℝ)
--   (hmem : p ∈ symm_mln_vector_space (n := n)) :
--   ∃ a : Fin (p.totalDegree + 1) → ℝ,
--     p = ∑ k ∈ (Finset.univ : Finset (Fin (p.totalDegree + 1))),
--       MvPolynomial.C (a k) * MvPolynomial.esymm (Fin n) ℝ k := by

variable (p : MvPolynomial ℕ ℝ)
variable (f : ℕ →₀ ℕ)

#check p.support          -- Finset (ℕ →₀ ℕ)
#check p.coeff            -- (ℕ →₀ ℕ) → ℝ
#check p.coeff f          -- ℝ
#check p.coeff 0          -- ℝ

#check MvPolynomial.exists_coeff_ne_zero
#check monomial


#check MvPolynomial.ext
#check congrArg
#check MvPolynomial.le_totalDegree
#check lt_of_lt_of_eq
#check le_of_eq_of_le
#check Finset.sum_bij

local notation "count " x => Finsupp.degree x

example
  (x y : Fin)
  :
  p.coeff x = p.coeff y ↔ x.degree = y.degree := by sorry

-- Every exponent is one or zero
@[simp]
lemma hbit
    {n : ℕ}
    (p : MvPolynomial (Fin n) ℝ)
    (hpdeg : p ∈ restrictDegree (Fin n) ℝ 1) :
    ∀ m ∈ p.support, ∀ i ∈ m.support, m i = 1 := by
      intro m hm
      intro i hi
      rw [mem_restrictDegree (Fin n) p 1] at hpdeg
      specialize hpdeg m hm i
      grind

/- Fix a monomial m in p. The sum of all the exponents in m equals the
number of non-zero exponents of m (the cardinality of the support of m's exponent vector).
-/
@[simp]
lemma hcard
    {n : ℕ}
    (p : MvPolynomial (Fin n) ℝ)
    (hbit : ∀ m ∈ p.support, ∀ i ∈ m.support, m i = 1) :
    ∀ m ∈ p.support,
      (∑ i ∈ m.support, m i) = m.support.card := by
      intro m hm
      rw [Finset.card_eq_sum_ones m.support]
      apply Finset.sum_congr
      rfl
      apply hbit
      exact hm

#check Equiv.extendSubtype_mem
#check Equiv.extendSubtype_not_mem
#check Finsupp.equivMapDomain_apply
#check Finsupp.mem_support_iff

#check Equiv.extendSubtype.congr_simp


example
  (β : Type*)
  (b : β)
  (τ : Perm β)
  :
  ∃ a : β, τ a = b := by exact ⟨τ.symm b, τ.apply_symm_apply b⟩

@[simp]
lemma hperms27h1
    {n : ℕ}
    (p : MvPolynomial (Fin n) ℝ)
    (x : Fin n →₀ ℕ)
    (y : Fin n →₀ ℕ)
    (hx : x ∈ p.support)
    (hy : y ∈ p.support)
    (hpsym : p.IsSymmetric)
    (hpdeg : p ∈ restrictDegree (Fin n) ℝ 1)
    :
    x.degree = y.degree ↔
      ∃ τ : Perm (Fin n), Finsupp.equivMapDomain τ x =  y := by

    /- Let's first prove some helper facts that will be usefull for grind. -/
      -- Every exponent is one or zero
      have hbit : ∀ m ∈ p.support, ∀ i ∈ m.support, m i = 1 := by
          intro m hm
          intro i hi
          rw [mem_restrictDegree (Fin n) p 1] at hpdeg
          specialize hpdeg m hm i
          grind

      /- Fix a monomial m in p. The sum of all the exponents in m equals the
      number of non-zero exponents of m (the cardinality of the support of m's exponent vector).
      -/
      have hcardeq : ∀ m ∈ p.support,
          (∑ i ∈ m.support, m i) = m.support.card := by
          intro m hm
          rw [Finset.card_eq_sum_ones m.support]
          apply Finset.sum_congr
          rfl
          apply hbit
          exact hm

      have hBitx := hbit x hx
      have hBity := hbit y hy

      have hcardx := hcardeq x hx
      have hcardy := hcardeq y hy

      /- Now let's prove the claim -/
      apply Iff.intro
      ·
        intro h

        /- Simplify assumption to fact about their cardinalities -/
        rw [degree_apply y] at h
        rw [degree_apply x] at h
        have hcard : (#x.support = #y.support) := by grind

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


lemma hqcoeffs_all_eq
    {n : ℕ}
    (p : MvPolynomial (Fin n) ℝ)
    (hpsym : p.IsSymmetric)
    (hpdeg : p ∈ restrictDegree (Fin n) ℝ 1)
    :
      ∀ m ∈ {s ∈ p.support | s.degree = d+1},
        ∀ n ∈ {s ∈ p.support | s.degree = d+1},
          p.coeff m = p.coeff n := by
          suffices ∀ y ∈ p.support, ∀ x ∈ p.support, y.degree = x.degree → p.coeff y = p.coeff x from by grind

          intro y hy x hx heq
          have h := (hperms27h1 p y x hy hx hpsym hpdeg).mp heq
          obtain ⟨τ, hτ⟩ := h

          have : Finsupp.equivMapDomain τ y = x → p.coeff y = p.coeff x := by

            intro a
            /- Fact about Coeffcients under map -/
            have := (MvPolynomial.coeff_rename_mapDomain
                    (f:=τ)
                    (hf := τ.injective)
                    p
                    )

            unfold IsSymmetric at hpsym

            -- Using the fact that p is symmetric, we can simplify
            specialize hpsym τ
            specialize this y

            -- Coefficients under a map
            rw[hpsym] at this
            rw [← equivMapDomain_eq_mapDomain τ y] at this
            rw[← this]
            rw[a]

          exact this hτ



example
    (n d : ℕ)
    (inductive_assumption : ∀ (P : MvPolynomial (Fin n) ℝ),
      P.IsSymmetric →
        P ∈ restrictDegree (Fin n) ℝ 1 →
          P.totalDegree = d →
            ∃ (a : ℕ → ℝ),
              P = ∑ k ∈ Finset.range (d + 1),
                MvPolynomial.C (a k) * esymm (Fin n) ℝ k)
    (p : MvPolynomial (Fin n) ℝ)
    (hpsym : p.IsSymmetric)
    (hpdeg : p ∈ restrictDegree (Fin n) ℝ 1)
    (hpdegleqze : p.totalDegree = d + 1) :
    ∃ (a : ℕ → ℝ),
      p = ∑ k ∈ Finset.range (d + 1 + 1),
        MvPolynomial.C (a k) * esymm (Fin n) ℝ k := by

    /- Assume the claim is true up to k. Let's prove that it is also true for k + 1. -/

    /- Let the base case be that the polynomial p has total degree 0.
    We must show that p = a₀e₀ for some constant a₀, where e₀ is the 0th
    elementary symmetric polynomial in n variables, given by e₀ = 1. -/

    have hp_split := split_by_totalDegree n (d + 1) p hpdegleqze

    /- Let r(x) be the monomials of p with degree less than d + 1 and let q(x) be the monomials with degree exactly equal to d + 1 -/
    set r := ∑ m ∈ p.support with ∑ i ∈ m.support, m i < d + 1, (MvPolynomial.monomial m) (p.coeff m)

    set q := ∑ m ∈ p.support with ∑ i ∈ m.support, m i = d + 1, (MvPolynomial.monomial m) (p.coeff m)
    -- {m ∈ p.support | m.degree = d}
    let := ((List.range (d+2)).map (fun i =>  {m ∈ p.support | m.degree = i})).toFinset


    -- let := ((List.range (n + 1)).map (fun i =>  Type_ p i))




    /- Let's prove p (x) = a₀ e₀ = a₀. -/
    have hrsymm : IsSymmetric r := by sorry
    have hrmln : r ∈ restrictDegree (Fin n) ℝ 1 := by sorry
    have hrtotdegd : r.totalDegree = d := by sorry

    /- By the induction assumption, there are a's such that r(x) can be expanded
    as a linear combination of elementary symmetric polynomials. -/
    specialize inductive_assumption r hrsymm hrmln hrtotdegd
    obtain ⟨r_coeffs, r_esymm_expansion⟩ := inductive_assumption

      -- Every exponent is one or zero


    have hbit : ∀ m ∈ p.support, ∀ i ∈ m.support, m i = 1 := by sorry
    /- Fix a monomial m in p. The sum of all the exponents in m equals the
    number of non-zero exponents of m (the cardinality of the support of m's exponent vector).
    -/
    have hcard : ∀ m ∈ p.support,
        (∑ i ∈ m.support, m i) = m.support.card := by
        intro m hm
        rw [Finset.card_eq_sum_ones m.support]
        apply Finset.sum_congr
        rfl
        apply hbit
        exact hm

      -- ∀ e : Perm σ, rename e φ = φ
    -- have hperms : ∀ x y, x ∈ p.support ∧ y ∈ p.support → (p.coeff x = p.coeff y ↔ #x.support = #y.support) := by sorry

    /- have hperms27h1 :
        ∀ x ∈ p.support, ∀ y ∈ p.support,
          #x.support = #y.support ↔
          ∃ τ : Perm (Fin n), x = Finsupp.equivMapDomain τ y := by sorry -/

    /- Let ψ ∈ symm_mln, then for any permutation, x and it's permutation in ψ have the same
    count iff they -/
    /-have hperms27h2 :
        ∀ x ∈ p.support, ∀ y ∈ p.support,
          ∃ τ : Perm (Fin n), x = Finsupp.equivMapDomain τ y →
          p.coeff x = (p.rename τ).coeff y := by

              intro τ x hx heq

              have : Finsupp.equivMapDomain τ x ∈ p.support := by sorry
              sorry-/
              -- congr






    -- have hperms27h3 :
        -- ∀ x ∈ p.support, ∀ y ∈ p.support,
    --       p.coeff x = p.coeff (y)
    --             ↔
    --       #x.support = #(Finsupp.equivMapDomain τ x).support := by sorry

-- #check equivOfCardEq
    -- ∀ x y, x ∈ p.support ∧ y ∈ p.support → (p.coeff x = p.coeff y ↔ #x.support = #y.support) := by sorry
    -- have hperms' : ∀ x y, x ∈ p.support ∧ y ∈ p.support → (p.coeff x = p.coeff y ↔ ∃ τ : Perm (Fin n),  (Finsupp.equivMapDomain τ x).support = (y.support)) := by sorry
    -- have hperms'' : ∀ x y, x ∈ p.support ∧ y ∈ p.support → (p.coeff x = p.coeff y ↔ ∃ τ : Perm (Fin n),  (count (Finsupp.equivMapDomain τ x)) = (count y)):= by sorry

        -- intro x y ⟨hx, hy⟩
        -- rw [degree_apply y]
        -- rw [degree_apply x]

        -- apply Iff.intro
        -- case mp =>
        --   intro h
        --   sorry
        -- case mpr =>
        --   intro h


    /- Let S be the set of monomials with total degree equal to d + 1;
    that is, S contains all the monomials of q. -/
    -- let S_qmon := p.support.filter (fun n => (∑ i ∈ n.support, n i) = d + 1)
    -- let S_qmon := {m ∈ p.support | m.degree = d + 1}

    -- Can this be made an iff? I don't think so, not with the current statement assumptions-- two coefficients can be the same but have different exponent vectors.

    have hppp :
    ∀ x ∈ p.support, ∀ y ∈ p.support,
      (count x) = (count y) → p.coeff x = p.coeff y:= by
      intro x hx y hy
      rw [degree_apply y]
      rw [degree_apply x]
      have honex := hbit x hx
      have honey := hbit y hy

      intro h

      specialize hperms27h1 x hx y hy

      have hcard : (#x.support = #y.support) := by grind
      replace hperms := hperms27h1.mp hcard

      have := hperms27h2 x hx y hy

      have := hperms.choose




      -- grind

        -- obtain ⟨w, h⟩ := hperms

        -- simp_rw [degree_apply y] at h
        -- simp_rw [degree_apply (equivMapDomain _ _)] at h

        -- have hxpinp : equivMapDomain w x ∈ p.support := by sorry

        -- have honepx := hbit (equivMapDomain w x) hxpinp
        -- have hcardpx := hcard (equivMapDomain w x) hxpinp

        -- have hcardy := hcard y hy
        -- have hcard : (#(equivMapDomain w x).support = #y.support) := by grind

        -- have cardeq : #(equivMapDomain w x).support = #x.support := by sorry
        -- grind


        -- have : w.trans w.symm = 1 := by exact (Equiv.trans_cancel_left w (Equiv.symm w) 1).mpr rfl
        -- have : (equivMapDomain (w.trans w.symm) x) = (equivMapDomain 1 x) := by grind

        -- rw[← h]

        -- apply symm


        -- refine Finset.sum_equiv ?_ (fun i ↦ ?_) ?_


        -- have hcardx := hcard x hx
        -- have hcardy := hcard y hy

        -- have hcard : (#x.support = #y.support) := by grind


        -- simp at h





        -- sorry
      -- case mpr =>
        -- intro h
        -- specialize hperms x y ⟨hx, hy⟩
        -- apply hperms.mpr
        -- grind

/-
        have hcardx := hcard x hx
        have hcardy := hcard y hy
        have hcard : (#x.support = #y.support) := by grind


        let rh : Perm (Fin n) :=   Equiv.extendSubtype ((Finset.equivOfCardEq hcard))
        refine ⟨rh, ?_⟩

        congr
        have hperminp : (equivMapDomain rh x) ∈ p.support := by sorry
        have honeperm := hbit (equivMapDomain rh x) hperminp
        have : (equivMapDomain rh x).support = y.support := by sorry
        grind

-/





    /- Observe that all coefficients in q are equal to each other. -/
    -- have : p.coeff m = p.coeff n ↔ m.degree = n.degree:= by sorry
    have hqcoeffs_all_eq :
      ∀ m ∈ {s ∈ p.support | s.degree = d+1},
        ∀ n ∈ {s ∈ p.support | s.degree = d+1},
          p.coeff m = p.coeff n := by grind

          /-simp_all only [MvPolynomial.mem_support_iff,
            AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_sum, Finsupp.coe_add, coe_finsetSum,
            Pi.add_apply, Finset.sum_apply, MvPolynomial.coeff_C_mul, ne_eq,
            Finsupp.mem_support_iff, not_false_eq_true, and_imp, mem_filter,
            Nat.add_left_cancel_iff, implies_true] -/

    /- S.Nonempty is defined as the proposition: ∃ x : α, x ∈ S -/
    -- let c' : ℝ := if h : (∃ x, x ∈ S) then p.coeff h.choose else 0

    /- Choose an arbitrary coefficient in q. -/
    let c : ℝ := if h : {m ∈ p.support | m.degree = d + 1}.Nonempty then p.coeff h.choose else 0

    /- Let's show every monomial in q has the same coefficient c -/
    have hc : ∀ m ∈ {m ∈ p.support | m.degree = d + 1}, p.coeff m = c := by
      intro m hm
      unfold c

      /- We discuss the two cases depending on whether S is empty or not -/
      split

      /- Assume S is not empty -/
      case isTrue hS_nempty =>
        apply hqcoeffs_all_eq m hm hS_nempty.choose hS_nempty.choose_spec

      /- Assume S is empty; this is a contradiction since p has degree d + 1 -/
      case isFalse hS_empty => grind

    /- Let f be the function that assigns x the image of r_coeffs on x, whenever
    x ≤ d, and otherwise assigns to x the value c. -/

    let f : ℕ → ℝ := Function.update r_coeffs (d + 1) c

    /- Write our chosen set of coefficients, f, into the goal -/
    refine ⟨f, ?_⟩

    /- HANDLE RIGHT HAND SIDE OF EQUALITY -/

    /- Split the goal sum into two summations: 1. a summation over monomials with degree less than d+1, 2. a single monomial with degree equal to d + 1.
    rw?? -/
    rw [Finset.sum_range_succ]

    -- /- Since f assigns values in the domain, x, that satisfy x≤ d, the image of r_coeffs on x, we can substitute that in the goal. -/
    /- In each split summation, substitute in f according to how we defined it above. -/
    unfold f
    rw [show ∑ x ∈ Finset.range (d + 1), MvPolynomial.C (f x) * esymm (Fin n) ℝ x = ∑ x ∈ Finset.range (d + 1), MvPolynomial.C (r_coeffs x) * esymm (Fin n) ℝ x by sorry]
    rw [Function.update_self]

    /- HANDLE LEFT HAND SIDE OF EQUALITY -/

    /- By the induction assumption, the left-hand side r can be expanded as a sum over elementary symmetric polynomials -/
    rw [hp_split]
    rw [r_esymm_expansion]

    /- The left- and right-hand sides of the equality both contain exactly
    the induction assumption; cancel them. -/
    simp


    /- What remains is to show q = ceₐd -/
    rw [MvPolynomial.C_mul']
    unfold q
    -- have hpnpnempty : p.support.Nonempty:= by sorry
    -- obtain ⟨a, ha, haa⟩ := Finset.exists_mem_eq_sup p.support hpnpnempty fun x => x.sum fun _ e => e

    -- have : ∃ m ∈ p.support, (m.sum fun _ e => e) = p.totalDegree := by
    --   have h : p.totalDegree ≠ 0 → p ≠ 0 :=
    --     not_imp_not.mpr (by
    --       intro hp
    --       rw [hp, MvPolynomial.totalDegree_zero])

    --   have hsupp : p.support.Nonempty := Finsupp.support_nonempty_iff.mpr (by hint)
    --   obtain ⟨m, hm, hdeg⟩ := Finset.exists_mem_eq_sup p.support hsupp (fun s => s.sum fun _ e => e)
    --   exact ⟨m, hm, hdeg.symm⟩


    -- have := p.totalDegree



    have : ∑ m ∈ S_qmon, (MvPolynomial.monomial m) (p.coeff m) =
           (∑ m ∈ S_qmon, MvPolynomial.monomial m c) := by simp_all only [AddMonoidAlgebra.coeff_add,
             AddMonoidAlgebra.coeff_sum, Finsupp.coe_add, coe_finsetSum, Pi.add_apply,
             Finset.sum_apply, MvPolynomial.coeff_C_mul, mem_filter, MvPolynomial.mem_support_iff,
             ne_eq, Nat.add_left_cancel_iff, implies_true]

    rw [this]
    have cneqze : c ≠ 0 := by sorry

    have : ∑ m ∈ S_qmon, (MvPolynomial.monomial m) c = ∑ m ∈ S_qmon, MvPolynomial.C c * m.prod (fun i e => X i ^ e) := by sorry
    rw [this]
    simp

    /- Factor out c on the left-hand side -/
    rw [← Finset.mul_sum]
    rw [C_eq_smul_one]
    simp

    /- Convert smul into * -/
    simp only [Algebra.smul_def, MvPolynomial.algebraMap_eq]
    simp

#exit

example
    (n d : ℕ)
    (p : MvPolynomial (Fin n) ℝ)
    (hpsym : p.IsSymmetric)
    (hpdeg : p ∈ restrictDegree (Fin n) ℝ 1)
    (hptotaldeg : p.totalDegree = d + 1)
    (hpmondeg : ∀ m ∈ p.support,
      (∑ i ∈ m.support, m i) = d + 1) :
    ∑ m ∈ p.support, ∏ a, MvPolynomial.X a ^ m a =
      esymm (Fin n) ℝ (d + 1) := by

      unfold esymm
      have hmon_exp_only_ze_one : ∀ m ∈ p.support, ∀ i ∈ m.support, m i = 0 ∨ m i = 1 := by sorry


      /- Define a bijection between monomials in p and the monomials of esymm -/
      refine Finset.sum_bij (fun x _ => x.support) ?_ ?_ ?_ ?_

      /- Our chosen function is well-defined -/
      · sorry

      /- Injectivity -/

      ·
        /- By contradiction, assume a ≠ b. This means that there is some value k ∈ ℤ^+, 0 ≤ k ≤ n such that a (k) ≠ b (k) -/

        /- Assume a, b ∈ supp (p) such that Ia = Ib. This means that a(i) = b(i) if a(i) = 0 for i = 0, …, n -/
        intro a ha b hb haeqb

        /- By contradiction, assume a ≠ b. This means that there is some value k ∈ ℤ^+, 0 ≤ k ≤ n such that a (k) ≠ b (k) -/
        by_contra hneq
        obtain ⟨k, hk⟩ := Finsupp.ne_iff.mp hneq

        /- However, by assumption, a (i), b (i) ∈ {0,1} for i = 0,1…, n -/
        have hak : a k = 0 ∨ a k = 1 := by by_cases h : a k = 0 <;> first | apply Or.inl h | apply hmon_exp_only_ze_one a ha k (Finsupp.mem_support_iff.mpr h)
        have hbk : b k = 0 ∨ b k = 1 := by by_cases h : b k = 0 <;> first | apply Or.inl h | apply hmon_exp_only_ze_one b hb k (Finsupp.mem_support_iff.mpr h)

        /- Thus, if a (k) ≠ b (k), it must be that a(k) = 0 and b (k) = 1, or a(k) = 1 and b (k) = 0. -/
        have hcases : (a k = 0 ∧ b k = 1) ∨ (a k = 1 ∧ b k = 0) := by omega

        /- This contradicts the fact that Ib = Ia. -/
        have hs : k ∈ a.support ↔ k ∈ b.support := by rw [haeqb]
        simp only [Finsupp.mem_support_iff] at hs
        omega

      /- Surjectivity -/
      ·
          intro b hb

          /- Let b ∈ P_d(n) and define the indicator vector of b. -/
          let fn_b := fun i : Fin n => if i ∈ b then (1 : ℕ) else 0

          /- Assume otherwise. That is, assume there is a b ∈ P_d(n) with vec(b) ≠ s for any s ∈ supp(p). -/
          by_contra hneq
          push_neg at hneq

          /- Since p has positive total degree, there is an a ∈ supp(p). -/
          have hnonempty : p.support.Nonempty := by
            apply MvPolynomial.support_nonempty.mpr
            intro h
            rw [h] at hptotaldeg
            simp at hptotaldeg

          obtain ⟨a, ha⟩ := hnonempty

          /- Since p is multilinear, we have that for any a ∈ supp(p), a(i) ∈ {0,1}. -/
          have ha_binary : ∀ i, a i = 0 ∨ a i = 1 := by
            intro i
            by_cases h : a i = 0 <;> first | apply Or.inl h | apply hmon_exp_only_ze_one a ha i (Finsupp.mem_support_iff.mpr h)

          /- Moreover, since every monomial of p has total degree d+1, |a| = d+1. -/
          have ha_deg : (∑ i ∈ a.support, a i) = d + 1 := hpmondeg a ha

          have ha_card : a.support.card = d + 1 := by
            calc
              a.support.card = ∑ i ∈ a.support, (1 : ℕ) := by simp
              _ = ∑ i ∈ a.support, a i := by
                apply Finset.sum_congr rfl
                intro i hi
                have h := hmon_exp_only_ze_one a ha i hi
                have hn := Finsupp.mem_support_iff.mp hi
                omega
              _ = d + 1 := ha_deg

          /- Since b ∈ P_d(n), |b| = d+1. -/
          have hb_card : b.card = d + 1 := (Finset.mem_powersetCard.mp hb).2

          /- Since supp(p) ⊆ vec(P_d(n)), |b| = |a|. -/
          have hcard : b.card = a.support.card := by rw [ha_card, hb_card]

          /- Since |b| = |a|, by Lemma 1, there is τ ∈ Sₙ such that vec(b) = τ⁻¹a. -/
          have hperm : ∃ (τ : Equiv.Perm (Fin n)), ∀ i, fn_b i = a (τ.symm i) := by sorry

          obtain ⟨τ, hτ⟩ := hperm

          /- Since p is symmetric, for any τ ∈ Sₙ, p(x) = p(τ x). -/
          have hsym : MvPolynomial.rename τ p = p := hpsym τ

          /- By Lemma 2, permuting the variables is equivalent to permuting the exponents. -/
          have hmap : ∀ i, (Finsupp.mapDomain τ a) i = fn_b i := by
            intro i
            rw [Finsupp.mapDomain_equiv_apply, hτ]

          /- Thus, the permuted exponent vector has support b. -/
          have hsupp : (Finsupp.mapDomain τ a).support = b := by
            apply Finset.ext
            intro i
            rw [Finsupp.mem_support_iff, hmap]
            simp [fn_b]

          /- Since p is symmetric, the permuted exponent vector is in supp(p). -/
          have hmem : Finsupp.mapDomain τ a ∈ p.support := by
            rw [← hsym, MvPolynomial.support_rename_of_injective τ.injective]
            apply Finset.mem_image.mpr
            refine ⟨a, ha, rfl⟩

          /- This contradicts the assumption that there is no a ∈ supp(p) with vec(b) = a. -/
          apply hneq (Finsupp.mapDomain τ a) hmem
          first | apply hsupp | apply hsupp.symm
      · sorry

@[simp]
def Type_ {n : ℕ} (p : MvPolynomial (Fin n) ℝ) (d : ℕ) := {m ∈ p.support | m.degree = d}



lemma mlSym_sum_expansion (d : ℕ) :
    ∀ P : MvPolynomial (Fin n) ℝ, P.IsSymmetric →
      P ∈ MvPolynomial.restrictDegree (Fin n) ℝ 1 →
      P.totalDegree = d →
      ∃ a : ℕ → ℝ, P = ∑ k ∈ Finset.range (d + 1),
        MvPolynomial.C (a k) * MvPolynomial.esymm (Fin n) ℝ k := by

  induction d with
  | zero =>
    /- Let the base case be that totalDeg (p) = 0.
    We must show there is some constant a₀, so that p = a₀e₀, where e₀ is the 0th
    elementary symmetric polynomial in n variables, given by e₀ = 1. -/
    intro p hpsym hpdeg hpdegleqze
    rw [Nat.zero_add 1]
    rw [Finset.range_one]

    /- Take a₀ to be the sum of the coefficients of monomials whose total degree is
    0 (sum of the constants). -/
    let a : ℕ → ℝ := fun _ => ∑ m ∈ p.support with m.sum (fun _ e => e) = 0, p.coeff m
    refine ⟨a, ?_⟩

    /- Let's prove p (x) = a₀ e₀ = a₀. -/
    simp only [sum_singleton, esymm_zero, mul_one] -- Substitutes in the definition of the 0th elementary symmetric polynomial

    /- By contradiction, assume p is not the constant polynomial a₀. That is, assume p ≠ a₀. -/
    by_contra h
    push_neg at h

    /- Then their difference is not the zero polynomial: p - a₀ ≠ 0 -/
    rw [← sub_ne_zero] at h

    /- It suffices to show totalDeg(p)>0, since this contradicts the base case
    assumption totalDeg(p)=0. -/
    suffices p.totalDegree > 0 by omega

    /- Put ℓ (x) = p (x) - a₀ -/
    set ℓ := p - MvPolynomial.C (a 0)

    /- FACT 1: Let's show that ℓ (x) = p(x) - a₀ has total degree bigger than zero: deg (ℓ) > 0 -/
    have FACT1_hℓdeg_ge_ze : 0 < ℓ.totalDegree := by

      /- Since ℓ (x) = p(x) - a₀ ≠ 0, the support of ℓ (x) is not empty. There is at least
      one monomial in ℓ (x) with coefficient not equal to zero. Call it d. -/
      have ⟨d, hd⟩ := MvPolynomial.exists_coeff_ne_zero h

      /- Define the degree of a monomial m as the sum of the exponents on the
      variables appearing in m. -/
      let monomial_deg := fun (m : Fin n →₀ ℕ) => ∑ i ∈ m.support, m i

      /- Let's first show each monomial in ℓ (x) = p(x) - a₀ has positive degree. -/
      have hpos_deg_mon : ∀ m ∈ ℓ.support, monomial_deg m > 0 := by

        /- Fix an arbitrary monomial m in the support of ℓ (x). -/
        intro m hm
        unfold monomial_deg

        /- m is in the support of ℓ (x). -/
        have h1 : m ∈ (p - MvPolynomial.C (σ := Fin n) (a 0)).support := hm

        /- Since a₀ is the sum of all degree-zero monomials of p(x),
        the support of ℓ (x) = p(x) - a₀ contains only positive-degree monomials. -/
        have h2 : 0 ∉ (p - MvPolynomial.C (a 0)).support := by simp [a, Finsupp.sum, ← Finsupp.degree_apply, Finsupp.degree_eq_zero_iff, Finset.sum_filter] <;> grind

        /- Therefore, since m is in the support of ℓ (x) [h1], m is a monomial
        with only positive exponents [h2]. -/
        have h3 : m ≠ 0 := by
          intro hmzero
          rw [hmzero] at h1
          apply h2
          apply h1

        /- Putting this together, since m contains no entries that are zero,
        the sum of the exponents must be positive, and therefore
        the total degree of m is positive. -/
        apply Finset.sum_pos
        intro i hi
        rw [← zero_lt_iff] at h3
        rw [Finsupp.mem_support_iff] at hi
        rw [Nat.ne_zero_iff_zero_lt] at hi
        exact hi
        rw [← Finsupp.support_nonempty_iff] at h3
        exact h3

      /- Let's now prove FACT1 with transitivity. -/

      calc
        /- The monomial d has total degree bigger than zero since ℓ (x) contains only
        monomials with positive total degree. -/
        0 < monomial_deg d := hpos_deg_mon d (MvPolynomial.mem_support_iff.mpr hd)

        /- Moreover, the total degree of ℓ(x) is the maximum of the degrees of its monomials.  -/
        monomial_deg d ≤ ℓ.totalDegree := MvPolynomial.le_totalDegree (MvPolynomial.mem_support_iff.mpr hd)

    /- Therefore, the total degree of d ∈ support (p - a₀) is bigger than zero. -/
    /- The polynomial ℓ (x) = p (x) - a₀ has total degree at least the total degree of d -/
    /- So we have 0 < Deg d ≤ deg p - c₀ -/

    /- FACT 2: Now let's show that the degree of p is at least the degree of ℓ: deg (ℓ) ≤ deg (p) -/
    have FACT2_hℓdeg_le_pdeg : ℓ.totalDegree ≤ p.totalDegree := by

      /- Substitute in the definition of ℓ (x) -/
      unfold ℓ

      rw [sub_eq_add_neg p (MvPolynomial.C (a 0)), ← map_neg] -- Push the negative into the constant polynomial

      /- Observe that deg (ℓ) = deg(p - a₀) = max (deg p, deg a₀) = max (p, 0) ≤ deg (p) -/
      calc
        (p + MvPolynomial.C (-a 0)).totalDegree ≤ max p.totalDegree (MvPolynomial.C (σ := Fin n) (-a 0)).totalDegree := totalDegree_add p (MvPolynomial.C (σ := Fin n) (-a 0))
        _ = p.totalDegree := by simp only [totalDegree_C, _root_.zero_le, sup_of_le_left]


    /- Thus, 0 < deg (p), a contradiction. This completes the base case. -/
    exact Nat.lt_of_lt_of_le FACT1_hℓdeg_ge_ze FACT2_hℓdeg_le_pdeg


  /- Assume the claim is true up to k. Let's prove that it is also true for k + 1. -/
  | succ d inductive_assumption =>

    /- Let the base case be that the polynomial p has total degree 0.
    We must show that p = a₀e₀ for some constant a₀, where e₀ is the 0th
    elementary symmetric polynomial in n variables, given by e₀ = 1. -/
    intro p hpsym hpdeg hpdegleqze


    have hp_split := split_by_totalDegree n (d + 1) p hpdegleqze

    /- Let r(x) be the monomials of p with degree less than d + 1 and let q(x) be the monomials with degree exactly equal to d + 1 -/
    set r := ∑ m ∈ p.support with ∑ i ∈ m.support, m i < d + 1, (MvPolynomial.monomial m) (p.coeff m)

    set q := ∑ m ∈ p.support with ∑ i ∈ m.support, m i = d + 1, (MvPolynomial.monomial m) (p.coeff m)
    -- {m ∈ p.support | m.degree = d}
    let := ((List.range (d+2)).map (fun i =>  {m ∈ p.support | m.degree = i})).toFinset


    -- let := ((List.range (n + 1)).map (fun i =>  Type_ p i))




    /- Let's prove p (x) = a₀ e₀ = a₀. -/
    have hrsymm : IsSymmetric r := by sorry
    have hrmln : r ∈ restrictDegree (Fin n) ℝ 1 := by sorry
    have hrtotdegd : r.totalDegree = d := by sorry

    /- By the induction assumption, there are a's such that r(x) can be expanded
    as a linear combination of elementary symmetric polynomials. -/
    specialize inductive_assumption r hrsymm hrmln hrtotdegd
    obtain ⟨r_coeffs, r_esymm_expansion⟩ := inductive_assumption

    /- Let S be the set of monomials with total degree equal to d + 1;
    that is, S contains all the monomials of q. -/
    let S_qmon := p.support.filter (fun n => (∑ i ∈ n.support, n i) = d + 1)
    -- let S_qmon := Type_ p (d + 1)
    have hppp : ∀ x y, p.coeff x = p.coeff y ↔ (count x) = (count y) := by
      intro x y
      sorry



    /- Observe that all coefficients in q are equal to each other. -/
    -- have : p.coeff m = p.coeff n ↔ m.degree = n.degree:= by sorry
    have hqcoeffs_all_eq :
      ∀ m ∈ {s ∈ p.support | s.degree = d+1},
        ∀ n ∈ {s ∈ p.support | s.degree = d+1},
          p.coeff m = p.coeff n := by

      sorry

    /- S.Nonempty is defined as the proposition: ∃ x : α, x ∈ S -/
    -- let c' : ℝ := if h : (∃ x, x ∈ S) then p.coeff h.choose else 0

    /- Choose an arbitrary coefficient in q. -/
    let c : ℝ := if h : S_qmon.Nonempty then p.coeff h.choose else 0

    /- Let's show every monomial in q has the same coefficient c -/
    have hc : ∀ m ∈ S_qmon, p.coeff m = c := by
      intro m hm
      unfold c

      /- We discuss the two cases depending on whether S is empty or not -/
      split

      /- Assume S is not empty -/
      case isTrue hS_nempty =>
        apply hqcoeffs_all_eq m hm hS_nempty.choose hS_nempty.choose_spec

      /- Assume S is empty; this is a contradiction since p has degree d + 1 -/
      case isFalse hS_empty => grind

    /- Let f be the function that assigns x the image of r_coeffs on x, whenever
    x ≤ d, and otherwise assigns to x the value c. -/

    let f : ℕ → ℝ := Function.update r_coeffs (d + 1) c

    /- Write our chosen set of coefficients, f, into the goal -/
    refine ⟨f, ?_⟩

    /- HANDLE RIGHT HAND SIDE OF EQUALITY -/

    /- Split the goal sum into two summations: 1. a summation over monomials with degree less than d+1, 2. a single monomial with degree equal to d + 1.
    rw?? -/
    rw [Finset.sum_range_succ]

    -- /- Since f assigns values in the domain, x, that satisfy x≤ d, the image of r_coeffs on x, we can substitute that in the goal. -/
    /- In each split summation, substitute in f according to how we defined it above. -/
    unfold f
    rw [show ∑ x ∈ Finset.range (d + 1), MvPolynomial.C (f x) * esymm (Fin n) ℝ x = ∑ x ∈ Finset.range (d + 1), MvPolynomial.C (r_coeffs x) * esymm (Fin n) ℝ x by sorry]
    rw [Function.update_self]

    /- HANDLE LEFT HAND SIDE OF EQUALITY -/

    /- By the induction assumption, the left-hand side r can be expanded as a sum over elementary symmetric polynomials -/
    rw [hp_split]
    rw [r_esymm_expansion]

    /- The left- and right-hand sides of the equality both contain exactly
    the induction assumption; cancel them. -/
    simp


    /- What remains is to show q = ceₐd -/
    rw [MvPolynomial.C_mul']
    unfold q
    -- have hpnpnempty : p.support.Nonempty:= by sorry
    -- obtain ⟨a, ha, haa⟩ := Finset.exists_mem_eq_sup p.support hpnpnempty fun x => x.sum fun _ e => e

    have : ∃ m ∈ p.support, (m.sum fun _ e => e) = p.totalDegree := by
      have := not_imp_not.mpr MvPolynomial.totalDegree_zero

      have hsupp : p.support.Nonempty := Finsupp.support_nonempty_iff.mpr
      obtain ⟨m, hm, hdeg⟩ := Finset.exists_mem_eq_sup p.support hsupp (fun s => s.sum fun _ e => e)
      exact ⟨m, hm, hdeg.symm⟩


    have := p.totalDegree



    have : ∑ m ∈ S_qmon, (MvPolynomial.monomial m) (p.coeff m) =
           (∑ m ∈ S_qmon, MvPolynomial.monomial m c) := by simp_all only [AddMonoidAlgebra.coeff_add,
             AddMonoidAlgebra.coeff_sum, Finsupp.coe_add, coe_finsetSum, Pi.add_apply,
             Finset.sum_apply, MvPolynomial.coeff_C_mul, mem_filter, MvPolynomial.mem_support_iff,
             ne_eq, Nat.add_left_cancel_iff, implies_true]

    rw [this]
    have cneqze : c ≠ 0 := by hint

    have : ∑ m ∈ S_qmon, (MvPolynomial.monomial m) c = ∑ m ∈ S_qmon, MvPolynomial.C c * m.prod (fun i e => X i ^ e) := by sorry
    rw [this]
    simp

    /- Factor out c on the left-hand side -/
    rw [← Finset.mul_sum]
    rw [C_eq_smul_one]
    simp

    /- Convert smul into * -/
    simp only [Algebra.smul_def, MvPolynomial.algebraMap_eq]
    simp

example
    (n d : ℕ)
    (p : MvPolynomial (Fin n) ℝ)
    (hpsym : p.IsSymmetric)
    (hpdeg : p ∈ restrictDegree (Fin n) ℝ 1)
    (hpdegleqze : p.totalDegree = d + 1) :
    ∑ i ∈ {m ∈ p.support | ∑ j ∈ m.support, m j = d + 1},
      ∏ a, MvPolynomial.X a ^ i a =
        esymm (Fin n) ℝ (d + 1) := by

  apply MvPolynomial.ext
  intro m
  by_contra h

  apply h

section
variable (x : (Fin n) →₀ ℕ)
variable (d : ℕ)

#check x.support.sum
#check (x.support.sum fun _ e =>  e)
#check (x.support.sum fun _ val => val)
#check d + 1
#check (x.support.sum (fun val =>  x val) = d + 1)
#check fun a b => (if (a ∈ x.support) then MvPolynomial.X a else 0)
end

section
variable (p : MvPolynomial (Fin n) ℝ)
variable (d : ℕ)
#check p.support
#check p.support.filter (fun m => (m.support.sum (fun val =>  m val) = d + 1))
#check p.support.sum fun x => x


end

#check (MvPolynomial.X (σ := Fin n) (R:=ℝ))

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



example
    {n d : ℕ}
    (p : MvPolynomial (Fin n) ℝ)
    -- (heq_coeffs : ∀m ∈ p.support.filter (fun m => (m.support.sum (fun val =>  m val) = d + 1)), p.coeff m = c)
    (hpsymm : IsSymmetric p)
    (hpdeg : p ∈ restrictDegree (Fin n) ℝ 1)
    (hpdegleqze : p.totalDegree = d + 1) :
    ∑ i ∈ (Type_ p (d + 1)),
      ∏ a, MvPolynomial.X a ^ i a =
        esymm (Fin n) ℝ (d + 1) := by sorry

example
    {n d : ℕ}
    (p : MvPolynomial (Fin n) ℝ)
    -- (heq_coeffs : ∀m ∈ p.support.filter (fun m => (m.support.sum (fun val =>  m val) = d + 1)), p.coeff m = c)
    (hpsymm : IsSymmetric p)
    (hpdeg : p ∈ restrictDegree (Fin n) ℝ 1)
    (hpdegleqze : p.totalDegree = d + 1) :
    -- ∑ i ∈ p.support.filter (fun m => (m.support.sum (fun val =>  m val) = d + 1)),
    ∑ x ∈ {m ∈ p.support | m.degree = d+1},
      ∏ a, MvPolynomial.X a ^ x a =
        esymm (Fin n) ℝ (d + 1) := by

  simp_rw[degree_eq_sum]
  have h (x : Fin n →₀ ℕ) :
    ∑ i ∈ x.support, x i = ∑ i, x i :=
  Finsupp.sum_fintype x (fun _ a => a) (fun _ => rfl)
  simp only [← h]

  -- Every exponent is one or zero
  have hbit : ∀ m ∈ p.support, ∀ i ∈ m.support, m i = 1 := by
      intro m hm
      intro i hi
      rw [mem_restrictDegree (Fin n) p 1] at hpdeg
      specialize hpdeg m hm i
      grind

  /- Fix a monomial m in p. The sum of all the exponents in m equals the
  number of non-zero exponents of m (the cardinality of the support of m's exponent vector).
  -/
  have hcard : ∀ m ∈ p.support,
      (∑ i ∈ m.support, m i) = m.support.card := by
      intro m hm
      rw [Finset.card_eq_sum_ones m.support]
      apply Finset.sum_congr
      rfl
      apply hbit
      exact hm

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
                    (lma1226 p hpsymm hpdeg hpdegleqze b (by grind))

      -- Prove that indeed the total degree of the monomial given by choice vector is equal to d+1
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
