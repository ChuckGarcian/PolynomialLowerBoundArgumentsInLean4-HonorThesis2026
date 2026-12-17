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
open Finsupp Fintype



open Nat hiding log
open Finset Metric Real WithLp
open Set Finset
open MvPolynomial BigOperators Finset Fintype Polynomial
open scoped Pointwise
open scoped Classical


noncomputable section

/- Symmetric multilinear polynomial proofs! -/

/-
Symmetric:
      p₁(x, y) = x + y - is symmetric

      p₂ (x, y) = x² + y - not symmetric
      p₂ (2, 1) = 4 + 1= 5 - not symmetric
      p₂ (1, 2) = 1 + 2 =3 - not symmetric

      p₂ (y, x) = y² +  x

      p₃ (x, y) = xy + x

      p (x, y) = xy
      p (y, x) = yx

Multilinear:
  p (x, y) = xy  + y
  p (x, y) = xy  + x

  Not:
    p (x, y) = xy  + y²
    p (x, y) = x²

-/

-- I want to conclude: Let $p \in \mathbb R[x]$. Let $e_1, \ldots, e_n$ be a basis for the vector space of polynomials. $p$ can be expressed as the sum of monomials $e_i$ over the range $\{0,1, \ldots, \deg (p)\}$:
-- How can we do this from the following code so far, at a high level?
variable (n : ℕ)

open MvPolynomial

-- theorem split_by_totalDegree
--     (n d : ℕ)
--     (p : MvPolynomial (Fin n) ℝ)
--     (hd : p.totalDegree = d) :
--     p =
--       (∑ m ∈ p.support with m.sum (fun _ e => e) < d,
--         monomial m (p.coeff m)) +
--       (∑ m ∈ p.support with m.sum (fun _ e => e) = d,
--         monomial m (p.coeff m)) := by
--   sorry

theorem split_by_totalDegree
    (n d : ℕ)
    (p : MvPolynomial (Fin n) ℝ)
    (hd : p.totalDegree = d) :
    p =
      (∑ m ∈ p.support with ∑ i ∈ m.support,  m i < d,
        monomial m (p.coeff m)) +
      (∑ m ∈ p.support with ∑ i ∈ m.support,  m i = d,
        monomial m (p.coeff m)) := by
  sorry

theorem split_by_d
    (n d : ℕ)
    (p : MvPolynomial (Fin n) ℝ)
    :
    p =
      (∑ m ∈ p.support with m.sum (fun _ e => e) < d,
        monomial m (p.coeff m)) +
      (∑ m ∈ p.support with m.sum (fun _ e => e) ≥  d,
        monomial m (p.coeff m)) := by
  sorry



/- A predicate that asserts a polynomial with real coefficients is
both multilinear and symmetric. -/
structure is_symm_mln_polynomial {n : ℕ}
    (p : MvPolynomial (Fin n) ℝ) : Prop where
    hsym : MvPolynomial.IsSymmetric p
    hmln : p ∈ MvPolynomial.restrictDegree (Fin n) ℝ 1

-- ∑ t ∈ powerset Finset.univ, ∏ i ∈ t, MvPolynomial.X i = ↑((hammingNorm x).choose k)

#check ∑ S ∈ (Finset.univ : Finset (Fin (n + 1))).powerset, ∏ i ∈ S, MvPolynomial.X i



-- example

--     (p : MvPolynomial (Fin n) ℝ)
--     (hmln : p ∈ MvPolynomial.restrictDegree (Fin n) ℝ 1) :


--     p  = ∑ x,


/- Defines the set of multilinear and symmetric polynomials as a vector space. -/
/- TODO: Is there a way to declare this submodule/vector space in a way that is
similar to how Mathlib does it for the submodule of polynomials with restricted
degree, here: https://leansearch.net/doc/Mathlib.RingTheory.MvPolynomial.Basic.html#MvPolynomial.restrictDegree

The way they do it seems simpler.

-/
def symm_mln_vector_space : Submodule ℝ (MvPolynomial (Fin n) ℝ) where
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
    then cx must also be a multilinear polynomial. -/
    refine Submodule.smul_mem (restrictDegree (Fin n) ℝ 1) c ?_
    exact hx.hmln


def esymm_in_esymm_mln_vpsace {n : ℕ} (k : ℕ) : symm_mln_vector_space n := ⟨MvPolynomial.esymm (Fin n) ℝ k, by unfold symm_mln_vector_space n; sorry⟩

-- A proof of this is also given by [Gopalan, section 2.2, proposition 2.12, page](https://sites.cc.gatech.edu/people/home/parik/RESEARCH/thesis.pdf).

-- lemma mlSym_sum_expansion {n : ℕ}
--   (p : MvPolynomial (Fin n) ℝ)
--   (hmem : p ∈ symm_mln_vector_space (n := n)) :
--   ∃ a : Fin (p.totalDegree + 1) → ℝ,
--     p = ∑ k ∈ (Finset.univ : Finset (Fin (p.totalDegree + 1))),
--       MvPolynomial.C (a k) * MvPolynomial.esymm (Fin n) ℝ k := by

variable (p : MvPolynomial ℕ ℝ)
variable  (f : ℕ →₀ ℕ)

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

      /- Our chosen function is well defined -/
      · sorry

      /- Injectivity -/

      ·
        /- By contradiction, assume a ≠ b. This means that there is some value k ∈ ℤ^+, 0 ≤ k ≤ n such that a (k) ≠ b (k) -/

        /- Assume a, b ∈ supp (p) such that Ia = Ib. This means that a(i)= b(i) if a(i) = 0 for i = 0, …, n -/
        intro a ha b hb haeqb

        /- By contradiction, assume a ≠ b. This means that there is some value k ∈ ℤ^+, 0 ≤ k ≤ n such that a (k) ≠ b (k) -/
        by_contra hneq
        obtain ⟨k, hk⟩ := Finsupp.ne_iff.mp hneq

        /- However, by assumption, a (i), b (i)  ∈ {0,1} for i = 0,1…, n -/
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

          /- Since |b| = |a|, by Lemma 1, there is π ∈ Sₙ such that vec(b) = π⁻¹a. -/
          have hperm : ∃ (π : Equiv.Perm (Fin n)), ∀ i, fn_b i = a (π.symm i) := by sorry

          obtain ⟨π, hπ⟩ := hperm

          /- Since p is symmetric, for any π ∈ Sₙ, p(x) = p(π x). -/
          have hsym : MvPolynomial.rename π p = p := hpsym π

          /- By Lemma 2, permuting the variables is equivalent to permuting the exponents. -/
          have hmap : ∀ i, (Finsupp.mapDomain π a) i = fn_b i := by
            intro i
            rw [Finsupp.mapDomain_equiv_apply, hπ]

          /- Thus, the permuted exponent vector has support b. -/
          have hsupp : (Finsupp.mapDomain π a).support = b := by
            apply Finset.ext
            intro i
            rw [Finsupp.mem_support_iff, hmap]
            simp [fn_b]

          /- Since p is symmetric, the permuted exponent vector is in supp(p). -/
          have hmem : Finsupp.mapDomain π a ∈ p.support := by
            rw [← hsym, MvPolynomial.support_rename_of_injective π.injective]
            apply Finset.mem_image.mpr
            refine ⟨a, ha, rfl⟩

          /- This contradicts the assumption that there is no a ∈ supp(p) with vec(b) = a. -/
          apply hneq (Finsupp.mapDomain π a) hmem
          first | apply hsupp | apply hsupp.symm



lemma mlSym_aux (d : ℕ) :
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

    /- By contradiction, assume p is not the constant polynomial a₀. That is, assume  p ≠ a₀ -/
    by_contra h
    push_neg at h

    /- Then their difference is not the zero polynomial:  p - aₐ ≠ 0-/
    rw [← sub_ne_zero] at h

    /- It suffices to show totalDeg(p)>0, since this contradicts the base case
    assumption totalDeg(p)=0. -/
    suffices p.totalDegree > 0 by omega

    /- Put ℓ (x) = p (x) - a₀ -/
    set ℓ  := p - MvPolynomial.C (a 0)

    /- FACT 1: Let's show that ℓ (x) = p(x) - a₀ has total degree bigger than zero: deg (ℓ) > 0 -/
    have FACT1_hℓdeg_ge_ze : 0 < ℓ.totalDegree := by

      /- Since ℓ (x) = p(x) - a₀ ≠ 0,  the support of ℓ (x) is not empty. There is at least
      one monomial in ℓ (x) with coefficient not equal to zero. Call it d. -/
      have ⟨d, hd⟩  := MvPolynomial.exists_coeff_ne_zero  h

      /- Define the degree of a monomial m as the sum of the exponents on the
      variables appearing in m. -/
      let monomial_deg := fun (m : Fin n →₀ ℕ) => ∑ i ∈ m.support, m i

      /- Let's first show each monomial in ℓ (x) = p(x) - a₀ has positive degree. -/
      have hpos_deg_mon : ∀ m ∈ ℓ.support, monomial_deg m > 0 := by

        /- Fix an arbitrary monomial m in the support of ℓ (x). -/
        intro m hm
        unfold monomial_deg

        /- m is in the support of ℓ (x) -/
        have h1 : m ∈ (p - MvPolynomial.C (σ := Fin n) (a 0)).support := hm

        /- Since a₀ is the sum of all degree-zero monomials of p(x),
        the support of ℓ (x)=p(x) - a₀ contains only positive-degree monomials. -/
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
        0 < monomial_deg d := hpos_deg_mon d (mem_support_iff.mpr hd)

        /- Moreover, the total degree of ℓ(x) is the maximum of the degrees of its monomials.  -/
        monomial_deg d ≤ ℓ.totalDegree := MvPolynomial.le_totalDegree (mem_support_iff.mpr hd)

    /- Therefore, the total degree of d ∈ support (p - a₀) is bigger than zero. -/
    /- The polynomial ℓ (x) = p (x) - a₀ has total degree at least the total degree of d -/
    /-So we have  0 < Deg d ≤ deg p - c₀ -/

    /- FACT 2: Now let's show that the degree of p is at least the degree of ℓ: deg (ℓ) ≤ deg (p) -/
    have FACT2_hℓdeg_le_pdeg : ℓ.totalDegree ≤ p.totalDegree :=  by

      /- Substitute in the definition of ℓ (x) -/
      unfold ℓ

      rw [sub_eq_add_neg p (MvPolynomial.C (a 0)), ← map_neg] -- Push the negative into the constant polynomial

      /- Observe that deg (ℓ) = deg(p - a₀) = max (deg p, deg a₀) = max (p, 0) ≤  deg (p) -/
      calc
        (p + MvPolynomial.C (-a 0)).totalDegree ≤  max p.totalDegree (MvPolynomial.C (σ := Fin n) (-a 0)).totalDegree := totalDegree_add p (MvPolynomial.C (σ := Fin n) (-a 0))
        _ = p.totalDegree := by simp only [totalDegree_C, _root_.zero_le, sup_of_le_left]


    /- Thus, 0 < deg (p), a contradiction. This completes the base case. -/
    exact Nat.lt_of_lt_of_le FACT1_hℓdeg_ge_ze FACT2_hℓdeg_le_pdeg


  /- Assume the claim is true up to k. Let's prove that it is also true for k + 1-/
  | succ d inductive_assumption =>
    /- Let the base case be that the polynomial p has total degree 0.
    We must show that p = a₀e₀ for some constant a₀, where e₀ is the 0th
    elementary symmetric polynomial in n variables, given by e₀ = 1. -/
    intro p hpsym hpdeg hpdegleqze

    have hp_split:= split_by_totalDegree n (d + 1) p hpdegleqze

    /- Let r(x) be the monomials of p with degree less than d + 1 and let q(x) be the monomials with degree exactly equal to d + 1 -/
    set r := ∑ m ∈ p.support with ∑ i ∈ m.support, m i < d + 1, (MvPolynomial.monomial m) (p.coeff m)
    set q := ∑ m ∈ p.support with ∑ i ∈ m.support, m i = d + 1, (MvPolynomial.monomial m) (p.coeff m)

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

    /- Observe that all coefficients in q are equal to each other.-/
    have hqcoeffs_all_eq : ∀ m ∈ S_qmon, ∀ n ∈ S_qmon, p.coeff m = p.coeff n := by sorry

    /- S.Nonempty is defined as the proposition: ∃ x : α, x ∈ S -/
    -- let c'  : ℝ := if h : (∃ x, x ∈ S) then p.coeff h.choose else 0

    /- Choose an arbitrary coefficient in q. -/
    let c  : ℝ := if h : S_qmon.Nonempty then p.coeff  h.choose else 0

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
    rw[Finset.sum_range_succ ]

    -- /- Since f assigns values in the domain, x, that satisfy x≤ d, the image of r_coeffs on x, we can substitute that in the goal. -/
    /- In each split summation, substitute in f according to how we defined it above. -/
    unfold f
    rw[show ∑ x ∈ Finset.range (d + 1), MvPolynomial.C (f x) * esymm (Fin n) ℝ x  = ∑ x ∈ Finset.range (d + 1), MvPolynomial.C (r_coeffs x) * esymm (Fin n) ℝ x by sorry]
    rw[Function.update_self]

    /- HANDLE LEFT HAND SIDE OF EQUALITY -/

    /- By the induction assumption, the left-hand side r can be expanded as a sum over elementary symmetric polynomials -/
    rw [hp_split]
    rw[r_esymm_expansion]

    /- The left- and right-hand sides of the equality both contain exactly
    the induction assumption; cancel them.-/
    simp


    /- What remains is to show q = ceₐd -/
   -- rw [esymm_eq_sum_subtype (Fin n) ℝ (d + 1)]
    rw [MvPolynomial.C_mul']
    unfold q

    have : ∑ m ∈ S_qmon, (MvPolynomial.monomial m) (p.coeff m) =
           (∑ m ∈ S_qmon, MvPolynomial.monomial m c) := by sorry

    rw[this]

    have cneqze : c ≠ 0 := by sorry

    have : ∑ m ∈ S_qmon, (MvPolynomial.monomial m) c = ∑ m ∈ S_qmon, MvPolynomial.C c * m.prod (fun i e => X i ^ e) := by sorry
    rw[this]
    simp

    /- Factor out c on the left-hand side -/
    rw [← Finset.mul_sum]
    rw [C_eq_smul_one]
    simp


    /- Convert smul into * -/
    simp only [Algebra.smul_def, MvPolynomial.algebraMap_eq]
    simp
    cases





    -- refine ⟨f, ?_⟩




lemma mlSym_sum_expansion
  (P : MvPolynomial (Fin n) ℝ)
  (hsym : MvPolynomial.IsSymmetric P)
  (hml : P ∈ MvPolynomial.restrictDegree (Fin n) ℝ 1) :
  ∃ a : Fin (P.totalDegree + 1) → ℝ,
    P = ∑ k ∈ (Finset.univ: Finset (Fin (P.totalDegree + 1))),
      MvPolynomial.C (a k) * MvPolynomial.esymm (Fin n) ℝ k := by

  generalize hd : P.totalDegree = d

  induction d generalizing P with
  | zero =>
  | succ d ih => sorry


  -- induction' p.totalDegree with k hk





  -- case zero =>

  --   sorry
  -- case succ =>

  --   sorry

lemma mlSym_sum_expansion {n : ℕ}
  (p : MvPolynomial (Fin n) ℝ)
  (hmem : p ∈ symm_mln_vector_space (n := n)) :
  ∃ a : Fin (p.totalDegree + 1) → ℝ,
    p = ∑ k ∈ (Finset.univ : Finset (Fin (p.totalDegree + 1))),
      MvPolynomial.C (a k) * MvPolynomial.esymm (Fin n) ℝ k := by
  sorry



/-Lemma: Multilinear-symmetric can be expanded: If p is a multilinear symmetric
polynomial, then there are {aₖ}ₖ such that p can be written as a linear combination
of symmetric polynomials
-/
-- lemma mlSym_sum_expansion
--   (P : MvPolynomial (Fin n) ℝ)
--   (hsym : MvPolynomial.IsSymmetric P)
--   (hml : P ∈ MvPolynomial.restrictDegree (Fin n) ℝ 1) :
--   ∃ a : Fin (P.totalDegree + 1) → ℝ,
--     P = ∑ k ∈ (Finset.univ: Finset (Fin (P.totalDegree + 1))),
--       MvPolynomial.C (a k) * MvPolynomial.esymm (Fin n) ℝ k := by sorry




-- def basisV : Module.Basis ℕ ℚ V :=
  -- Module.Basis.mk
