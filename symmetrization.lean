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
import MyProject.multlinear_symmetric_expansion

open Finsupp Fintype



open Nat hiding log
open Finset Metric Real WithLp
open Set Finset
open MvPolynomial BigOperators Finset Fintype Polynomial
open scoped Pointwise
open scoped Classical


noncomputable section

/- Counting Lemmas -/
def F {n : ℕ} (S : Finset (Fin n)) (g : Fin n → ℕ) : ℕ := ∏ x ∈ S, g x


lemma lma_subset
  {n : Nat}
  (T : Finset (Finset (Fin n)))
  (x : Fin n → ℕ)
  (A : Finset (Finset (Fin n)))
  (ha : A = T.filter (fun L => ∀ i ∈ L, x i = 1)) :
  A ⊆ T := by
  intro x
  rw [Finset.ext_iff] at ha
  intro h1
  have hx := (ha x).mp h1
  rw [mem_filter] at hx
  exact hx.left


lemma lma_split_sum
  {n : Nat}
  (T : Finset (Finset (Fin n)))
  (x : Fin n → ℕ)
  (A : Finset (Finset (Fin n)))
  (ha : A = T.filter (fun L => ∀ i ∈ L, x i = 1)) :
  ∑ s ∈ T, ∏ i ∈ s, x i =
    (∑ s ∈ (T \ A), ∏ i ∈ s, x i) + (∑ s ∈ A, ∏ i ∈ s, x i) := by
  apply symm
  apply Finset.sum_sdiff
  apply lma_subset; repeat' assumption


lemma lma_A_one
  {n : Nat}
  (T : Finset (Finset (Fin n)))
  (x : Fin n → ℕ)
  (A : Finset (Finset (Fin n)))
  (ha : A = T.filter (fun L => ∀ i ∈ L, x i = 1)) :
  ∑ s₁ ∈ A, ∏ i ∈ s₁, x i = ∑ s₁ ∈ A, 1 := by
  rw [sum_eq_sum_iff_of_le ?_]
  · intro L lh
    rw [← subset_iff_eq_of_card_le ?_] at ha
    suffices L ∈ (T.filter (fun L => ∀ i ∈ L, x i = 1)) by
      rw [mem_filter] at this
      apply Finset.prod_eq_one
      exact fun x' hx' => (this.right x' hx')
    exact ha lh

    exact Nat.le_of_eq (congrArg card (id (Eq.symm ha)))

  · intro L lh
    suffices ∏ i ∈ L, x i = 1 by
      set a:= ∏ i ∈ L, x i with h
      apply le_of_eq_of_le this
      simp

    rw [← subset_iff_eq_of_card_le ?_] at ha
    suffices L ∈ (T.filter (fun L => ∀ i ∈ L, x i = 1)) by
      rw [mem_filter] at this
      apply Finset.prod_eq_one
      exact fun x' hx' => (this.right x' hx')
    exact ha lh
    exact Nat.le_of_eq (congrArg card (id (Eq.symm ha)))


lemma lma_TdiffA_ze
  {n : Nat}
  (T : Finset (Finset (Fin n)))
  (A : Finset (Finset (Fin n)))
  (g : Fin n → ℕ)
  (hg : ∀ i : Fin n, g i = 0 ∨ g i = 1)
  (ha : A = T.filter (fun L => ∀ i ∈ L, g i = 1)) :
  ∑ s₁ ∈ T \ A, ∏ i ∈ s₁, g i = ∑ s₁ ∈ T \ A, 0 := by
  /-F is the product function of the elements of the S-/
  apply Finset.sum_congr rfl
  classical
  intro x hx
  rw [Finset.mem_sdiff, ha, Finset.mem_filter] at hx
  by_contra h
  apply hx.2
  exact ⟨hx.1, fun i hi =>
    (hg i).resolve_left (Finset.prod_ne_zero_iff.mp h i hi)⟩

lemma lma0
  {n : Nat}
  (T : Finset (Finset (Fin n)))
  (x : Fin n → Nat)
  (hx : ∀ i, x i = 0 ∨ x i = 1)
  (A : Finset (Finset (Fin n)))
  (ha : A = T.filter (fun L => ∀ i ∈ L, x i = 1)) :
  ∑ s₁ ∈ T \ A, ∏ i ∈ s₁, x i + ∑ s₂ ∈ A, ∏ i ∈ s₂, x i =
    (∑ s₂ ∈ A, 1) + (∑ s₁ ∈ (T \ A), 0) := by

  /- Lets first prove that -/
  have hs₁ : ∑ s₁ ∈ T \ A, ∏ i ∈ s₁, x i = ∑ s₁ ∈ T \ A, 0 := by
    exact lma_TdiffA_ze T A x hx ha
  have hs₂ : ∑ s₂ ∈ A, ∏ i ∈ s₂, x i = ∑ s₂ ∈ A, 1 := by
    exact lma_A_one T x A ha

  /- Using the above, we get-/
  rw [hs₁]
  rw [hs₂]
  simp


lemma lma1
  {n : Nat}
  (T : Finset (Finset (Fin n)))
  (x : Fin n → Nat)
  (hx : ∀ i, x i = 0 ∨ x i = 1)
  (A : Finset (Finset (Fin n)))
  (ha : A = T.filter (fun L => ∀ i ∈ L, x i = 1)) :
  ∑ s₁ ∈ T \ A, ∏ i ∈ s₁, x i + ∑ s₂ ∈ A, ∏ i ∈ s₂, x i =
    (∑ s₂ ∈ A, 1) := by

  calc
    ∑ s₁ ∈ T \ A, ∏ i ∈ s₁, x i + ∑ s₂ ∈ A, ∏ i ∈ s₂, x i =
        (∑ s₂ ∈ A, 1) + (∑ s₁ ∈ (T \ A), 0) := by
          apply lma0 T x hx A ha
    _ = (∑ s₂ ∈ A, 1) + 0 := by rw [sum_const_zero]
    _ = ∑ s₂ ∈ A, 1 := by simp


/- nth symmetric polynomial valuation equals the sum cardinality of a set A where A
is the set containing xᵢ iff xᵢ ≠ 0 -/
lemma lma_main0
  (n : Nat)
  (T : Finset (Finset (Fin n)))
  (x : Fin n → Nat)
  (hx : ∀ i, x i = 0 ∨ x i = 1)
  (A : Finset (Finset (Fin n)))
  (ha : A = T.filter (fun L => ∀ i ∈ L, x i = 1)) :
  ∑ s ∈ T, ∏ y ∈ s, x y  = ∑ s₂ ∈ A, 1 := by

  have : ∑ s ∈ T, ∏ i ∈ s, x i =
      ∑ s₁ ∈ T \ A, ∏ i ∈ s₁, x i + ∑ s₂ ∈ A, ∏ i ∈ s₂, x i := by
    apply lma_split_sum T x A ha

  rw [this]
  apply lma1
  repeat' assumption

/- Lemma: The sum of all  -/
lemma lma_main1
  {n : ℕ}
  (k : ℕ)
  (x : Fin n → ℕ)
  (hx : ∀ i, x i = 0 ∨ x i = 1) :
  ∑ s ∈ (Finset.univ.powersetCard k), ∏ i ∈ s, x i =
    Nat.choose (hammingNorm x) k := by
  classical
  let S : Finset (Fin n) := Finset.univ.filter (fun i => x i ≠ 0)
  let A := (Finset.univ.powersetCard k).filter
    (fun L : Finset (Fin n) => ∀ i ∈ L, x i = 1)

  have hforward : S.powersetCard k ⊆ A := by
    intro L hL
    have h := Finset.mem_powersetCard.mp hL

    have hgood : ∀ i ∈ L, x i = 1 := by
      intro i hi
      have hiS := h.1 hi
      have hne : x i ≠ 0 := (Finset.mem_filter.mp hiS).2
      exact (hx i).resolve_left hne

    have huniv : L ∈ Finset.univ.powersetCard k :=
      Finset.mem_powersetCard.mpr ⟨Finset.subset_univ L, h.2⟩
    exact Finset.mem_filter.mpr ⟨huniv, hgood⟩

  have hbackward : A ⊆ S.powersetCard k := by
    intro L hL
    have h := Finset.mem_filter.mp hL

    have hsub : L ⊆ S := by
      intro i hi
      have hne : x i ≠ 0 := by
        rw [h.2 i hi]
        decide
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩

    have hcard : L.card = k := (Finset.mem_powersetCard.mp h.1).2
    exact Finset.mem_powersetCard.mpr ⟨hsub, hcard⟩

  have hA : S.powersetCard k = A :=
    Finset.Subset.antisymm hforward hbackward

  have h := lma_main0 n (Finset.univ.powersetCard k) x hx
    (S.powersetCard k) hA

  rw [Finset.sum_const, smul_eq_mul, mul_one, Finset.card_powersetCard] at h
  exact h

/- Elementary symmetric polynomials Proofs! -/

/-Lemma 1: Characterization on symmetric multivariate polynomials evaluated at a boolean value:
Let p ∈ R[X₁, …, Xₙ] be the kth symmetric polynomial in n variables, then p evaluated at
boolean string x of length n is equal to Comb(|x|, k), where |x| is the hamming weight of x.
-/
lemma esymm_counting_identity
    /- Givens -/
    (n k : ℕ)
    (x : Fin n → ℝ)

    /- Assumptions -/
    /- x is a binary string -/
    (hx : ∀ i, x i = 0 ∨ x i = 1)

    /- Conclusions -/
    :

    MvPolynomial.eval x (MvPolynomial.esymm (Fin n) ℝ k) = ((hammingNorm x).choose k : ℝ) := by
  classical

  /- Note: In this lemma, due to lean4's strictness about differentiating between ℝ and ℕ,
  we will need a 'translation' between the input x of the type 'Real' and the input
  x casted as the type 'Nat'. -/

  /- Epxand the definitions in the goal -/
  rw [MvPolynomial.esymm]
  simp only [map_sum, map_prod, MvPolynomial.eval_X]

  /- Cast x into a natural number. -/
  let x_cast_nat : Fin n → ℕ := fun i => if x i = 1 then 1 else 0

  /- Shows our casted x is a binary string. -/
  have hx_cast : ∀ i, x_cast_nat i = 0 ∨ x_cast_nat i = 1 := by
    intro i
    dsimp [x_cast_nat]
    split
    · exact Or.inr rfl
    · exact Or.inl rfl

  /- (1) x casted into Nat and x as Real are numerically identical. -/
  have hx_cast_eq_x : ∀ i, (x_cast_nat i : ℝ) = x i := by
    intro i
    rcases hx i with hi | hi
    · simp [x_cast_nat, hi]
    · simp [x_cast_nat, hi]

  /- (2) Since  both x as Nat and x as ℝ are numerically equal,
  their hamming weights as Nat and as ℝ must also be equal. -/
  have hnorm_nat_eq_real : hammingNorm x_cast_nat = hammingNorm x := by
    unfold hammingNorm
    apply congrArg Finset.card
    apply Finset.filter_congr
    intro i hi
    rw [← hx_cast_eq_x i]
    simp only [Nat.cast_eq_zero]
    simp

  /- Fact that e_k (x) = comb(|x|, k) ∈ ℕ, then casts the result to ℝ. -/
  have hcount := congrArg (fun m : ℕ => (m : ℝ))
    (lma_main1 k x_cast_nat hx_cast)

  /- by (1) and (2), subsitute in the ℕ types in 'hcount' for their ℝ
  casted counterparts. -/
  simp only [Nat.cast_sum, Nat.cast_prod, hx_cast_eq_x, hnorm_nat_eq_real] at hcount

  /- This gives the claim. ▪-/
  exact hcount

/- Lemma 2: Every symmetric polynomial has a univariate counterpart: Let eₖ be the
kth symmetric polynomial in n variables. There exists polynomial qₖ satisfying
  1. p ≅(|x|) q
  2. deg (qₖ) ≤ deg (eₖ)
-/
lemma esymm_exists_univariate (n k : ℕ) :
    ∃ q : Polynomial ℝ,
      (∀ x : Fin n → ℝ,
        (∀ i, x i = 0 ∨ x i = 1) →
        Polynomial.eval (∑ i, x i) q =
          MvPolynomial.eval x (MvPolynomial.esymm (Fin n) ℝ k)) ∧
      q.natDegree ≤ k := by

  /- Let's prove ∃ q that satisfies the claim -/
  /- Take q = (x)ᵣ/ r! -/
  let q := (1 / (k.factorial : ℝ)) • descPochhammer ℝ k

  /- Let's prove that q = (x)ᵣ /r! works-/
  /- A) First let's prove that deg(q) ≤ k -/
  have hdeg : q.natDegree ≤ k := by

    /- Fact: deg (pq) ≤ deg (p) + deg(q) -/
    have hmul := Polynomial.natDegree_mul_le
      (p := descPochhammer (R := ℝ) k)
      (q := (k.factorial : Polynomial ℝ))

    /- We conclude by simplification of fact -/
    simp at hmul
    unfold q

    simp only [one_div, ge_iff_le]
    rw [Polynomial.smul_eq_C_mul ((k.factorial : ℝ))⁻¹]
    rw [natDegree_mul' ?_]
    rw [Polynomial.natDegree_C, zero_add, descPochhammer_natDegree]
    simp
    constructor
    have hk : (k.factorial) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero k
    · rw [← ne_eq k ! 0]
      exact hk
    · rw [← ne_eq (descPochhammer ℝ k) 0]
      exact (monic_descPochhammer ℝ k).ne_zero

  /- B) Let's prove that p(x) = q(|x|) for all bit strings x of size n -/
  have heqbool : ∀ x : Fin n → ℝ,
      (∀ i, x i = 0 ∨ x i = 1) →
      Polynomial.eval (∑ i, x i) q =
        MvPolynomial.eval x (esymm (Fin n) ℝ k) := by
    intro x hx


    /- Use the counting lemmas above in file to show euqality -/
    have counting_identity := esymm_counting_identity n k x hx

    unfold q

    have := Ring.descPochhammer_eq_factorial_smul_choose (R := ℝ) (∑i, x i) k
    rw [← aeval_eq_smeval (∑ i, x i) (descPochhammer ℤ k)] at this
    rw[hammingNorm] at counting_identity


    /- We have to show that the hamming weight of x is definitionally equivelent
    to the sum of all the bits in x -/
    have hsum_x_eq_card : ∑ i, x i = hammingNorm x := by
      classical
      calc
        ∑ i, x i = ∑ i : Fin n, if x i ≠ 0 then (1 : ℝ) else 0 := by
          apply Finset.sum_congr rfl
          intro i _
          exact (hx i).elim (fun hi => by simp [hi]) (fun hi => by simp [hi])
        _ = _ := by exact sum_boole (fun x_1 ↦ x x_1 ≠ 0) Finset.univ

    rw [← Ring.choose_natCast (#{i | x i ≠ 0}) k] at counting_identity
    rw[hsum_x_eq_card] at this
    rw[counting_identity]
    rw [Polynomial.eval_smul, smul_eq_mul]

    /- Handle annoying type conclifts -/
    have hk : (k.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero k
    rw [div_mul_eq_mul_div, div_eq_iff hk]
    simp only [cast_one, one_mul]
    rw [← nsmul_eq_mul']
    rw[hammingNorm] at this
    rw[this.symm]
    rw [hsum_x_eq_card, ← descPochhammer_map (algebraMap ℤ ℝ) k,
      Polynomial.eval_map]
    rfl

  /- We conclude by (A) and (B) -/
  refine ⟨q, heqbool, hdeg⟩


/- Symmetric multilinear polynomials Proofs! -/

/-
Symmetric:
      p₁(x, y) = x + y - Is symmetric

      p₂ (x, y) = x² + y - not symmtric
      p₂ (2, 1) = 4 + 1= 5 - not symmtric
      p₂ (1, 2) = 1 + 2 =3 - not symmtric

      p₂ (y, x) = y² +  x

      p₃ (x, y) = xy + x

      p (x, y) = xy
      p (y, x) = yx

Multlinear:
  p (x, y) = xy  + y
  p (x, y) = xy  + x

  Not:
    p (x, y) = xy  + y²
    p (x, y) = x²

-/

-- I want to conclude Let $p \in \mathbb R[x]$. Let $e_1, \ldots, e_n$ be a basis for the vector space of polynomials. $p$ can be expressed as the sum of monomials $e_i$ over the range $\{0,1, \ldots, \deg (p)\}$:
-- How can we from the follwoing code so far, at a high level?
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
both multlinear and symmetric. -/
structure is_symm_mln_polynomial {n : ℕ}
    (p : MvPolynomial (Fin n) ℝ) : Prop where
    hsym : MvPolynomial.IsSymmetric p
    hmln : p ∈ MvPolynomial.restrictDegree (Fin n) ℝ 1

-- ∑ t ∈ powerset Finset.univ, ∏ i ∈ t, MvPolynomial.X i = ↑((hammingNorm x).choose k)

#check ∑ S ∈ (Finset.univ : Finset (Fin (n + 1))).powerset, ∏ i ∈ S, MvPolynomial.X i

#check ∑ t ∈ powerset (Finset.univ : Finset (Finset (Fin n)))

-- example

--     (p : MvPolynomial (Fin n) ℝ)
--     (hmln : p ∈ MvPolynomial.restrictDegree (Fin n) ℝ 1) :


--     p  = ∑ x,


/- Defines the set of multlinear and symmetric polynomials as a vector space. -/
/- TODO: Is there a way to declare this submodule/vectospace in a way that is
similar to how mathlib does it for the submoduleof polynomials with restricted
degree, here: https://leansearch.net/doc/Mathlib.RingTheory.MvPolynomial.Basic.html#MvPolynomial.restrictDegree

How they do it seems simpler.

-/
def symm_mln_vector_space : Submodule ℝ (MvPolynomial (Fin n) ℝ) where
  /- The set of polynomials that are multlinear and symmetric. -/
  carrier := {p | is_symm_mln_polynomial p}

  /- The set of multi-linear symmetric polynomials is closed under addition. -/
  add_mem' := by
    /- Assume a and b are symm, muln polynomials. -/
    intro a b ha hb

    /- Let's show they are closed under addition. -/

    /- Since a and b are in the set of multilinear symmetric polynomials, they
    are both individually symmetric and multilinear. -/
    rw [mem_ofPred] at ha
    rw [mem_ofPred] at hb

    obtain ⟨hsym_a, hmln_a⟩ := ha
    obtain ⟨hsym_b, hmln_b⟩ := hb

    /- It is sufficient to show that a + b is also symm and multilinear. -/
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

    /- It is sufficient to show that cx is also symm and multilinear. -/
    refine mem_ofPred.mpr ?_
    refine { hsym := ?_, hmln := ?_ }

    /- Since x in the set of multilinear symmetric polynomials, it is symmetric and multilinear. -/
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

-- a proof of this is also given by [Gopalan, section 2.2, proposition 2.12, page](https://sites.cc.gatech.edu/people/home/parik/RESEARCH/thesis.pdf).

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

example
  (n : ℕ)
  (p : MvPolynomial (Fin n) ℝ)
  (hpsym : p.IsSymmetric)
  (hpdeg : p ∈ restrictDegree (Fin n) ℝ 1)
  (hpdegleqze : p.totalDegree ≤ 0)
  :
  p.support.card =  := by sorry
  -- ∃ a, p = ∑ k ∈ {0}, MvPolynomial.C (a k) * esymm (Fin n) ℝ k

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
        /- By contradiction assume a ≠ b. This means that there is some value k∈ ℤ^+, 0 ≤ k ≤ n such that a (k) ≠ b (k) -/

        /- Assume a, b ∈ supp (p) such that Ia = Ib. This means that a(i)= b(i) if a(i) = 0 for i ==0,.., n -/
        intro a ha b hb haeqb

        /- By contradiction assume a ≠ b. This means that there is some value k∈ ℤ^+, 0 ≤ k ≤ n such that a (k) ≠ b (k) -/
        by_contra hneq
        obtain ⟨k, hk⟩ := Finsupp.ne_iff.mp hneq

        /- However, by assumption, a (i), b (i)  ∈ {0,1} for i = 0,1…, n -/
        have hak : a k = 0 ∨ a k = 1 := by by_cases h : a k = 0 <;> first | apply Or.inl h | apply hmon_exp_only_ze_one a ha k (Finsupp.mem_support_iff.mpr h)
        have hbk : b k = 0 ∨ b k = 1 := by by_cases h : b k = 0 <;> first | apply Or.inl h | apply hmon_exp_only_ze_one b hb k (Finsupp.mem_support_iff.mpr h)

        /- Thus, if a (k) ≠ b (k), it must be that  a(k) = 0 and b (k) = 1, or a(k)=1 and b (k) = 0. -/
        have hcases : (a k = 0 ∧ b k = 1) ∨ (a k = 1 ∧ b k = 0) := by omega

        /- This contradicts the fact that Ib =  Ia. -/
        have hs : k ∈ a.support ↔ k ∈ b.support := by rw [haeqb]
        simp only [Finsupp.mem_support_iff] at hs
        omega

      /- Surjectivity -/
      ·
          intro b hb

          /- Let b ∈ P_d(n) and define the indicator vector of b. -/
          let fn_b := fun i : Fin n => if i ∈ b then (1 : ℕ) else 0

          /- Assume otherwise. That is, assume there is b ∈ P_d(n) with vec(b) ≠ s for any s ∈ supp(p). -/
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

    /- Take a₀ to be the sum of the coeffients of monomials whose total degree is
    0 (sum of the constants). -/
    let a : ℕ → ℝ := fun _ => ∑ m ∈ p.support with m.sum (fun _ e => e) = 0, p.coeff m
    refine ⟨a, ?_⟩

    /- Let's prove p (x) = a₀ e₀ = a₀. -/
    simp only [sum_singleton, esymm_zero, mul_one] -- Substitutes in the definition of 0th sym elementary polynomial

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

      /- Since ℓ (x) = p(x) - a₀ ≠ 0,  the support of ℓ (x) is not empty. There is atleast
      one monomial in ℓ (x) with coefficient not equal to zero. Call it d. -/
      have ⟨d, hd⟩  := MvPolynomial.exists_coeff_ne_zero  h

      /- Define the degree of a monomial m as the sum of the exponents on the
      variables apearing in m. -/
      let monomial_deg := fun (m : Fin n →₀ ℕ) => ∑ i ∈ m.support, m i

      /- Let's first show each  monomial in  ℓ (x) = p(x) - a₀ has positive degree. -/
      have hpos_deg_mon : ∀ m ∈ ℓ.support, monomial_deg m > 0 := by

        /- Fix an arbitary monomial m in the support of ℓ (x). -/
        intro m hm
        unfold monomial_deg

        /- m is in the support of ℓ (x) -/
        have h1 : m ∈ (p - MvPolynomial.C (σ := Fin n) (a 0)).support := hm

        /- Since a₀ is the sum off all degree zero monomials of p(x),
        the support of ℓ (x)=p(x) - a₀ contains only positive degree monomials. -/
        have h2 : 0 ∉ (p - MvPolynomial.C (a 0)).support := by simp [a, Finsupp.sum, ← Finsupp.degree_apply, Finsupp.degree_eq_zero_iff, Finset.sum_filter] <;> grind

        /- Therefore,  since m is in the suppeq_of_support_eq_of_coeff_zero_or_oneort of ℓ (x) [h1], m is a monomial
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
        /- The monomial d has total degree bigger than zero since ℓ (x) only
        monomials with positive total degree. -/
        0 < monomial_deg d := hpos_deg_mon d (mem_support_iff.mpr hd)

        /- Moreover, the total degree of ℓ(x) is the maximum of any one it's monomials.  -/
        monomial_deg d ≤ ℓ.totalDegree := MvPolynomial.le_totalDegree (mem_support_iff.mpr hd)

    /- Therefore, the total degree of d ∈ support (p - a₀) is bigger than zero. -/
    /- The polynomial ℓ (x) = p (x) - a₀ has total degree atleast total degree d -/
    /-So we have  0 < Deg d ≤ deg p - c₀ -/

    /- FACT 2: Now let's show that degree of p is atleast deg of ℓ: deg (ℓ) ≤ deg (p) -/
    have FACT2_hℓdeg_le_pdeg : ℓ.totalDegree ≤ p.totalDegree :=  by

      /- Substitue in the definition of ℓ (x) -/
      unfold ℓ

      rw [sub_eq_add_neg p (MvPolynomial.C (a 0)), ← map_neg] -- Push negative into constant polynomial

      /- Observe, deg (ℓ) = deg(p - a₀) = max (deg p, deg a₀) = max (p, 0) ≤  deg (p) -/
      calc
        (p + MvPolynomial.C (-a 0)).totalDegree ≤  max p.totalDegree (MvPolynomial.C (σ := Fin n) (-a 0)).totalDegree := totalDegree_add p (MvPolynomial.C (σ := Fin n) (-a 0))
        _ = p.totalDegree := by simp only [totalDegree_C, _root_.zero_le, sup_of_le_left]


    /- Thus 0 < deg (p), a contradiction. This completes the base case. -/
    exact Nat.lt_of_lt_of_le FACT1_hℓdeg_ge_ze FACT2_hℓdeg_le_pdeg


  /- Assume the claim is true up to k. Let's prove it also true for k + 1-/
  | succ d inductive_assumption =>
    /- Let the base case be that the polynomial p has total degree 0.
    We must show that p = a₀e₀ for some constant a₀, where e₀ is the 0th
    elementary symmetric polynomial in n variables, given by e₀ = 1. -/
    intro p hpsym hpdeg hpdegleqze

    have hp_split:= split_by_totalDegree n (d + 1) p hpdegleqze

    /- Let r(x) be the monomials of p with degree less than d + 1 and let q(x) be monomials exactly equal to do -/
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
    That is, S contains all the monomials of q. -/
    let S_qmon := p.support.filter (fun n => (∑ i ∈ n.support, n i) = d + 1)

    /- Observe, all coefficients in q are equal to each other.-/
    have hqcoeffs_all_eq : ∀ m ∈ S_qmon, ∀ n ∈ S_qmon, p.coeff m = p.coeff n := by sorry

    /- S.Nonempty is defined as the proposition: ∃ x : α, x ∈ S -/
    -- let c'  : ℝ := if h : (∃ x, x ∈ S) then p.coeff h.choose else 0

    /- Choose an arbitrary coeffficient in q. -/
    let c  : ℝ := if h : S_qmon.Nonempty then p.coeff  h.choose else 0

    /- Let's show every monomial in q has the same coefficient c -/
    have hc : ∀ m ∈ S_qmon, p.coeff m = c := by
      intro m hm
      unfold c

      /- We discuss the two cases depenending on whether S is empty or not -/
      split

      /- Assume S is not empty -/
      case isTrue hS_nempty =>
        apply hqcoeffs_all_eq m hm hS_nempty.choose hS_nempty.choose_spec

      /- Assume S is empty; this is a contradiction since p is degree d + 1 -/
      case isFalse hS_empty => grind

    /- Let f be the function that assigns x the image of r_coeffs on x, whenever
    x ≤ d and otherwise  assigns to x the value c. -/

    let f : ℕ → ℝ := Function.update r_coeffs (d + 1) c

    /- Write out chosen set of coefficients, f, into the goal -/
    refine ⟨f, ?_⟩

    /- HANDLE RIGHT HAND SIDE OF EQUALITY -/

    /- Spl
    rw??
it the goal sum intwo two summations: 1. a summation over monomials with degree less than d+1, 2. a single mnomial with degree equal to d + 1. -/
    rw[Finset.sum_range_succ ]

    -- /- Since f assigns values in domain, x, that satisfy x≤ d, the image of r_coeffs on x, we can subsitute that in the goal. -/
    /- In each split summation, subsitute in f according to how we defined it above. -/
    unfold f
    rw[show ∑ x ∈ Finset.range (d + 1), MvPolynomial.C (f x) * esymm (Fin n) ℝ x  = ∑ x ∈ Finset.range (d + 1), MvPolynomial.C (r_coeffs x) * esymm (Fin n) ℝ x by sorry]
    rw[Function.update_self]

    /- HANDLE LEFT HAND SIDE OF EQUALITY -/

    /- By induction assumtion, the left hand side r can be expanded as a sum over elementary symmetric -/
    rw [hp_split]
    rw[r_esymm_expansion]

    /- left and right hand sides of the equalitiy both contain exactly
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

    /- Factor out c in left hand side -/
    rw [← Finset.mul_sum]
    rw [C_eq_smul_one]
    simp


    /- convert smul into * -/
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



/-Lemma: Multlinear-symmetric can be expanded: If p is a multlinear symmetric
polynomial, then there are {aₖ}ₖ such that p can be written linear combination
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


structure symmetric_uni {n : ℕ}
    (p : MvPolynomial (Fin n) ℝ) (q : Polynomial ℝ) : Prop where
  equality : ∀ x : Fin n → ℝ, (∀ i, x i = 0 ∨ x i = 1) →
                Polynomial.eval (∑ i, x i) q = MvPolynomial.eval x p
  bounded_degree:  q.natDegree ≤ p.totalDegree

/- Theorem: Any symmetric, multlinear polynomial p can be written as a univariate polynomial
whose deg is no more then p.
-/
theorem mlsym_exists_univariate
  (n : ℕ)
  (P : MvPolynomial (Fin n) ℝ)
  (hsym : MvPolynomial.IsSymmetric P)
  (hml : P ∈ MvPolynomial.restrictDegree (Fin n) ℝ 1) :
  ∃ Q : Polynomial ℝ, symmetric_uni P Q := by

  /-(1) Since p is ML and Sym, it can be expanded in terms of elementary symmetric polynomials.
  In particular, there are {a₁, …, aₙ} s.t p = ∑ aₖ eₖ where eₖ is the kth
  symmetric polynomial -/
  obtain ⟨a, hp_as_esym⟩ := mlSym_sum_expansion (n := n) (P := P) hsym hml

  /-(2) Existential witness and witness proof that each symm polynomial eₖ in n
  variables can be written as a univariate qₖ s.t deg (qₖ) ≤ deg (eₖ) -/
  have hesymm_as_uni := esymm_exists_univariate n
  choose qₖ hkesymm_as_uni using hesymm_as_uni -- Function that takes k and returns proof that kth elementary symmetric as univariate equals kth elementary and proof that it's degree is no more than k.


  /-From (2) take Q = as the sum of univariates qₖ with coefficents from (1) -/
  let Q_monomial_terms : (Fin n)→ Polynomial ℝ := fun k ↦ Polynomial.C (a k) * (qₖ k)
  let Q : Polynomial ℝ := ∑ k, Q_monomial_terms k

  /- A) Let's first prove that each Q_monomial_terms k satisfies deg(Q_monomial_terms k) ≤ deg(P) (Each summand is bounded) -/
  -- have hall_leq_k : ∀ k, (Q_monomial_terms k).natDegree ≤ P.totalDegree := by
  have hall_leq_k : ∀ k : Fin n, a k ≠ 0 →
      (Q_monomial_terms k).natDegree ≤ P.totalDegree := by

    /- Prove the case without coefficient 'aₖ' -/
    have lemma_leq_wo_coef :
    ∀ k ∈ (Finset.univ : Finset (Fin n)), a k ≠ 0 →
      (qₖ k).natDegree ≤ P.totalDegree := by

      /- Fix an arbtary k ∈ S -/
      intro  k hk hk_neq_ze

      /- (1) By construction, each qₖ degree no more then deg (eₖ)-/
      exact calc
        (qₖ ↑k).natDegree ≤ k := by exact (hkesymm_as_uni k).right
        _ ≤ P.totalDegree := by


        -- P.totalDegree := by sorry


      /- (2) k ∈  is no more than the S.maximal and S.maximal = Deg(P) -/
      -- have hk_upper_Pdeg : (esymm (Fin n) ℝ ↑k).totalDegree ≤ P.totalDegree: = k.is_le
--
      /- By (1) and (2) we get the claim -/
      -- apply le_trans hqₖ_deg_upper_k hk_upper_Pdeg

    /- Now let's prove the main claim. Fix k ∈ S-/
    intro k hk


    unfold Q_monomial_terms

    /- (1) Lemma invoked for k: Deg (qₖ) ≤ Deg (P) -/
    have h1 := lemma_leq_wo_coef k (by sorry) (hk)

    /- (2) Fact that scalars do not change degree: Deg (C·qₖ) ≤ Deg (qₖ) -/
    have h2 := Polynomial.natDegree_mul_C_le (qₖ k) (a k)
    rw [mul_comm (Polynomial.C (a k)) (qₖ ↑k)]

    /- We conclude by (1) and (2) -/
    exact le_trans h2 h1


  -- Finally, let's show deg(Q) ≤ deg (P)
  have hsumdeg_leq : Q.natDegree ≤ P.totalDegree := by

    /- We conclude by applying fact which asserts bounded summand degree imply bounded total degree -/
    have hnatDegree_sum_le_of_forall_le := Polynomial.natDegree_sum_le_of_forall_le (ι  := Fin (P.totalDegree + 1)) (f := Q_monomial_terms) (n := P.totalDegree)
    exact hnatDegree_sum_le_of_forall_le S hall_leq_k

  /- B) Let's prove that P(x) = Q(|x|) for all bit strings x of size n-/
  have hp_eq_q_bool : ∀ (x : Fin n → ℝ),
      (∀ (i : Fin n), x i = 0 ∨ x i = 1) →
        Polynomial.eval (∑ i, x i) Q = (MvPolynomial.eval x) P := by

    /-Fix x ∈ {0,1} expand P-/
    intro x hx
    rw[hp_as_esym]

    /- By definition let's rewrite Q as expansion over Q_monomial_termss -/
    have : Q.eval (∑ i, x i) = (∑ k ∈ S, Q_monomial_terms k).eval (∑ i, x i ) := by rfl
    rw[this]

    /- By 'eval_finset_sum' applied to Q we get that evalulation in sum L(|x||, Q) → ∑ᵢ L (|x|, qᵢ) -/
    rw[Polynomial.eval_finsetSum (ι := Fin (P.totalDegree + 1)) (R := ℝ) (s:= S) (g:=Q_monomial_terms) (∑ i, x i)]
    unfold Q_monomial_terms

    /- By Polynomial.MvPolynomial.eval_sum applied P we get that P.eval x = ∑k, (α k).eval x -/
    rw[MvPolynomial.eval_sum (R := ℝ) (s:= S) (f:= (fun y => MvPolynomial.C (a y) * esymm (Fin n) ℝ y)) x]

    /- Apply the fact that two sums are equal iff their respective summands are -/
    apply Fintype.sum_congr

    /- Let's prove every kth summand we have that aₖ·qₖ(|x|) = aₖ·pₖ (x) -/
    intro hk_idx

    /- Simplify out the constant aₖ -/
    simp only [Polynomial.eval_mul, Polynomial.eval_C, map_mul, MvPolynomial.eval_C,
      mul_eq_mul_left_iff]
    constructor

    /- By construction of qₖ we get that qₖ(|x|) = eₖ(x) -/
    have HevalHammingWeightAtIndex : (qₖ hk_idx).eval (∑ i, x i) = (esymm (Fin n) ℝ hk_idx).eval x := (hkesymm_as_uni hk_idx).left x hx
    apply HevalHammingWeightAtIndex

  /- Now give it to lean -/
  refine ⟨Q , ?_⟩

  /- Construct instance of 'symmetric_uni' struct with our chosen polynomials
  and equality proofs. -/
  constructor
  intro x hx
  exact hp_eq_q_bool x hx
  exact hsumdeg_leq


example
    (P Q : MvPolynomial (Fin n) ℝ)
    (hP : P = )
