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
lemma esymm_eval_eq_choose
    /- Givens -/
    (n k : ℕ)
    (x : Fin n → ℝ)

    /- Assumptions -/
    /- x is a binary string -/
    (hx : ∀ i, x i = 0 ∨ x i = 1)

    /- Conclusions -/
    : MvPolynomial.eval x (MvPolynomial.esymm (Fin n) ℝ k) = ((hammingNorm x).choose k : ℝ) := by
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

  /- by (1) and (2), subsitute in the natural types in hcount for their real
  casted counterparts. -/
  simp only [Nat.cast_sum, Nat.cast_prod, hx_cast_eq_x, hnorm_nat_eq_real] at hcount

  /- This gives the claim. ▪-/
  exact hcount

/- Lemma 2: Every symmetric polynomial has a univariate counterpart: Let pₖ be the
kth symmetric polynomial in n variables. There exists polynomial qₖ satisfying
  1. p ≅(|x|) q
  2. deg (qₖ) ≤ deg (pₖ)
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

    /- Fact: deg (pq) ≤ -----deg (p) + deg(q) -/
    have hmul := Polynomial.natDegree_mul_le
      (p := descPochhammer (R := ℝ) k)
      (q := (k.factorial : Polynomial ℝ))

    /- We conclude by simplification of fact -/
    simp at hmul
    unfold q

    simp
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
    have hs := esymm_eval_eq_choose n k x hx
    unfold q
    have := Ring.descPochhammer_eq_factorial_smul_choose (R := ℝ) (∑i, x i) k
    rw [← aeval_eq_smeval (∑ i, x i) (descPochhammer ℤ k)] at this
    rw[hammingNorm] at hs


    have hsum_x_eq_card : ∑ i, x i = #{i | x i ≠ 0} := by
      classical
      calc
        ∑ i, x i = ∑ i : Fin n, if x i ≠ 0 then (1 : ℝ) else 0 := by
          apply Finset.sum_congr rfl
          intro i _
          exact (hx i).elim (fun hi => by simp [hi]) (fun hi => by simp [hi])
        _ = _ := by exact sum_boole (fun x_1 ↦ x x_1 ≠ 0) Finset.univ

    rw [← Ring.choose_natCast (#{i | x i ≠ 0}) k] at hs
    rw[hsum_x_eq_card] at this
    rw[hs]
    rw [Polynomial.eval_smul, smul_eq_mul]

    /- Handle annoying type conclifts -/
    have hk : (k.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero k
    rw [div_mul_eq_mul_div, div_eq_iff hk]
    simp only [cast_one, one_mul]
    rw [← nsmul_eq_mul']
    rw[this.symm]
    rw [hsum_x_eq_card, ← descPochhammer_map (algebraMap ℤ ℝ) k,
      Polynomial.eval_map]
    rfl

  /- We conclude by (A) and (B) -/
  refine ⟨q, heqbool, hdeg⟩

#check Fintype.sum_congr

/- Symmetric multilinear polynomials Proofs! -/

/-Lemma: Multlinear-symmetric can be expanded: If p is a multlinear symmetric
polynomial, then there are {aₖ}ₖ such that p can be written linear combination
of symmetric polynomials
-/
lemma mlSym_sum_expansion
  (P : MvPolynomial (Fin n) ℝ)
  (hsym : MvPolynomial.IsSymmetric P)
  (hml : P ∈ MvPolynomial.restrictDegree (Fin n) ℝ 1) :
  ∃ a : Fin (P.totalDegree + 1) → ℝ,
    P = ∑ k ∈ (Finset.univ: Finset (Fin (P.totalDegree + 1))),
      MvPolynomial.C (a k) * MvPolynomial.esymm (Fin n) ℝ k := by sorry



#check Finset.le_max'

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

  /-(1) Since p is ML and Sym we get {a₁, …, aₙ} s.t p = ∑ aₖ pₖ where pₖ is the k'th
  symmetric polynomial -/
  obtain ⟨a, hp⟩ := mlSym_sum_expansion (n := n) (P := P) hsym hml

  /-(2) Existential witness and witness proof that each symm polynomia pₖ in n
  variables can be written as a univariate qₖ s.t deg (qₖ) < deg (pₖ) -/
  have hq := esymm_exists_univariate n
  choose qₖ Hqₖ using hq

  /-From (2) take Q = as the sum of univariates qₖ with coefficents from (1) -/
  let q' : (Fin (P.totalDegree + 1))→ Polynomial ℝ := fun k ↦ Polynomial.C (a k) * (qₖ k)
  let S : Finset (Fin (P.totalDegree + 1)) := Finset.univ
  let Q : Polynomial ℝ := ∑ k ∈ S, q' k

  --A) Let's first prove that each q'ₖ satisfies deg(q'ₖ) ≤ deg(P) (Each summand is bounded)
  have hall_leq_k : ∀ k ∈ S, (q' k).natDegree ≤ P.totalDegree := by
    /- Fact: Prove the case without coefficient 'aₖ' -/
    have lemma_leq_wo_coef : ∀ k ∈ S, (qₖ k).natDegree ≤ P.totalDegree := by
      /- Fix an arbtary k ∈ S -/
      intro  k hk

      /- (1) By construction, each qₖ degree no more then k -/
      have hqₖ_deg_upper_k : (qₖ ↑k).natDegree ≤ k := (Hqₖ k).right

      /- (2) k ∈ S is no more than the S.maximal and S.maximal = Deg(P) -/
      have hk_upper_Pdeg : k ≤ P.totalDegree:= k.is_le

      /- By (1) and (2) we get the claim -/
      apply le_trans hqₖ_deg_upper_k hk_upper_Pdeg

    /- Now let's prove the main claim. Fix k ∈ S-/
    intro k hk
    unfold q'

    /- (1) Lemma invoked for k: Deg (qₖ) ≤ Deg (P) -/
    have h1 := lemma_leq_wo_coef k hk

    /- (2) Fact that scalars do not change degree: Deg (C·qₖ) ≤ Deg (qₖ) -/
    have h2 := Polynomial.natDegree_mul_C_le (qₖ k) (a k)
    rw [mul_comm (Polynomial.C (a k)) (qₖ ↑k)]

    /- We conclude by (1) and (2) -/
    exact le_trans h2 h1


  -- Finally, let's show deg(Q) ≤ deg (P)
  have hsumdeg_leq : Q.natDegree ≤ P.totalDegree := by

    /- We conclude by applying fact which asserts bounded summand degree imply bounded total degree -/
    have hnatDegree_sum_le_of_forall_le := Polynomial.natDegree_sum_le_of_forall_le (ι  := Fin (P.totalDegree + 1)) (f := q') (n := P.totalDegree)
    exact hnatDegree_sum_le_of_forall_le S hall_leq_k

  /- B) Let's prove that P(x) = Q(|x|) for all bit strings x of size n-/
  have hp_eq_q_bool : ∀ (x : Fin n → ℝ),
      (∀ (i : Fin n), x i = 0 ∨ x i = 1) →
        Polynomial.eval (∑ i, x i) Q = (MvPolynomial.eval x) P := by

    /-Fix x ∈ {0,1} expand P-/
    intro x hx
    rw[hp]

    /- By definition let's rewrite Q as expansion over q's -/
    have : Q.eval (∑ i, x i) = (∑ k ∈ S, q' k).eval (∑ i, x i ) := by rfl
    rw[this]

    /- By 'eval_finset_sum' applied to Q we get that evalulation in sum L(|x||, Q) → ∑ᵢ L (|x|, qᵢ) -/
    rw[Polynomial.eval_finsetSum (ι := Fin (P.totalDegree + 1)) (R := ℝ) (s:= S) (g:=q') (∑ i, x i)]
    unfold q'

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

    /- By construction of qₖ we get that qₖ(|x|) = pₖ(x) -/
    have HevalHammingWeightAtIndex : (qₖ hk_idx).eval (∑ i, x i) = (esymm (Fin n) ℝ hk_idx).eval x := (Hqₖ hk_idx).left x hx
    apply HevalHammingWeightAtIndex

  /- Now give it to lean -/
  refine ⟨Q , ?_⟩

  /- Construct instance of 'symmetric_uni' struct with our chosen polynomials
  and equality proofs. -/
  constructor
  intro x hx
  exact hp_eq_q_bool x hx
  exact hsumdeg_leq





  -- apply Exists.intro

  -- case w =>
  --   exact Q

  -- case h =>
