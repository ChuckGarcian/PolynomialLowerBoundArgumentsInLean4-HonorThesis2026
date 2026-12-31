import Mathlib.Topology.Defs.Basic
import Mathlib.Topology.UniformSpace.Real
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Continuous
import Mathlib.Tactic.Cases
import Mathlib.Data.Finset.Range
import Mathlib.Data.Real.Basic
import Mathlib.Data.Finset.Sort
import Mathlib.Algebra.Group.Even
import Mathlib.Tactic.Basic
import Mathlib.SetTheory.Cardinal.Finite
import Init.Classical
import Mathlib.Data.Set.Card
import Mathlib.Logic.Function.Basic
import Mathlib.Tactic.Common
import Mathlib.Algebra.Ring.Parity

open Set Finset

noncomputable section

open Set

/-Define Predicates-/
def isRoot (f : ℝ → ℝ) (x : ℝ) : Prop := f x = 0

def IsRootAlternatingSign (f : ℝ → ℝ) (x : Nat) : Prop :=
  (Even x ∧ f x ≤ -(1 / 6 : ℝ)) ∨
  (Odd x ∧ f x ≥ (1 / 6 : ℝ))

def RootsInSetN (S : Set ℝ) (n : Nat) (f : ℝ → ℝ) : Prop := S.ncard = n ∧ ∀ x ∈ S, isRoot f x ∧ x ∈ (Set.Icc 0 (n : ℝ))


/- Example: Let g(x) = 0 and f(x) be a continuous function such that
for some x and y we have that f(x) < g(x) and g(y) < f(y). Then there must
be some value, c ∈ ℝ, such that f(c) = 0.
-/
lemma thm0
  (x y : ℝ)
  (S : Set ℝ)
  (hse : S = Set.Icc x y)
  (hy : y ∈ S) (hx : x ∈ S) (hs : IsPreconnected S)
  (f : ℝ → ℝ) (hf : ContinuousOn f S)
  (ha : f x ≤ 0)
  (hb : 0 ≤ f y)
  :
  ∃ c : ℝ, isRoot f c  ∧ c ∈ (Set.Icc x (y : ℝ)) := by

    -- Obtain proof that a root exists using IVT
    have s := IsPreconnected.intermediate_value hs hx hy hf
    rw[hse] at s
    have hsz : 0 ∈ Set.Icc (f x) (f y) := ⟨ha, hb⟩
    have l := s hsz
    rw [Set.mem_image f (Set.Icc x y) 0] at l
    exact inter_nonempty_iff_exists_right.mp (s hsz)


/- Theorem: Special case Intermediate value theorem:
Let f(x) be a continuous function such that
for some real numbers x and y, we have that f(x) < -⅙ and ⅙ < f(y). Then there must
be some real value, c, such that f(c) = 0.
-/
theorem lmaIVT
  (x y : ℝ)
  (f : ℝ → ℝ) (hf : Continuous f)
  (ha : f x ≤ - 6⁻¹)
  (hb : 6⁻¹ ≤ f y) :
  ∃ c : ℝ, isRoot f c ∧ c ∈ Set.uIcc x y:= by

  -- Reduce the statement to the more general statement at f(x) ≤ 0 and f(x) ≥ 0; this should be trivial -- emphasis on should :(
  have lowerBoundConv : (-6⁻¹ : ℝ) ≤ 0 := by norm_num
  have upperBoundConv : (6⁻¹: ℝ) ≥ 0 := by norm_num
  have h1 : f x ≤ 0 := by exact LE.le.trans ha lowerBoundConv
  have h2 : 0 ≤ f y := by exact Std.IsPreorder.le_trans 0 (6⁻¹) (f y) upperBoundConv hb

  -- Apply intermediate value theorem
  have h0 : 0 ∈ Set.uIcc (f x) (f y) := by exact Set.mem_uIcc_of_le h1 h2
  have h := intermediate_value_uIcc hf.continuousOn h0
  exact inter_nonempty_iff_exists_right.mp h


/- Quantifer Split -/
lemma lemma0
  (N : ℕ)
  {f : ℝ → ℝ}:
  (∀ x : Fin (N + 1), IsRootAlternatingSign f x) ↔ IsRootAlternatingSign f (N) ∧ ∀ x : Fin (N), IsRootAlternatingSign f x := by
    unfold IsRootAlternatingSign
    exact Fin.forall_iff_castSucc

/- Lemma: Helper lemma used in 'lma_new_root'.
-/
lemma lemmac
      (A B C : Prop)
      (h : ((¬ A ∧ B) ∨ (A ∧ C)))
      (h2 : A ↔ True) :
       A ∧ C
       := by
       -- Trivially true. Dah
       grind

/-
Lemma: Let f: ℝ → ℝ be a continous function. If f alternates sign from n to n + 1
(e.g. f(n)<0 and f(n+1)>0) then there exists a singleteton set S containing the
root in the interval [n, n+1].
-/
lemma lemma_new_root_existence
  (f : ℝ → ℝ) (hf : Continuous f)
  (n : ℕ)
  (h₁ : IsRootAlternatingSign f n)
  (h₂ : IsRootAlternatingSign f (n + 1))
  :
  ∃ c : ℝ, isRoot f c ∧ c ∈ Set.Icc (n : ℝ) (n+1 : ℝ):= by
    simp [RootsInSetN]; simp [IsRootAlternatingSign] at h₁; simp [IsRootAlternatingSign] at h₂

    -- Consider each case: n is either odd or it is even
    cases h₁

    -- n is even
    case inl ha =>
      -- TODO: I tried not to introduce new variables, but now the code looks too dense.
      replace h₂ : Odd (n + 1) ∧ 6⁻¹ ≤ f (n + 1) := by
        rw [← Nat.not_odd_iff_even] at h₂
        apply lemmac (A:=Odd (n + 1))  (B :=(f (n + 1) ≤ -6⁻¹)) (C := 6⁻¹ ≤ f (↑n + 1)) h₂
        simp only [iff_true]; exact Nat.odd_add_one.mpr (Nat.not_odd_iff_even.mpr ha.left)

      apply by simpa using (lmaIVT n (n + 1) f hf ha.right h₂.right)


    -- n is odd
    case inr hb =>
      replace h₂ : Even (n + 1) ∧ f (n + 1) ≤ -6⁻¹ := by
        rw [← Nat.not_even_iff_odd] at h₂
        apply lemmac (A := Even (n + 1)) (B := 6⁻¹ ≤ f (↑n + 1)) (C := f (n + 1) ≤ -6⁻¹) h₂.symm
        simp only [iff_true]
        exact Nat.even_add_one.mpr (Nat.not_even_iff_odd.mpr hb.left)

      -- have  s := by simpa using (lmaIVT (n + 1) n f hf h₂.right hb.right)
      apply by simpa using (lmaIVT (n + 1) n f hf h₂.right hb.right)


/- Helper: the alternating sign condition at n means f n is not zero. -/
lemma alt_ne_zero (f : ℝ → ℝ) (n : ℕ)
  (h : IsRootAlternatingSign f n) : f n ≠ 0 := by
  unfold IsRootAlternatingSign at h
  rcases h with ⟨_, h⟩ | ⟨_, h⟩ <;> intro h0 <;> linarith


/-
Helper Lemma 2: Given set S₁, |S₁| = n, such that it
contains roots of function f in the interval [0, n] and given real number c ∈ [n, n + 1]
and proof f(c)=0, then there exists a set T with |T| = n + 1 such that T contains
roots of f in the interval [0, n + 1].
-/
lemma lemma2
  (f : ℝ → ℝ)
  (hf : Continuous f)
  (n : Nat)
  (h₁ : ∃ S₁ : Set ℝ , RootsInSetN S₁ n f)
  (h₂ : ∃ c : ℝ, isRoot f c ∧ c ∈ Set.Icc (n : ℝ) (n + 1 : ℝ))
  (h₃ : f n ≠ 0) :
  ∃ T : Set ℝ, RootsInSetN T (n + 1) f := by
    unfold RootsInSetN at h₁ ⊢
    obtain ⟨S, hScard, hS⟩ := h₁
    obtain ⟨c, hc, hcI⟩ := h₂
    rw [Set.mem_Icc] at hcI

    -- c is strictly above n, since f n ≠ 0
    have hcn : (n : ℝ) < c :=
      lt_of_le_of_ne hcI.1 (fun h => h₃ (by rw [h]; exact hc))

    -- so c is not already in S
    have hcS : c ∉ S := by
      intro hmem
      have h := (hS c hmem).2
      rw [Set.mem_Icc] at h
      linarith [h.2]

    -- S is finite
    have hSfin : S.Finite := by
      rcases Nat.eq_zero_or_pos n with h0 | hpos
      · apply Set.Finite.subset (Set.finite_singleton (0 : ℝ))
        intro x hx
        have hx' := (hS x hx).2
        rw [Set.mem_Icc] at hx'
        have hn : (n : ℝ) = 0 := by exact_mod_cast h0
        rw [Set.mem_singleton_iff]
        exact le_antisymm (by linarith [hx'.2]) hx'.1
      · exact Set.finite_of_ncard_pos (by rw [hScard]; exact hpos)

    refine ⟨S ∪ {c}, ?_, ?_⟩
    · rw [Set.ncard_union_eq (Set.disjoint_singleton_right.mpr hcS) hSfin
            (Set.finite_singleton c), Set.ncard_singleton, hScard]
    · intro x hx
      rw [Set.mem_union, Set.mem_singleton_iff] at hx
      rcases hx with hx | hx
      · obtain ⟨hr, hI⟩ := hS x hx
        rw [Set.mem_Icc] at hI
        refine ⟨hr, Set.mem_Icc.mpr ⟨hI.1, ?_⟩⟩
        push_cast
        linarith [hI.2]
      · rw [hx]
        have hn0 : (0 : ℝ) ≤ n := by exact_mod_cast Nat.zero_le n
        refine ⟨hc, Set.mem_Icc.mpr ⟨by linarith [hcI.1], ?_⟩⟩
        push_cast
        linarith [hcI.2]

/-
Theorem: If every adjecent pair of integers in the set {0, …, n}, when n ≥ 1,
alternate sign under f (e.g. f(0) < 0 ∧ f(1) > 0), then there is a set S that
contains roots of f, where |S| = nf.

Formaly, the predicate Q(n) is true for any n:

        Q(n): ∀l ∈ {0, …, n}: R(f, l) ⟹ ∃S((|S| = n) ∧ (∀s ∈ S: f(s) = 0))

-/
theorem alternatingSignRootTheorem
  (f : ℝ → ℝ) (hf : Continuous f)
  (n : Nat)
  (hn : 1 ≤ n)
  -- (f : ℝ → ℝ) (hf : Continuous f)
  :
  (∀ x : Fin (n + 1), IsRootAlternatingSign f x) → ∃ S : Set ℝ, RootsInSetN S n f := by

  -- intro h
  -- simp [Q]

  induction n, hn using Nat.le_induction with
  -- Base Case: n = 1
  | base =>
    intro hpfx
    rw [Fin.forall_fin_two] at hpfx

    -- Show new root in [0,1]
    have s := lemma_new_root_existence f hf 0 hpfx.left hpfx.right
    have ps : ∃ S, RootsInSetN S 0 f := by refine ⟨(∅ : Set ℝ), ?_⟩; simp [RootsInSetN]
    exact lemma2 f hf 0 ps s (alt_ne_zero f 0 hpfx.left)

  | succ k hk ih =>
    -- Assume f alternatives sign with respect to parity of x ∈ [k+1]
    show (∀ x : Fin (k + 2), IsRootAlternatingSign f ↑x) → ∃ S, RootsInSetN S (k + 1) f
    intro hf_alt_0_kplus1

    -- Split hypothesis range
    have splitH0k1 := (lemma0 (k + 1)).mp hf_alt_0_kplus1

    -- Proof that the sign of f alternates for j ∈ {0, …, k} w.r.t. j's parity
    have f_alt_0_k :=   splitH0k1.right

    -- Obtain proofs P(f (k)) and P(f(k+1)) are true
    have Pfk_plus_1 : IsRootAlternatingSign f (k + 1) := splitH0k1.left
    have Pfk : IsRootAlternatingSign f k := ((lemma0 k).mp f_alt_0_k).left

    -- Invoke I.H.: Proof Q holds for set Sₖ ⊆ [0, k]
    have hqsk := ih f_alt_0_k

    -- Invoke IVT: Obtain proof Q holds for singleton set {α}₁ ⊆ [k, k + 1], w/ f(α₁) = 0
    have hqs1 := lemma_new_root_existence f hf k Pfk Pfk_plus_1

    -- ∴ Q holds for Sₖ₊₁ = Sₖ ∪ {α}₁
    exact lemma2 f hf k hqsk hqs1 (alt_ne_zero f k Pfk)



#check Set.ncard_union_eq
