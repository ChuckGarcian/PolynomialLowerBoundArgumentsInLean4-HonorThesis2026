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


open Module MvPolynomial

noncomputable section

attribute [local simp] Submodule.coe_sum Submodule.coe_smul
  Submodule.coe_zero

/- A predicate that asserts that a polynomial with real coefficients is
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

The following can be thought of as analogous to the symmetric subspace.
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
    a real number. Let's prove that c • x is also in the set of multilinear symmetric
    polynomials. -/
    intro c x hx

    /- It is sufficient to show that cx is also symmetric and multilinear. -/
    change is_symm_mln_polynomial (c • x)

    /- Since x is in the set of multilinear symmetric polynomials, it is symmetric and multilinear. -/
    obtain ⟨hsym_x, hmln_x⟩ := hx

    /- By the properties of symmetric polynomials, a constant multiple of a symmetric polynomial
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

/- Standard basis vectors in ℝⁿ are independent. This is not used in this file,
but it is useful to know nevertheless. -/
lemma finsupp_indep
    (α : Type*)
    [Fintype α]
    (f : α → ℝ)
    (a : α)
    (h : ∑ x : α, Finsupp.single x (f x) = 0)
    : f a = 0 := by
    /- It is sufficient to prove f (x) = 0 for any x. -/
    suffices f = 0 from by rw [funext_iff] at this; exact this a

    /- Turn f into a finitely supported function using the equivalence between
    finitely supported functions and functions with a finite domain. -/
    rw [← Finsupp.equivFunOnFinite_symm_eq_sum f] at h

    /- Rewrite h as a linear combination of coordinate vectors
    (finitely supported functions with single support). -/
    apply_fun Finsupp.linearCombination
                (R := ℝ)
                (v := fun i : α => Finsupp.single i (1 : ℝ))
                at h

    /- Convert the right-hand side back to zero. -/
    rw [Finsupp.linearCombination_apply ℝ 0] at h
    rw [Finsupp.sum_zero_index] at h

    /- Linear independence of coordinate vectors. -/
    have hfin_indep := Finsupp.linearIndependent_single_one ℝ (α)
    rw [linearIndependent_iff] at hfin_indep

    /- Using the fact that finitely supported functions with single support
    (coordinate vectors) are linearly independent, the expression from h has
    zero coefficient function f. -/
    specialize hfin_indep ((Finsupp.equivFunOnFinite (α := α) (M := ℝ)).symm f) h
    rw [Equiv.symm_apply_eq Finsupp.equivFunOnFinite] at hfin_indep
    exact hfin_indep

/-
Let A = ∪ₖ Aₖ, where Aₖ ∩ Aⱼ = ∅ when k ≠ j. Then ∑k ∑x∈Aₖ, f x = ∑x ∈ A, f x.
-/

-- This was a really bad idea; it made shit so much harder later on when proving coefficients are zero in esymm_indep.
theorem powerset_eq_union_powersetCard
    {α : Type*}
    [AddCommMonoid α]
    (f : Finset (Fin n) → (Fin (n + 1)) → α)
    :
    -- Sum over k = 0, ..., n, then sum over all subsets of size k of f.
    (Finset.univ : Finset (Fin (n + 1))).sum (fun k => (Finset.powersetCard k (Finset.univ : Finset (Fin n))).sum (fun t => f t k))
    =
    (Finset.powerset (Finset.univ : Finset (Fin n))).sum (fun t => (f t (⟨t.card, Nat.lt_succ_of_le (card_finset_fin_le t)⟩ : Fin (n + 1)))) := by
      simp only [Finset.sum_powerset, Finset.card_univ, Fintype.card_fin, Finset.sum_range]

      /- The sums are equal only if the summands of the inner sum are equal. -/
      apply Finset.sum_congr rfl
      intro x hx

      /- The sums of the inner summands are equal only if the functions evaluated at the same i are equal. -/
      apply Finset.sum_congr rfl
      intro y hy
      grind


@[simp] -- Elementary symmetric polynomials are a basis for multivariate polynomials.
-- Elementary symmetric polynomials are independent in ℝ[x₁, …, xₙ].
lemma esymm_indep (n : ℕ) : LinearIndependent ℝ (fun k : Fin (n + 1) => esymm (Fin n) ℝ k) := by

      /- A set of vectors is said to be independent provided that the zero vector can only be made with zero coefficients. -/
      rw [Fintype.linearIndependent_iff]
      intro f h a

      /- Expand each elementary symmetric polynomial as a sum of monomials. -/
      simp only [MvPolynomial.esymm_eq_sum_monomial (Fin n) ℝ] at h
      simp only [Finset.smul_sum, MvPolynomial.smul_monomial, smul_eq_mul, mul_one] at h

      /- Write each summand as a function g(x, y). -/
      let g := fun (x1: Finset (Fin n)) (x2 : Fin (n + 1)) => (monomial (∑ i ∈ x1, Finsupp.single i 1)) (f x2)
      change ∑ k, ∑ t ∈ _, g t k = 0 at h

      /- h can be reindexed as a single sum over the power set of {0, 1, …, n}. -/
      have hflatten_sum := powerset_eq_union_powersetCard
        (α := MvPolynomial (Fin n) ℝ)
        (n := n)
        (f:= g)

      rw[hflatten_sum] at h
      unfold g at h

      -- The monomials are a basis.
      have hindep := (basisMonomials (Fin n) ℝ).linearIndependent.comp
        (f := fun (x : Finset (Fin (n))) => ∑ s ∈ x, Finsupp.single s 1)
        (hf := by
          intro x y h
          ext a
          rw [Finsupp.ext_iff] at h
          specialize h a
          simp only [Finsupp.finset_sum_apply, Finsupp.single_apply] at h
          simp at h
          grind
          )

      -- Simplify the injective map to match the summands of h.
      rw [coe_basisMonomials (Fin n) ℝ] at hindep
      rw [Function.comp_def (fun s ↦ (monomial s) 1) fun x ↦ ∑ s ∈ x, Finsupp.single s 1] at hindep

      -- Factor out the coefficient.
      simp_rw [show ∀ (s : Fin n →₀ ℕ) k, monomial s (f k) = f k • monomial s (1 : ℝ) from fun s k => by rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one]] at h

      -- By the linear independence of the monomials, the coefficients are all zero.
      have hg := Fintype.linearIndependent_iff.mp hindep _ h

      -- Since every coefficient indexed by {0, …, n} is zero, then 'a' must be zero.
      /- f(|s|) = 0 for any s ⊆ {0, 1, …, n}. -/
      /- But for any s ⊆ {0, 1, …, n}, |s| ∈ {0, …, n + 1}. -/
      /- Thus, there is a λ ∈ {0, 1, …, n}, such that |s| = λ. -/
      have helper : a ≤ (Finset.univ : Finset (Fin n)).card := by simp; exact Fin.is_le a
      obtain ⟨w , hw1, hw2⟩ := Finset.exists_subset_card_eq (hns := helper)

      specialize hg w
      have : f a = 0 := by simpa [hw2] using hg
      exact this


lemma b_indep : LinearIndependent ℝ (esymm_basis' (n := n)) :=
  LinearIndependent.of_comp
    (symm_mln_vector_space n).subtype (esymm_indep n)


-- Same as above, but using the special character '⊤', defined by Submodule,
-- that represents the top module (in this case, symm_mln_vs n).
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


@[simp] -- The two sets are equal.
lemma esymm_span_eq (n : ℕ) :
    Submodule.span ℝ
      (Set.range (fun k : Fin (n + 1) => esymm (Fin n) ℝ k)) =
    symm_mln_vector_space n := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨k, rfl⟩
    apply esymm_mem
  · intro p hp

    rw [Submodule.mem_span_range_iff_exists_fun]
    let q : Fin (n + 1) → MvPolynomial (Fin n) ℝ := fun k => MvPolynomial.homogeneousComponent k.val p
    have hq : ∀ k : Fin (n + 1), ∃ c : ℝ,
      q k = c • esymm (Fin n) ℝ k := by
      intro k

      have : (q k).IsSymmetric := by sorry
      have : (q k) ∈ restrictDegree (Fin n) ℝ 1 := by sorry

      -- (homogeneousComponent n p).support = {c ∈ p.support | c.degree = n}
      have : (q k).totalDegree = k := by sorry

      -- The k degree homogeneous component of p
      have hqk_expansion : q k = homogeneousComponent k p := by rfl
      rw[homogeneousComponent_apply] at hqk_expansion
      -- coeff_homogeneousComponent

      have hqcoeffs_all_eq :
        ∀ m ∈ {s ∈ p.support | s.degree = k.val},
          ∀ n ∈ {s ∈ p.support | s.degree = k.val},
            p.coeff m = p.coeff n := by

        sorry


      /- Choose an arbitrary coefficient in q. -/
      let c : ℝ := if h : {m ∈ p.support | m.degree = k.val}.Nonempty then p.coeff h.choose else 0

      /- Let's show every monomial in q has the same coefficient c -/
      have hc : ∀ m ∈ {m ∈ p.support | m.degree = k.val}, p.coeff m = c := by
        intro m hm
        unfold c

        /- We discuss the two cases depending on whether S is empty or not -/
        split

        /- Assume S is not empty -/
        case isTrue hS_nempty =>
          apply hqcoeffs_all_eq m hm hS_nempty.choose hS_nempty.choose_spec

        /- Assume S is empty; this is a contradiction since p has degree d + 1 -/
        case isFalse hS_empty => grind

      refine ⟨c, ?_⟩

      rw[hqk_expansion]

      have : ∑ d ∈ {m ∈ p.support | m.degree = k.val}, (monomial d) (p.coeff d) =
      ∑ d ∈ {m ∈ p.support | m.degree = k.val}, (monomial d) c := by sorry
      -- rw[this]

      -- Factor out c
      have : ∑ d ∈ {m ∈ p.support | m.degree = k.val}, (monomial d) (p.coeff d) =
      c • ∑ d ∈ {m ∈ p.support | m.degree = k.val}, ∏ a, MvPolynomial.X a ^ d a := by sorry

      rw[this]

      replace this : ∑ d ∈ {m ∈ p.support | m.degree = k.val},
                ∏ a, MvPolynomial.X a ^ d a
                    = esymm (Fin n) ℝ k.val := by sorry

      rw[this]


    choose a ha using hq
    refine ⟨a, ?_⟩

    have : p = ∑k, q k := by sorry

    rw [this]

    -- Since both sums have summands that are equal when indexed at the same value, we get the claim
    apply Finset.sum_congr rfl
    intro x hx
    specialize ha x
    exact ha.symm

-- #check Finset.sum_congr


lemma b_spans' :
    ⊤ ≤ Submodule.span ℝ (Set.range (esymm_basis' (n := n))) := by


  rw [Submodule.top_le_span_range_iff_forall_exists_fun]


  intro p

  obtain ⟨p, hp ⟩ := p




  sorry




    sorry
#check Multiset.map
#check X
#check Multiset.map X

#check Finsupp.linearCombination
#check  Finsupp.linearCombination ℝ Subtype.val

-- example

--     : ∀ (p : MvPolynomial (Fin n) ℝ), p ∈ symm_mln_vector_space n → p ∈ Submodule.span ℝ (Set.range fun k ↦ esymm (Fin n) ℝ ↑k) :=
--   by

--   --

  -- Bind 'p.totaldegree' to the variable n
  example :
      ∀ (p : MvPolynomial (Fin n) ℝ),
        p ∈ symm_mln_vector_space n →
        p ∈ Submodule.span ℝ
          (Set.range fun k ↦ esymm (Fin n) ℝ ↑k) := by
    intro p hp
    generalize hd : p.totalDegree = d
    induction d generalizing p with
  | zero =>
    rw [Finsupp.mem_span_range_iff_exists_finsupp]

    /- Let the base case be that d = 0.
    We must show there is some constant a₀, so that p = a₀e₀, where e₀ is the 0th
    elementary symmetric polynomial in n variables, given by e₀ = 1. -/

    /- Take a₀ to be the sum of the coefficients of monomials whose total degree is
    0 (sum of the constants). -/
    let a : ℕ → ℝ := fun _ => ∑ m ∈ p.support with m.sum (fun _ e => e) = 0, p.coeff m
    refine ⟨Finsupp.single 0 (a 0), ?_⟩

    /- Let's prove p (x) = a₀ e₀ = a₀. -/
    simp only [Finsupp.sum_single_index, zero_smul, esymm_zero]
    rw [MvPolynomial.smul_eq_C_mul, mul_one]
    symm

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

    /- Let r(x) be the monomials of p with degree less than d + 1 and let q(x) be the monomials with degree exactly equal to d + 1 -/
    set r := ∑ m ∈ p.support with ∑ i ∈ m.support, m i < d + 1, (MvPolynomial.monomial m) (p.coeff m)
    set q := ∑ m ∈ p.support with ∑ i ∈ m.support, m i = d + 1, (MvPolynomial.monomial m) (p.coeff m)

    /- Let's prove p (x) = a₀ e₀ = a₀. -/
    -- have hrsymm : IsSymmetric r := by sorry
    -- have hrmln : r ∈ restrictDegree (Fin n) ℝ 1 := by sorry
    have hr_mem_symm_mln : r ∈ symm_mln_vector_space n := by sorry
    have hrtotdegd : r.totalDegree = d := by sorry

    /- By the induction assumption, there are a's such that r(x) can be expanded
    as a linear combination of elementary symmetric polynomials. -/


    specialize inductive_assumption r hr_mem_symm_mln hrtotdegd

    /- Let S be the set of monomials with total degree equal to d + 1;
    that is, S contains all the monomials of q. -/
    let S_qmon := p.support.filter (fun n => (∑ i ∈ n.support, n i) = d + 1)

    /- Observe that all coefficients in q are equal to each other. -/
    have hqcoeffs_all_eq : ∀ m ∈ S_qmon, ∀ n ∈ S_qmon, p.coeff m = p.coeff n := by sorry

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
    -- rw [esymm_eq_sum_subtype (Fin n) ℝ (d + 1)]
    rw [MvPolynomial.C_mul']
    unfold q

    have : ∑ m ∈ S_qmon, (MvPolynomial.monomial m) (p.coeff m) =
           (∑ m ∈ S_qmon, MvPolynomial.monomial m c) := by sorry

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



@[simp]
-- This lemma was generated by ChatGPT, 6.3 Astra, one of the few places ChatGPT was used in the codebase.
lemma mem_span_esymm_basis_iff {n : ℕ} (x : symm_mln_vector_space n) :
    x ∈ Submodule.span ℝ (Set.range esymm_basis') ↔
    (x : MvPolynomial (Fin n) ℝ) ∈ Submodule.span ℝ
      (Set.range fun k : Fin (n + 1) ↦ esymm (Fin n) ℝ k) := by
  rw [← Submodule.apply_mem_span_image_iff_mem_span
        (symm_mln_vector_space n).injective_subtype,
      ← Set.range_comp] <;> rfl


@[simp]
-- Every symm_mln_vector is in the span of the basis.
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

@[simp] -- ChatGPT
lemma coe_esymm_basis' {n : ℕ} (k : Fin (n + 1)) :
    (esymm_basis' k : MvPolynomial (Fin n) ℝ) =
      esymm (Fin n) ℝ k := rfl


@[simp] -- ChatGPT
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
