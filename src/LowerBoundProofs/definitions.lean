import Mathlib.InformationTheory.Hamming
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.Topology.Continuous

import MyProject.src.Symmetrization.minsky_papert_symmetrization
import MyProject.src.Approximation.markov_brothers_corollary

/- ******** Promise OR ******** -/

section promiseOr

noncomputable def promise {n : ℕ} (x : Fin n → ℝ) : ℝ :=
  if hammingNorm x = 0 then
    0
  else if hammingNorm x = 1 then
    1
  else
    -1

/- A multivariate polynomial is said to exactly compute Promise-OR if it agrees
with Promise-OR on all bit strings in its domain. -/
structure mvexact_promise_or {n : ℕ}
    (p : MvPolynomial (Fin n) ℝ) : Prop where
  /- If x is a bit string and x ∈ dom (f), then-/
  exact : ∀ x : Fin n → ℝ,
    (∀ i, (x i = 0 ∨ x i = 1)) ∧ (hammingNorm x = 0 ∨ hammingNorm x = 1) →
    p.eval x = promise x

  /- p is always bounded on Boolean inputs -/
  bounded : ∀ x : Fin n → ℝ,
    (∀ i, x i = 0 ∨ x i = 1) →
    p.eval x ≤ 1 ∧ 0 ≤ p.eval x

/- A multivariate polynomial is said to approximate Promise-OR if it differs by no more than 1/3
on all bit strings in its domain. -/
structure mvapproximates_promise_or {n : ℕ}
    (p : MvPolynomial (Fin n) ℝ) : Prop where

  /- TODO: It might be better to have 'approx' be defined as a conditional function. -/
  approx : ∀ x : Fin n → ℝ,
    (∀ i, (x i = 0 ∨ x i = 1)) ∧ (hammingNorm x = 0 ∨ hammingNorm x = 1) →
    |p.eval x - promise x| ≤ (1 / 3 : ℝ)

  /-  When polynomial p is evalauted on any bitstring s, 0 ≤ p (s) ≤  1. -/
  bounded : ∀ x : Fin n → ℝ,
    (∀ i, x i = 0 ∨ x i = 1) → p.eval x ∈ Set.Icc 0 1 (α := ℝ)
  -- p.eval x ≤ 1 ∧ 0 ≤ p.eval x

/- A univariate polynomial is said to approximate Promise-OR if it differs by no more than 1/3
on all bit strings in its domain. -/
structure uapproximates_promise_or {n : ℕ}
    (q : Polynomial ℝ) : Prop where

  /- If x is 0 or 1, then out put something close to 0 or something close to 1.. -/
  approx : q.eval 0 ≤ 1/3 ∧ q.eval 1 ≥  2/3
  /- q is always bounded on Boolean inputs -/
  bounded : bounded q.eval n


end promiseOr


/- ******** Parity ******** -/

noncomputable section parity

/- Parity -/
def parity {n : ℕ} (x : Fin n → ℝ) : ℝ :=
  (((hammingNorm x) % 2 : ℕ) : ℝ)

/- A multivariate polynomial is said to approximate parity if it differs by no more than 1/3
on all bit strings.
-/
structure mvapproximates_parity {n : ℕ}
    (p : MvPolynomial (Fin n) ℝ) : Prop where
  approx : ∀ x : Fin n → ℝ,
    (∀ i, x i = 0 ∨ x i = 1) →
    |MvPolynomial.eval x p - parity x| ≤ (1 / 3 : ℝ)

variable (n : ℕ)

/- A univariate polynomial is said to approximate parity if it differs by no more than 1/3
on all bit strings.
-/
structure uapproximates_parity {n : ℕ}
    (q : Polynomial ℝ) : Prop where
  approx : ∀ x : Fin n → ℝ,
    (∀ i, x i = 0 ∨ x i = 1) →
    |Polynomial.eval (∑ i, x i) q - parity x| ≤ (1 / 3 : ℝ)

end parity
