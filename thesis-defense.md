---
title: "Formalizing Polynomial Lower Bound Arguments in Lean 4"
author: "Chuck Garcia  |  Honors thesis defense"
date: "The University of Texas at Austin  •  December 9, 2026"
aspectratio: 169
fontsize: 10pt
mainfont: DejaVu Sans
monofont: DejaVu Sans Mono
---

## Research question

\framesubtitle{MOTIVATION}

- How can polynomial degree lower bounds be formalized in Lean 4?

- The polynomial method relates quantum query complexity to approximation by polynomials.

- The two target arguments: Parity and Promise-OR.

## The polynomial method

\framesubtitle{MOTIVATION}

- A T-query quantum algorithm has an acceptance probability polynomial of degree at most 2T.

- A lower bound on the degree of an approximating polynomial therefore gives a query lower bound.

- The formalization here concerns the polynomial arguments.

$$
\operatorname{degree}(p) \leq 2T
$$

## What Lean verifies

\framesubtitle{FORMAL VERIFICATION}

- Definitions specify the objects and approximation conditions.

- Theorem statements specify assumptions and conclusions.

- Proof terms are checked against those statements.

- An axiom or sorry marks a dependency that is not established by a proof in this file.

## Symmetrization

\framesubtitle{MINSKY-PAPERT}

- Start with a symmetric multilinear polynomial P in n variables.

- On Boolean inputs, the value depends only on Hamming weight.

- Obtain a univariate polynomial q without increasing degree.

$$
P(x) = q(\sum_i x_i), \qquad \deg(q) \leq \deg(P)
$$

## Using the symmetrization lemma

\framesubtitle{MINSKY-PAPERT}

\scriptsize

```lean
obtain ⟨q, hq⟩ := mlsym_exists_univariate n P hsym hml
have hqdeg : q.natDegree ≤ P.totalDegree := by
  let fz := fun x : Fin n => (0 : ℝ)
  have t1 : ∀ i : Fin n, fz i = 0 ∨ fz i = 1 := by
    intro i
    left
    rfl
  exact (hq fz t1).right
```

\normalsize

## Parity lower bound

\framesubtitle{PARITY}

- Parity alternates between 0 and 1 as Hamming weight increases.

- An approximating q is below 1/2 at even weights and above 1/2 at odd weights.

- Thus q − 1/2 has a root between every pair of consecutive integers.

$$
\deg(P) \geq \deg(q) \geq n
$$

## Alternating signs force roots

\framesubtitle{PARITY}

- Apply continuity on each interval between consecutive integer weights.

- The n open intervals are disjoint, so their roots are distinct.

- A nonzero polynomial with n distinct roots has degree at least n.

$$
q(k)-1/2 \text{ and } q(k+1)-1/2 \text{ have opposite signs}
$$

## Promise-OR: the target

\framesubtitle{PROMISE-OR}

- The promise restricts the inputs to Hamming weights 0 and 1.

- The polynomial must approximate the function there and remain bounded on Boolean inputs.

- Unlike parity, two prescribed values do not directly force many roots.

$$
\deg(P) \geq \sqrt{n}/2
$$

## The promise function

\framesubtitle{PROMISE-OR}

\scriptsize

```lean
noncomputable def promise {n : ℕ} (x : Fin n → ℝ) : ℝ :=
  if hammingNorm x = 0 then
    0
  else if hammingNorm x = 1 then
    1
  else
    -1
```

\normalsize

The value −1 is a sentinel outside the promised domain.

## Approximation assumptions

\framesubtitle{PROMISE-OR}

\scriptsize

```lean
structure mvapproximates_promise_or {n : ℕ}
    (p : MvPolynomial (Fin n) ℝ) : Prop where
  approx : ∀ x : Fin n → ℝ,
    (∀ i, (x i = 0 ∨ x i = 1)) ∧
    (hammingNorm x = 0 ∨ hammingNorm x = 1) →
    |MvPolynomial.eval x p - promise x| ≤ (1 / 3 : ℝ)
  bounded : ∀ x : Fin n → ℝ,
    MvPolynomial.eval x p ≤ 1 ∧ 0 ≤ MvPolynomial.eval x p
```

\normalsize

As written, the multivariate bounded field quantifies over all real inputs.

## Markov brothers’ inequality

\framesubtitle{MARKOV COROLLARY}

- A polynomial confined to a rectangular box cannot have arbitrarily large derivative relative to its degree.

- For a nondegenerate interval and range, the inequality bounds the magnitude of the derivative.

- The Markov statement is an axiom in the supplied formalization.

$$
|p\prime(x)| \leq d^2 \frac{y_1-y_0}{x_1-x_0}
$$

## Markov inequality in Lean

\framesubtitle{MARKOV COROLLARY}

![](assets/slide-13.png){ width=95% height=70% }

## From discrete bounds to a continuous interval

\framesubtitle{MARKOV COROLLARY}

- Assume f(k) lies in [0,1] for k = 0, …, n.

- Let M be the maximum magnitude of the derivative on [0,n].

- Every point is within 1/2 of an integer, so the mean value theorem controls the deviation.

$$
-M/2 \leq f(x) \leq 1+M/2
$$

## Definitions and nearest-integer lemma

\framesubtitle{MARKOV COROLLARY}

![](assets/slide-15.png){ width=95% height=70% }

## Floor and case split

\framesubtitle{MARKOV COROLLARY}

![](assets/slide-16.png){ width=95% height=70% }

## Controlling secant slopes

\framesubtitle{MARKOV COROLLARY}

- Fix w in [0,n] that is not an integer.

- Apply the mean value theorem between w and an integer j.

- The slope equals the derivative at some interior point, so its magnitude is at most M.

$$
M \geq \left|\frac{f(j)-f(w)}{j-w}\right|
$$

## Secant slope bound in Lean

\framesubtitle{MARKOV COROLLARY}

![](assets/slide-18.png){ width=95% height=70% }

## Mean value theorem application

\framesubtitle{MARKOV COROLLARY}

![](assets/slide-19.png){ width=95% height=70% }

## Proof by contraposition

\framesubtitle{MARKOV COROLLARY}

- Suppose f(w) lies outside [−β, 1 + β].

- Choose an integer j at distance at most 1/2 from w.

- Then |f(j) − f(w)| > β, so the secant slope magnitude exceeds 2β.

$$
M>2\beta
$$

## Bounded range theorem in Lean

\framesubtitle{MARKOV COROLLARY}

![](assets/slide-21.png){ width=95% height=70% }

## Lower bound on a secant

\framesubtitle{MARKOV COROLLARY}

![](assets/slide-22.png){ width=95% height=70% }

## Deriving the corollary

\framesubtitle{MARKOV COROLLARY}

- The continuous range has width 1 + M.

- The domain has width n.

- Apply Markov’s inequality at a point attaining the maximum derivative magnitude.

$$
\deg(p) \geq \sqrt{\frac{nM}{1+M}}
$$

## Corollary statement in Lean

\framesubtitle{MARKOV COROLLARY}

![](assets/slide-24.png){ width=95% height=70% }

## Applying the Markov axiom

\framesubtitle{MARKOV COROLLARY}

![](assets/slide-25.png){ width=95% height=70% }

## Final Promise-OR theorem

\framesubtitle{PROMISE-OR}

\scriptsize

```lean
theorem main_promise_or_lower_bound
  (n : ℕ)
  (P : MvPolynomial (Fin n) ℝ)
  (hn : 1 ≤ n)
  (hsym : MvPolynomial.IsSymmetric P)
  (hml : P ∈ MvPolynomial.restrictDegree (Fin n) ℝ 1)
  (hp : mvapproximates_promise_or P) :
  √n/2 ≤ P.totalDegree := by
```

\normalsize

## Transferring approximation to q

\framesubtitle{PROMISE-OR}

\scriptsize

```lean
have hqapprox : uapproximates_promise_or (n := n) q := by
  constructor
  · intro x hx
    rw [(hq x hx.left).left]
    exact hp.approx x hx
  · intro x hx
    rw [(hq x hx).left]
    have hb := hp.bounded x
    exact ⟨hb.right, hb.left⟩
```

\normalsize

## A lower bound on the derivative

\framesubtitle{PROMISE-OR}

- Approximation gives q(0) ≤ 1/3 and q(1) ≥ 2/3.

- The mean value theorem gives α in (0,1) with q′(α) = q(1) − q(0).

- The maximum magnitude M is therefore at least 1/3.

$$
M \geq q\prime(\alpha) \geq 1/3
$$

## Endpoint estimates in the supplied draft

\framesubtitle{PROMISE-OR}

\scriptsize

```lean
have hq_lower : Polynomial.eval 1 q ≥ 2/3 := by sorry

simp only [sub_zero, div_one] at hα

have hq_bound : Polynomial.eval 1 q - Polynomial.eval 0 q ≥ 1/3 := by sorry -- Use a transitive statement here
```

\normalsize

Draft excerpt: these sorry placeholders remain in the supplied version.

## Combining the inequalities

\framesubtitle{PROMISE-OR}

- Use M ≥ 1/3 and monotonicity of M/(1+M) for M ≥ 0.

- The Markov corollary gives the desired lower bound for q.

- Symmetrization transfers the bound to P.

$$
\sqrt{n}/2 \leq \sqrt{\frac{nM}{1+M}} \leq \deg(q) \leq \deg(P)
$$

## Final transitivity step

\framesubtitle{PROMISE-OR}

\scriptsize

```lean
calc
  √↑n / 2 ≤ √(↑n * Polynomial.eval c (Polynomial.derivative q) / (1 + (Polynomial.eval c (Polynomial.derivative q))) := by exact main
  _ ≤ ↑q.natDegree := by exact q_deg_lower_bound_mkv
  _ ≤ P.totalDegree := by norm_cast
```

\normalsize

Draft excerpt uses the maximum signed derivative; the preceding mathematical argument uses its magnitude.

## Contributions and limitations

\framesubtitle{CONCLUSION}

- Reusable formal statements for polynomial approximation and symmetrization.

- Formal proof components for nearest integers, secant slopes and continuous range bounds.

- The supplied Markov statement is axiomatic; the Promise-OR draft contains three sorry placeholders.

- Next steps: align the corollary interface and boundedness assumptions, and verify the final dependency chain.

## Questions

\framesubtitle{DISCUSSION}

- Polynomial lower bounds

- Formalization design

- Proof dependencies and remaining work

