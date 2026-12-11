---
title: "Formalizing Polynomial Lower Bound Arguments in Lean 4"
author: "Chuck Garcia"
aspectratio: 169
fontsize: 10pt
mainfont: DejaVu Sans
monofont: DejaVu Sans Mono
---

## Research question

\framesubtitle{MOTIVATION}

Highest of levels: I am interested in formalizing quantum query algorithm lower bound arguments in lean4.

More grangular:

1. How can Polynomial degree lower bounds be formalized in Lean 4?

2. Then Applying this idea to quantum query complexity, wherein we can use polynomials to represent the output probability distribution of a *quantum query algorithm*.

## What this presentation will do.

1. First I will quickly review query complexity and polynomial representation/method
2. I will then spend the rest of the presentation covering my $\mathsf {promise-Or}$ formalization in lean4. I will do so by stating mathmatical statements informally and then showing the coresponding lean4 formalization of the same statement.

## Quick spiel on query algorithms

\framesubtitle{MOTIVATION: What is an query algorithm?}

1. Query algorithms are how a quantum computer carries out a Boolean function like $OR$, $AND$, $XOR$. It turns out in some cases, quantum computers can compute Boolean functions faster than a classical machine.

#### Please turn toward the white board for the quick visualization (1)

## But how much faster?

\framesubtitle{MOTIVATION: But how much faster?}

1. To answer the question as to how much faster, we will need a tool that makes things easier to study. Enter Beals!!

2. Beals et al. (2001): The measurement distribution of a query algorithm can be described by a polynomial, say $p$.

3. Measurement after a query algorithm is what we hope is the output of the boolean function we are trying to compute. The polynomial is the probability that we did that succesfully.

## The polynomial degree - query complexity correspondence

\framesubtitle{MOTIVATION: But how much faster?}

1. It turns out the runtime complexity, (realy called query complexity), is related to the degree of $p$ in the following way:

> A T-query quantum algorithm has an acceptance probability polynomial of degree at most 2T. $\deg(p)\leq 2T$

## The polynomial method: Approximating polynomials

\framesubtitle{MOTIVATION: The essential mechanics}

1. Let $f$ be a Boolean function, like parity (XOR) or the OR Boolean function.

2. Let $p$ be the acceptance probability polynomial of the query algorithm that implements $f$.

3. The expected behavior is that polynomial $p$ on input $x\in \{0,1\}^n$ outputs something that is "basically indistinguishable" from Boolean function $f$.

4. In particular, we will say it is "basically indistinguishable" if $|f(x) - p(x)| \leq 1/3$ for all $x \in \{0,1\}^n$.

## Connection to lean and my place in the world

\framesubtitle{MOTIVATION: Why lean?}

1. Polynomials are nice objects to work with and very easy (comparatively speaking) to formalize statements about.

2. So if a query algorithm has a well-defined representing polynomial, the task of formalizing a lower bound on its query complexity is much easier.

3. Therefore, I am motivated to do so in lean4.

## The rest of this presentation

The rest of this presentation I will go over a query complexity lower bound argument in lean4. In particular, any query algorithm intending implement $\mathsf{promiseOR}$ on $n$ input bits, must take atleast $\frac{\sqrt{n}}{2}$.

## Promise-OR: Definition

\framesubtitle{PROMISE-OR: Definition}

#### At this moment, please turn the white board (2).

## Promise-OR: Lean4 version

\framesubtitle{PROMISE-OR: Definition}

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

## The approximating polynomial

\framesubtitle{PROMISE-OR: Approximate polynomial}

Any query algorithm intending to implement $\mathsf {promiseOr}$ must have approximating polynomial that does the following

#### Please turn to white board. (3)

## The approximating polynomial

\framesubtitle{PROMISE-OR: Approximate polynomial: lean4}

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

**Question**: The above code seems very heavy, and as a programmer, I tend to prefer things that are lightweight. Can we have a more lightweight representation of the $\mathsf{promiseOr}$ approximating polynomial?

## Minsky and papert and their symmetrization trick

**Minsky-Papert:**

1. If an approximating multi-variable polynomial represents a symmetric Boolean function (e.g., $\mathsf{AND}$, $\mathsf{MAJORITY}$, etc.), then there is a single-variable polynomial that also represents the symmetric Boolean function. 

2. *Moreover, the single variable polynomial* has degree no more than the multi-variable polynomial.

## Symmetrization of promise or, lean version

#### Please turn to white board. (4)

## Symmetrization of promise or, lean version

```lean
structure uapproximates_promise_or {n : ℕ}
    (q : Polynomial ℝ) : Prop where  
  -- If x is a bit string and x ∈ dom (f), then
  approx : ∀ x : Fin n → ℝ,
    (∀ i, (x i = 0 ∨ x i = 1)) ∧ (hammingNorm x = 0 ∨ hammingNorm x = 1) →
    |Polynomial.eval (∑ i, x i) q - promise x| ≤ (1 / 3 : ℝ)

  -- q is always a bounded polynomial
  bounded : ∀ x : Fin n → ℝ,
    (∀ i, (x i = 0 ∨ x i = 1)) → 0 ≤ Polynomial.eval (∑ i, x i) q ∧ Polynomial.eval (∑ i, x i) q ≤ 1

```

## Summary of the picture so far

#### Please, once again, turn to white board. (5)

Therefore,

**GOAL:** Show $\deg(q)\geq \frac{\sqrt{n}}{2}$


# Markov Brothers Inequality

## markov brothers statement

![](images/markov_brothers_statement.png)

# Markov Inequality Corollary

## markov cor statement

![](images/markov_cor_statement.png)

## markov cor key1

![](images/markov_cor_key1.png)

## markov cor key2

![](images/markov_cor_key2.png)

# bounded_function_has_bounded_range

## bounded range statement

![](images/bounded_range_statement.png)

## bounded range key1

![](images/bounded_range_key1.png)

## bounded range key2

![](images/bounded_range_key2.png)

## bounded range key3

![](images/bounded_range_key3.png)

# max_abs_deriv_ge_secant_slopes

## secant ge statement

![](images/secant_ge_statement.png)

## secant ge key1

![](images/secant_ge_key1.png)

## secant ge key2

![](images/secant_ge_key2.png)

# main_promise_or_lower_bound

## promise main statement

![](images/promise_main_statement.png)

## promise main key1

![](images/promise_main_key1.png)

## promise main key2

![](images/promise_main_key2.png)

## promise main key3

![](images/promise_main_key3.png)

## promise main key4

![](images/promise_main_key4.png)
