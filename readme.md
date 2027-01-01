## Description -- What this project does

Following [Beals et al. (2001)](https://arxiv.org/abs/quant-ph/9802049), this project formalizes a proof of a lower bound on the quantum query complexity of the $\mathsf{PromiseOR}$ function using the polynomial method.

Namely, the formalization proves that any multivariate polynomial in the vector space of symmetric multilinear polynomials that approximately represents $\mathsf{PromiseOR}$ has a degree lower bound of $\frac{\sqrt{n}}{2}$. Following Beals et al., the query complexity lower bound is then $\frac{\sqrt{n}}{4}$.

The proof is in [theorem_promiseOr.lean](PromiseOR/LowerBoundProofs/theorem_promiseOr.lean), and the other primary contributions are as follows:

1. Defines multilinear-symmetric polynomials as a vector space.
2. Proves that elementary symmetric polynomials are a basis.
3. Proves Minsky-Papert's symmetric-to-univariate reduction lemma.
4. Using [Markov brothers' inequality](https://en.wikipedia.org/wiki/Markov_brothers%27_inequality) as an axiom, a more general case of Markov brothers' inequality is proved in PromiseOR/Approximation/markov_brothers_corollary.lean.

More contributions:

1. Symmetrization by averaging over permutations is formalized ([here](PromiseOR/Symmetrization/permutation.lean)); however, it is not used in the main proof, as I assume the input polynomial is already symmetric, multilinear, and approximates $\mathsf{PromiseOR}$ (see below for the theorem statement).

   Future work could (will) be to write the connective tissue between this and the vector space of symmetric polynomials to obtain a full, self-contained proof assuming nothing but the approximating polynomial for $\mathsf{PromiseOR}$.

2. A quantum query complexity lower bound proof for $\mathsf{Parity}$ is also formalized, although recent changes to the codebase leave it in an unfinished state.

To see a more detailed breakdown of files, see the [directory section below](#source-directory-contents).


### Theorem statement

The theorem statement and proof are located in [PromiseOR/LowerBoundProofs/theorem_promiseOr.lean](PromiseOR/LowerBoundProofs/theorem_promiseOr.lean), and the statement is:

```lean
theorem main_promise_or_lower_bound
  /- Given -/
  {n : ℕ}
  {P : MvPolynomial (Fin n) ℝ}

  /- Assumptions -/
  (hn : 1 ≤ n)
  (hp : P ∈ symm_mln_vector_space n)
  (hp_approx : mvapproximates_promise_or P) :

  /- Conclusion -/
  √n/2 ≤ P.totalDegree := by
```

### How to verify the proof

One can run [leanchecker](https://github.com/leanprover/lean4export/blob/master/README.md) using the provided 'PromiseOR.ndjson' to verify the proof of $\mathsf{PromiseOR}$ without having to execute the entire codebase. The static proof, as an 'ndjson' file, contains the full proof that Lean can run locally.

From the project directory, decompress `PromiseOR.ndjson.gz`, then run:

```
lake env leanchecker --from-export PromiseOR.ndjson
```

#### Checksum Verification

The above checks the static 'PromiseOR.ndjson' proof; however, to fully verify the integrity of the proof, one can run the following commands to generate 'PromiseOR.ndjson' independently.

```
lake env leanexport PromiseOR.LowerBoundProofs.theorem_promiseOr \
    -- main_promise_or_lower_bound > PromiseOR.ndjson
lake env leanchecker --from-export PromiseOR.ndjson
```

From there, check the proof with my checksum 'PromiseOR.sha256':

```
sha256sum --check PromiseOR.sha256
```

Equivalently, run 'verify.sh'. Upon execution of this script, you should see something like:

```
Build completed successfully (2287 jobs).
PromiseOR.ndjson: OK
Lean default kernel accepts the solution
Proof successfully reproduced and verified.bash verify.sh
```

## PromiseOR dependency graph

[![Lemma dependency graph](lemma_graph.png)](lemma_graph.png)

This graph shows the dependencies of the $\mathsf{PromiseOR}$ quantum query complexity lower bound. Directed edges depict when a lemma invokes another lemma. Thus, we can see that the proof of $\mathsf{PromiseOR}$ depends on two results: (1) Minsky-Papert univariate reduction technique/lemma and (2) the Markov brothers' corollary. Green boxes depict the proof for the vector space of symmetric multilinear polynomials, which, in turn, feeds into the symmetric elementary polynomial expansion lemma (purple) necessary for Minsky-Papert reduction (blue).

## Source Directory Contents

### 1. Quantum query complexity lower bound proofs

1. **`theorem_promiseOr.lean`**: Promise OR has a lower bound on quantum query complexity of $\frac{\sqrt{n}}{4}$.
2. **`theorem_parity.lean`**

### 2. Polynomial Symmetrization

1. **`permutation.lean`**: Polynomial symmetrization by averaging over permutations.
2. **`symm_mln_submodule_defs.lean`**: Defines the vector space of multilinear symmetric polynomials as a submodule.
3. **`symm_mln_submodule_basis.lean`**: The elementary symmetric polynomials are a basis for the vector space of multilinear symmetric polynomials.
4. **`minsky_papert_symmetrization.lean`**: Minsky-Papert symmetrization (symmetric-multilinear-univariate correspondence). A symmetric multilinear polynomial has a well-defined corresponding univariate polynomial.

### 3. Approximation theory

1. **`markov_brothers_corollary.lean`**: Assuming Markov brothers' inequality as an axiom, this file proves a more general corollary of Markov brothers' inequality that says if a polynomial is bounded in a box when evaluated on integer inputs, then its degree is bounded below in terms of the magnitude of its derivative.
2. **`alternating_sign_implies_roots.lean`**: A polynomial whose sign alternates has a lower bound on the number of roots.
