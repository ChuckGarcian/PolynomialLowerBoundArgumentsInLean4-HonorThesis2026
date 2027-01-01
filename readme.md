## PromiseOr dependency graph

[![Lemma dependency graph](lemma_graph.png)](lemma_graph.png)

This graph shows the dependencies of the $\mathsf{PromiseOr}$ quantum query complexity lower bound. Directed edges depict when a lemma invokes another lemma. Thus, we can see that the proof of $\mathsf{PromiseOr}$ depends on two results: 1. Minsky-Papert symmetrization and 2. the Markov brothers' corollary. Green boxes depict the proof for the vector space of symmetric multilinear polynomials, which, in turn, feeds into the symmetric elementary polynomial expansion lemma (purple) necessary for Minsky-Papert (blue).

## Source Directory Contents

### 1. Quantum Query complexity lower bound proofs

1. **`theorem_promiseOr.lean`**: Promise OR has a lower bound quantum query complexity of $\frac{\sqrt{n}}{2}$
2. **`theorem_parity.lean`**

### 2. Polynomial Symmetrization

1. **`permutation.lean`**: Polynomial symmetrization by averaging over permutations.
2. **`symm_mln_submodule_defs.lean`**: Defines the vector space of multilinear symmetric polynomials as a submodule.
3. **`symm_mln_submodule_basis.lean`**: The elementary symmetric polynomials are a basis for the vector space of multilinear symmetric polynomials.
4. **`minsky_papert_symmetrization.lean`**: Minsky-Papert symmetrization (symmetric-multilinear-univariate correspondence). A symmetric multilinear polynomial has a well-defined corresponding univariate polynomial.

### 3. Approximation theory

1. **`markov_brothers_corollary.lean`**: Assuming the Markov brothers' inequality as an axiom, this file proves a more general corollary of the Markov brothers' inequality that says if a polynomial is bounded in a box when evaluated on integer inputs, then the degree is lower bounded in terms of the magnitude of its derivative.
2. **`alternating_sign_implies_roots.lean`**: A polynomial whose sign alternates has a lower bound on the number of roots.

