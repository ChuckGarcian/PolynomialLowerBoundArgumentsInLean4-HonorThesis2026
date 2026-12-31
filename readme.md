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

## Symmetrization dependency graph

[![Lemma dependency graph](project_pretty.png)](project_pretty.pdf)

This graph shows the dependencies of the Minsky-Papert symmetrization lemma and the basis result for the vector space of symmetric multilinear polynomials.p