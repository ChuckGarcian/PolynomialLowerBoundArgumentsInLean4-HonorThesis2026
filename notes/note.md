## Basis

Suppose we have a vector space and a set of vectors; furthermore, suppose we have a proof that such a set of vectors is both linear independenet and spanning, then we can get a basis object by calling 'basis_mk'

**Example:**[basis_mk](https://leanprover-community.github.io/mathematics_in_lean/C10_Linear_Algebra.html#bases:~:text=noncomputable%20example%20(b%20%3A%20%CE%B9%20%E2%86%92%20V)%20(b_indep%20%3A%20LinearIndependent%20K%20b)%0A%20%20%20%20(b_spans%20%3A%20%E2%88%80%20v%2C%20v%20%E2%88%88%20Submodule.span%20K%20(Set.range%20b))%20%3A%20Basis%20%CE%B9%20K%20V%20%3A%3D%0A%20%20Basis.mk%20b_indep%20(fun%20v%20_%20%E2%86%A6%20b_spans%20v))