## Multilinear-Symmetric Polynomials

### Definitions

**Definition: Symmetric multivariate polynomial:**

[TODO: state the definition]

**Definition: Multilinearity**

[TODO: state the definition]

Show excerpt:
  <!-- *lean4 version:*, we define multilinear in lean four 'MvPolynomial.restrictDegree (Fin n) ℝ 1' -->

**Definition: Restricted degree**

Restricted degree is a submodule (a subspace) of polynomials whose degree is at most 1.

We sample the following definition from [Keith Conrad](https://kconrad.math.uconn.edu/blurbs/galoistheory/symmfunction.pdf), and it will be the definition used in this paper; then we state the lean4 Mathlib equivalent.

In lean4, we will contend with two definitions of elementary symmetric polynomials. The first is elementary symmetric polynomials as functions.

[TODO: state the second lean4 definition]

**Definition: kth elementary symmetric function in n variables.**

\begin{align}
s_k = \sum_{1\leq i_1< \dots <i_k \leq n} x_{i_1} \ldots x_{i_k}
\end{align}




**Definition: Power set of size k.** Let the power set of cardinality $k$ of a set $S = \{1, \ldots, n\}$ be the set of all subsets of $S$ of size $k$: $P_k(n) = \{ b \subseteq [n] : |b| = k \}$.

[TODO: fill in or remove the empty display below]

$$
$$

**Definition: kth elementary symmetric polynomial**

[TODO: state the definition, using $P_k(n)$]

## Vector space of multilinear symmetric polynomials

Our implementation defines the set of multilinear symmetric polynomials as a vector space and then proves that the set of elementary symmetric polynomials is
a basis for it. From this we can conclude that any polynomial [TODO: finish this sentence]; one can also view this as a consequence of the fundamental theorem of elementary symmetric polynomials.


A proof of this is also given by [Gopalan, Section 2.2, Proposition 2.12, page [TODO: page number]](https://sites.cc.gatech.edu/people/home/parik/RESEARCH/thesis.pdf).

[TODO: state the proposition being proved below]

**Proof:**
Let $p \in \mathbb R[x]$. Let $e_1, \ldots, e_n$ be a basis for the vector space of polynomials. $p$ can be expressed as the sum of monomials $e_i$ over the range $\{0,1, \ldots, \deg (p)\}$:

$p=\sum_{i=0}^{\deg(p)} a_i e_i$, where $a_i$ is the $i$th coefficient of the monomial $e_i$.

By Lemma [x] [TODO: lemma reference], the set of symmetric and multilinear polynomials in $n$ variables forms a vector space of dimension $n$ [TODO: check, $n+1$ if $e_0$ is included]. Thus, since $p$ is symmetric and multilinear, $p(x)$ can be expanded as

$$p(x) = \sum_{k=1}^{n} a_k e_k$$

for some real coefficients $a_1,a_2, \ldots, a_n$. However, since $p(x)=$ [TODO: finish the proof]




## Multilinear monomial expansion

**Lemma: Multilinearity expansion.** Any multilinear polynomial $p$ can be written as a linear combination of monomials that are also multilinear. In particular, let $\deg (p)=n$, and put $M_S(x) = \prod_{i\in S} x_i$; then

$$
p(x) =
\sum_{k=0}^{n} \;
\sum_{\substack{S\subseteq\{0,1,\ldots n\}\\ \#S=k}} \;
c_SM_S(x)
$$

Or equivalently,

$$
p(x) =
\sum_{\substack{S\subseteq\{0,1,\ldots n\}}} c_S M_S(x)
$$

The first admits the following interpretation: in the inner summation, take the sum of all monomials with total degree exactly $k$ that are multilinear; then, in the outer summation, take the sum as $k$ ranges from zero to the degree of $p$.

**Proof:** We will prove this by induction on the degree $n$.

*Base case:* [TODO: write the base case]

*Inductive case:* Assume that any multilinear polynomial with $\deg(p)=n-1$ can be expressed as (-1) [TODO: equation reference]. Let's show that this is also true for $\deg(p)=n$.

Then consider all monomials with total degree $d$. Let's show that each such monomial necessarily has variables with degree no more than one.

Assume otherwise, [TODO: finish the proof]

### Multivariate polynomial representation in lean4

First we briefly recall how multivariate polynomials are represented in lean4.

In lean4, multivariate polynomials are determined/characterized by exactly two parameters: their monomials and corresponding coefficients. In particular, for this paper we will have the following two definitions:

**Definition: Monomial.** Let $p \in \mathbb R[x_1, \ldots, x_n]$ be a polynomial in $n$ variables. A monomial in lean4 is given by an ordered tuple $s=(s_0,s_1,\ldots, s_n)$, where the entries satisfy $s_i \in \mathbb Z^+$ and determine the exponents of the monomial. [TODO: check indexing, $s_0$ or $s_1$ first]

**Remark:** Technically, the exponent vector is a function in lean4 $s\colon\mathbb Z^+\rightarrow \mathbb Z^+$ that takes in an index and a [TODO: finish this sentence].


**Definition: Coefficient.** Coefficients are the sequence $\{c_i\}$, where elements are indexed by a monomial exponent vector $s$.


**Definition: Support of a multivariate polynomial.** The support of a multivariate polynomial, denoted $\operatorname{supp} p$, is the set of monomial exponent vectors with non-zero coefficients. That is, for $p \in \mathbb R[x_1, \ldots, x_n]$,

$$
\begin{align}
\operatorname{supp}{(p)} = \{s\colon c_{s}\neq0\}
\end{align}
$$

Putting this together, we have the following characterization of a multivariate polynomial in lean four:

$$
p(x) = \sum_{s \in \operatorname{supp} (p)}c_s M_s(x), \quad M_s(x) = x_1^{s_1} x_2^{s_2}\dots x_n^{s_n}
$$

**Remark:** The representation of the polynomial $p$ given above is equal to 'MvPolynomial.as_sum', 'MvPolynomial.monomial_eq'.

**Definition: Degree of a multivariate polynomial.** The degree of a multivariate polynomial, also called *total degree*: take the sum of the degrees in each monomial; the max of this quantity is the degree of $p$. That is, for $p \in\mathbb R[x_1, \ldots, x_n]$,

$$
\deg (p)=\max \{s_1 + \ldots+ s_n\colon s\in \operatorname{supp} p\}
$$

$$
\operatorname{totDeg} (p)=\max \{\deg(m_s)\colon s\in \operatorname{supp} p\}
$$


## Symmetric monomials

We have just shown that a multilinear polynomial can be written in terms of monomials that are also multilinear. We now can show that the added condition that $p$ be symmetric forces the monomials to also be symmetric.

That is, a multilinear and symmetric polynomial $p$ must also be able to be written as a linear combination of monomials that are also multilinear and symmetric.

**Lemma:** [TODO: state the lemma and give the proof]

## Elementary symmetric basis decomposition


In this section, we contend with making a decomposition of multilinear symmetric polynomials into elementary symmetric polynomials [https://leanprover-community.github.io/mathlib4_docs/Mathlib/RingTheory/MvPolynomial/Symmetric/Defs.html#MvPolynomial.esymm]. One can see this as a special case of the fundamental theorem of symmetric polynomials; in particular, there are two ontological perspectives. First, one can see the expansion of a multilinear symmetric polynomial into a decomposition of elementary symmetric polynomials as being a special case of the fundamental theorem of symmetric polynomials: it's exactly what you get when you also add the condition of multilinearity.

On the other hand, there is a nice linear algebraic interpretation: the condition of multilinearity, along with symmetry, forces the set of all such polynomials in $n$ variables to be a vector space -- this is easy to see since any two symmetric polynomials added together are also symmetric, and since trivially any two multilinear polynomials added together still remain multilinear. From there, it is natural to see that the elementary polynomials arise manifestly as the basis for such a vector space.

In regard to Lean 4, we take the latter interpretation so as to simplify the proof and not call upon the fundamental theorem of symmetric polynomials [https://leanprover-community.github.io/mathlib4_docs/Mathlib/RingTheory/MvPolynomial/Symmetric/FundamentalTheorem.html#MvPolynomial.esymmAlgEquiv], which itself calls upon rather complicated algebraic theory.

In particular, this section will concentrate on proving a weaker statement than strictly the statement that the elementary polynomials are a basis: we need only show that any multilinear symmetric polynomial can simply be decomposed into a decomposition over elementary symmetric polynomials, but not necessarily a unique one.

[TODO: renumber lemmas, Lemmas 1-3 below reuse numbers from earlier sections]

**Lemma:** When $p \in \mathbb R[x_1, \ldots, x_n]$ is multilinear, a permutation on variable subscripts is tantamount to a permutation on exponents.

Let $\pi\in S_n$ be a permutation operator on $n$ elements. That is, $S_n$ is the set of bijective maps from $[n]$ to $[n]$.

$$
\begin{align}
p(x)&=\sum_{m \in \operatorname{supp}(p)}c_m \prod_{i=1}^nx^{m(i)}_{i}\\
\end{align}
$$

Where $m\in \{0,1\}^n$ is such that $m(i)$ is the exponent of the variable $x_i$.

Then, for any $\pi \in S_n$,

$$
\begin{align}
\sum_{m \in \operatorname{supp}(p)}c_m \prod_{i=1}^nx^{m (i)}_{\pi(i)}
=\sum_{m \in \operatorname{supp}(p)}c_m \prod_{i=1}^nx^{m(\pi^{-1}(i))}_{i}\\
\end{align}
$$

Or equivalently, let $\pi (i)= k$; then $i=\pi^{-1}(k)$:

$$
\begin{align}
\sum_{m \in \operatorname{supp}(p)}c_m \prod_{i=1}^nx^{m (i)}_{k}
=\sum_{m \in \operatorname{supp}(p)}c_m \prod_{i=1}^nx^{m(k)}_{i}\\
\end{align}
$$

[TODO: proof]

*Example:* $p(x,y,z)=xy -y$, [TODO: finish the example]

Remark: There is a nice balls-and-bins interpretation of the a priori lemma. In particular, any multivariate polynomial, not necessarily symmetric or multilinear, can be thought of as corresponding to a balls-and-bins model: take each monomial determined by the exponent vector $s = (s_1, \ldots, s_n)$; then there is an equivalent cells-and-balls model with $n$ cells and $d$ balls, wherein, when a finite number of numbered balls are chosen for placement into numbered cells, the description of such a scenario is equivalent regardless of whether it is done by describing the balls as a vector with indices the ball number and corresponding entries the cell it resides in, or, equivalently, as an occupancy vector $\vec r = (r_1, \ldots, r_n)$, where each entry $r_i$ is the exact number of balls placed inside cell number $i$.


**Lemma 1:** Two bit vectors $x, y \in \{0,1\}^n$ have the same count if and only if there exists a permutation $\pi \in S_n$ such that $\pi x = y$:

$$
\forall x, y \in \{0,1\}^n, \quad |x| = |y| \iff \exists\, \pi \in S_n : \pi x = y
$$

[TODO: proof]

**Lemma 2:** Let $p \in \mathbb R[x_1,\ldots, x_n]$. For any $\pi \in S_n$,

$$
\begin{align}
\sum_{m \in \operatorname{supp}(p)}c_m \prod_{i=1}^nx^{m(i)}_{\pi(i)}
=\sum_{m \in \operatorname{supp}(p)}c_m \prod_{i=1}^nx^{m(\pi^{-1}(i))}_{i}
\end{align}
$$

[TODO: proof]

**Lemma 3:**

Let $p$ be a symmetric, multilinear polynomial of total degree $d$ such that every monomial of $p$ has total degree $d$.

Finally, let $b \in P_k(n)$ and define $\operatorname{vec}(b) \in \{0,1\}^n$ to be a vector of $n$ elements such that $\operatorname{vec}(b)$ has the value 1 at position $i$ if $i$ is in $b$, and 0 otherwise. That is,

$$
\operatorname{vec}(b) = (b_1, \ldots, b_n), \qquad \langle \operatorname{vec}(b), i\rangle =
\begin{cases}
1 & \text{if } i \in b \\
0 & \text{otherwise}
\end{cases}
$$

There is a surjection between $P_d (n)$ and $\operatorname {supp} (p)$. That is, for every $b \in P_{d}(n)$, there is a $\vec s\in \operatorname{supp}(p)$ such that $\operatorname{vec}(b)=s$.

**Proof:** Assume otherwise. That is, assume there is a $b \in P_{d}(n)$ with $\operatorname{vec}(b)\neq s$ for any $s \in \operatorname{supp}(p)$.

Since $p$ has positive total degree, there is an $a \in \operatorname{supp}(p)$. Since $p$ is multilinear, we have that for any $a \in \operatorname{supp}(p)$, $a(i)\in \{0,1\}$, where $i=1,\ldots,n$. Moreover, since every monomial of $p$ has total degree $d$, $|a|=d$. Thus, by the previous statements, $\operatorname{supp}(p) \subseteq \operatorname{vec}(P_{d}(n))$.

Now, observe:

1. Since $\operatorname{supp}(p) \subseteq \operatorname{vec}(P_{d}(n))$, $|\operatorname{vec}(b)|=|a|$.

2. Since $|\operatorname{vec}(b)|=|a|$, by Lemma 1, there is a $\pi \in S_n$ such that $\operatorname{vec}(b)=\pi^{-1}a$.

3. Since $p$ is symmetric, for any $\pi \in S_n$, $p(x)=p(\pi x)$.

4. By Lemma 2, permuting the variables is equivalent to permuting the exponents. That is,

$$
\begin{align}
\prod_{i=1}^n x_{\pi(i)}^{a(i)}
&=\prod_{i=1}^n x_i^{a(\pi^{-1}(i))}\\
&=\prod_{i=1}^n x_i^{b_i}
\end{align}
$$

5. Thus, the permuted exponent vector has support $b$.

6. Since $p$ is symmetric, the permuted exponent vector is in $\operatorname{supp}(p)$.

This contradicts the assumption that there is no $a \in \operatorname{supp}(p)$ such that $\operatorname{vec}(b)=a$.


## Elementary symmetric decomposition by induction

[TODO: clean up the scratch notes below (the duplicated lines and "If it is not s")]

Let $q$ be the sum of all the monomials, and their coefficients, in $f$. Then let $r=f-q$.

Then, $r$ is either the zero polynomial, or it is not.

If it is not s
Let $q$ be the sum of all the monomials, and their coefficients, in $f$. Then let $r=f-q$.

Then, $r$ is either the zero polynomial, or it is not.

[TODO: state the claim being proved by induction]

*Base Case:* Assume $\deg(p)=0$. Let's prove there is $C_0 \in \mathbb R$ such that $p(x)=C_0 e_0(x)$, where $e_0$ is the first elementary symmetric polynomial in $n$ variables, given by $e_0=1$.

Observe that $p(x)$ can be expanded in the following way:

$$\begin{align}
p(x) &=\sum_{\substack{s \in \operatorname{supp} (p)\\ s_0+\ldots + s_n=0}}c_s + \sum_{\substack{s \in \operatorname{supp} (p)\\s_0+\ldots + s_n>0}}c_s M_s
\end{align}
$$

$$\begin{align}
p(x) &=
\sum_{\substack{\deg(m_s) =0}}c_s m_s +
\sum_{\substack{\deg(m_s)>0}}c_s M_s
\end{align}
$$


Where we use the fact that $M_s =1$ whenever $s_0+\ldots +s_n =0$. Choose $C_0$ to be the first summation; then put $r (x) = p(x) - C_0$. That is,

$$\begin{align}
r(x) &= p(x) - C_0 = \sum_{\substack{s \in \operatorname{supp} (p)\\s_0+\ldots + s_n>0}}c_s M_s
\end{align}
$$

It suffices to prove that $r(x)=0$ is the zero polynomial. Assume, by contradiction, that $r(x) \neq 0$.

Since $r(x)\neq 0$, we get that $\operatorname{supp} (r)\neq \emptyset$; this means that there is at least one monomial in the expansion of $r$ with non-zero coefficient. Moreover, for any $s \in \operatorname{supp} (r)$, $s_1 + \ldots + s_n >0$. Therefore, $0<\deg (r)$.

At the same time, since $C_0$ is a constant, we get that $\deg(r)=\deg(p - C_0)\leq \deg(p)$.

Putting these two together, we get $0<\deg(p)$, which contradicts the base case assumption that $\deg(p)=0$. This completes the base case.

*Inductive case:*
Let $p$ be a multivariate polynomial such that it is multilinear and symmetric. Then $p$ can be written as the sum of two terms: a summation over monomials of total degree smaller than $d$ and a second summation over monomials of total degree equal to $d$. That is,

$$
\begin{align}
p(x) = \sum_i c_im_i=\sum_{\deg(m_i)< d}c_i m_i + \sum _{\deg (m_i)=d}c_im_i
\end{align}
$$

Put $r(x)= \sum_{\deg(m_i)< d}c_i m_i$ and $q(x)=\sum _{\deg (m_i)=d}c_im_i$ to obtain
$$
\begin{align}
p(x) = r(x) + q(x), \deg(r) <d, \deg (q)=d
\end{align}
$$

Observe that it need only be shown that $r(x)$ is symmetric, since by definition $p(x)$ is multilinear and therefore each variable in each monomial has degree at most one.

Let's prove that $r(x)$ is symmetric. We need to show that $r(x)=r(\tau x)$ for any $\tau \in S_n$, where $S_n$ is the set of permutation operators on $n$ elements.

Assume for the sake of contradiction that there is a $\tau \in S_n$ such that $r(x)\neq r(\tau x)$ and thus $r(x)-r(\tau x)\neq 0$. Hence, $r(x)-r(\tau x) \in \mathbb R[x_1,\ldots, x_n]$ and is not the zero polynomial.

Since $r(x)-r(\tau x)\neq 0$ and since $\deg(r) < d, \deg(\tau) < d$ [TODO: check, should $\deg(\tau)$ be $\deg(r(\tau x))$?], we get that $\deg (r(x) - r(\tau x))< d$.

At the same time, since $p(x)$ is symmetric, $p(x)=p(\tau x)$ for any $\tau \in S_n$, which means that

$$
\begin{align}
p(x) - p(\tau x)= r(x) - r (\tau x)+ q(x) - q(\tau x)=0
\end{align}
$$

This means

$$
\begin{align}
r(x) - r (\tau x) = q(\tau x) - q(x)
\end{align}
$$

So, $\deg(r(x) - r (\tau x)) = \deg(q(\tau x) - q(x))$. However, this yields a contradiction since $\deg (r(x) - r(\tau x)) < d$ but, by assumption, $\deg(q(\tau x) - q(x))=d$.

Therefore, we conclude that $r(x)- r(\tau x)= 0$ for any $\tau \in S_n$ and thus $r(x)$ is symmetric.

Since $r(x)$ is both multilinear and symmetric and since $\deg(r)<d$, by the inductive hypothesis, we get $a_k$ such that $r(x) = \sum_{k = 0}^{d-1}a_k e_k$.

Substitute this back into [] [TODO: equation reference] to obtain

$$
\begin{align}
p(x) =  \sum_{k = 0}^{d-1}a_k e_k + q(x), \deg (q)=d
\end{align}
$$

It will suffice to show that $q(x) = ce_d$, i.e., that $q$ is a multiple of the $d$th elementary symmetric polynomial in $n$ variables.

Let's first show that the coefficients in the expansion

$$q(x)=\sum_{\deg(m_i)=d}c_im_i$$

satisfy $c_i=c_k$ for $0 \leq i < k \leq \binom{n}{d}$. Assume otherwise. Assume there exist $i$ and $k$ satisfying $0 \leq i < k \leq \binom{n}{d}$ such that $c_i\neq c_k$.

Observe that, since both $r(x)$ and $p(x)$ are symmetric polynomials, $r(x)-p(x)=q(x)$ [TODO: check sign, should be $p(x)-r(x)=q(x)$] is also symmetric. This means for any $\tau \in S_n$ we have

$$q(x)- q(\tau x)=0$$


Now, $\tau x$ must be a monomial in $q(x)$.


[then apply fact that p is mln so each monomial is itself symmetric and therefore c_i's are ;.].

[TODO: finish the argument that all $c_i$ are equal]

We have shown that


⊢ ∀ b ∈ powersetCard (d + 1) Finset.univ, ∃ a, ∃ (_ : a ∈ S_qmon), a.support = b

[TODO: write out in words what the Lean goal above shows]

Suppose $b \subseteq [n]$ with $\#b=k$. Define the indicator vector $\vec b= (i_{b_0}, i_{b_1}, \ldots, i_{b_n})$, where $i_{b_*}=1$ if $* \in b$. Then there is $\vec s \in \operatorname{supp} (p)$ such that $\vec s \neq \vec b$.

[TODO: finish the inductive case]

## Symmetrization

*Case 1:* Assume $\sum_{\deg(m_i)< d}c_i m_i=0$. Then,

$$p = \sum _{\deg (m_i)=d}c_im_i$$

Let's prove that $p = \sum_{k} esym$ [TODO: write out the sum]

In particular, it suffices to show that $c_i=c_k$ for $0 \leq i<$ [TODO: finish the range], since then, since $p$ is symmetric and each monomial is multilinear, it is manifestly the $d$th elementary symmetric polynomial.

Assume otherwise; that is, assume that there are $i<k$ for which $c_i \neq c_k$. [TODO: finish the proof]

*Case 2:* Assume that $\sum_{\deg(m_i)< d}c_i m_i>0$. Then, first off, it is clear that $\sum_{\deg(m_i)< d}c_i m_i$ is multilinear and symmetric, by a similar argument to the case of $q$ in Case 1. Therefore, applying the fact that $\deg (r) <d$ to the inductive hypothesis, we get that $q$ can be written as a linear combination of esymms. [TODO: check, should $q$ be $r$ here?]





## Expansion over elementary symmetric polynomials

[mlSym_sum_expansion]

The following result shows that any multilinear-symmetric polynomial can be expanded: if $p$ is a multilinear symmetric polynomial, then there are $\{a_k\}_k$ such that $p$ can be written as a linear combination of symmetric polynomials.

**Lemma 3: Symmetric multivariate polynomials as a linear combination over elementary symmetric polynomials.** Let $p\in \mathbb R[x_1,x_2,\ldots, x_n]$ be a symmetric polynomial of restricted degree 1. Then there exist $a_1, a_2,\ldots, a_d$ such that [TODO: finish the statement and give the proof]

## Overview: the counting identity

This first lemma, titled [lemma esymm_counting_identity] in 'multlinear_symmetric.lean', states that the polynomial function of any elementary symmetric polynomial in $n$ variables equals the binomial of the sum of the inputs of the polynomial choose $k$.

[TODO: check the file name 'multlinear_symmetric.lean']

## Counting identity

<!-- ~~~~Characterization on symmetric multivariate polynomials evaluated at a boolean value~~~~ -->

TODO: find a better way to express the sets below

**Lemma 1: Counting Identity.** Let $n$ be a positive integer. If $(r_1 ,r_2, \ldots, r_n) \in \{0,1\}^n$, then

\begin{align}
% e_k(x)\rvert_{x=(r_1 ,r_2, \ldots, r_n)} \\
\sum_{\substack{S\subseteq\{0,1,\ldots, n\}\\ \#S=k}}\space\prod_{i \in S}r_i =\binom{r_1 +r_2+\ldots+r_n}{k}
\end{align}

[The one below is the version I actually want to use]

\begin{align}
\sum_{1\leq i_1< \dots <i_k \leq n} r_{i_1} \cdots r_{i_k}=\binom{r_1 +r_2+\ldots+r_n}{k}
\end{align}


<!-- From the above it can be then concluded that the polynomials $f_k(x) = \sum_{i1<i2<\ldots <k} x_{i1}\ldots x_{in}$ and $g_k(x)=\binom{x_1+\ldots x_n}{k}$ where $f_k$ is the kth symmetric elementary polynomial.  -->
<!-- $e_k (x_1,\ldots,x_n) = \sum_{i1<i2<\ldots <k} x_{i1}\ldots x_{in}$. -->

Where $\#S$ denotes the cardinality of $S\subseteq \{0,1,\ldots, n\}$.

**Proof:** Define the set $W \subseteq \{0,1,\ldots, n\}$, where an integer $i \in \{0,1,\ldots, n\}$ satisfies $i \in W$ if and only if $x_i = 1$. [TODO: check, should $x_i$ be $r_i$?]
<!-- ~~~~By definition of elementary symmetric we get~~~~ -->

<!-- \begin{align}
e_k(x) &=\sum_{\substack{S\subseteq\{0,1,\ldots, n\}\\ \#S=k},}\space\prod_{i \in S}x_i
\end{align}-->

Then we can rewrite (2) [TODO: equation reference] in the following way:

\begin{align}
\sum_{\substack{S \subseteq \{0,1,\ldots,n\} \\ \#S = k}} \prod_{i \in S} r_i
= \sum_{\substack{S \subseteq W \\ \#S = k}} \prod_{i \in S} r_i
\;+\; \sum_{\substack{S \subseteq \{0,1,\ldots,n\},\ S \not\subseteq W \\ \#S = k}} \prod_{i \in S} r_i
\end{align}

That is, we can write it as a sum of two terms, where the first contains summands with no zeros and the second term contains summands with only zeros. [TODO: check, should this be "at least one zero"?]

Therefore,

\begin{align}
\sum_{\substack{S \subseteq \{0,1,\ldots,n\} \\ \#S = k}} \prod_{i \in S} r_i
= \sum_{\substack{S \subseteq W \\ \#S = k}} 1
\;+\; \sum_{\substack{S \subseteq \{0,1,\ldots,n\},\ S \not\subseteq W \\ \#S = k}}0
\end{align}

At the same time, $\# \{S\subseteq W\colon \# S=k\}=\binom{\#W}{k}=\sum_{\substack{S \subseteq W \\ \#S = k}} 1$.

This gives the claim. $\blacksquare$.

## Univariate counterpart of the elementary symmetric polynomials

[esymm_exists_univariate]: Evaluated at a boolean string $x$ of length $n$, it is equal to Com(|x|, k), where $|x|$ is the Hamming weight of $x$.

**Lemma 2: The $k$th multivariable polynomial has a univariate counterpart.** Let $e_k\in \mathbb R[x_1,\ldots, x_n]$ be the $k$th symmetric polynomial in $n$ variables. Let $q_k \in \mathbb R[x]$, $q_k(x)=\binom{x}{k}$. Then $\deg (q_k)\leq \deg (e_k)$ and, for any $(r_1, r_2, \ldots, r_n)\in \{0,1\}^n$,

\begin{align}
q_k (r_1 + r_2 +\ldots + r_n) = e_k (r_1, r_2, \ldots, r_n)
\end{align}

**Proof:** First let's show that $\deg(q_k)\leq \deg(e_k)$.

Observe that the total degree of $e_k$ is $k$ [TODO: either prove this or in the definition of kth symmetric polynomial, show it is true]. At the same time,

$$
\binom{x}{k} = (x)(x-1)(\ldots) (x-k+1)\frac{1}{k!}
$$

Each factor contains an $x$ in the product. There are $k$ such factors; therefore, the degree of $\binom{x}{k}$ is at most $k$.

Therefore, we conclude that $\deg(q_k)\leq k=\deg(e_k)$.

Now, let's prove that $q_k (r_1 + r_2 +\ldots + r_n) = e_k (r_1, r_2, \ldots, r_n)$ for any $(r_1, r_2, \ldots, r_n)\in \{0,1\}^n$. By Lemma 1, this is true.

This completes the proof. $\blacksquare$

[Remark: 1213rmk1] We remark that an alternative proof might be given by showing equality between $e_k$ and $q_k$ in the quotient ring modulo the polynomial ideal $x_1^2-x_1, \ldots, x_n^2-x_n$. In particular, if one can show that

$$
\binom{x_1+\ldots + x_n}{k}\equiv e_k(x_1, \ldots,x_n) \pmod {x_1^2-x_1, \ldots, x_n^2-x_n}
$$

Then, what follows manifestly from this is the evaluation equality as in Lemma 2, and then one can also somehow show the deg lower bound by lower bounding $\deg{\binom{x}{k}}\leq \deg{\binom{x_1 + \ldots + x_n}{k}}$. [TODO: work out how the degree bound follows]

## Main theorem: symmetric-multilinear-univariate correspondence

We now have the tools to prove a theorem that will let us take the polynomial representative of a symmetric boolean function and turn it into a single-variable polynomial: any symmetric, multilinear polynomial $p$ can be written as a univariate polynomial whose degree is no more than that of $p$.

[mlsym_exists_univariate]

**Theorem: Symmetric-multilinear-univariate correspondence.** Assume $p \in \mathbb R[x_1, x_2, \ldots, x_n]$ is a symmetric, multilinear polynomial. Then there is $q \in \mathbb R[x]$ such that $\deg(q)\leq \deg (p)$ and any $n$-bit string $(x_1,x_2, \ldots, x_n)\in \{0,1\}^n$ satisfies

\begin{align}
q (x_1 + x_2 +\ldots + x_n) = p (x_1, x_2, \ldots, x_n)
\end{align}

**Proof:** Observe that, since $p$ is multilinear and symmetric, by Lemma 3 we get constant coefficients $a_1, \ldots, a_n$ such that

\begin{align}
p(x_1, \ldots, x_n) &= \sum_{k=1}^n a_k e_k(x_1, \ldots, x_n)
\end{align}

Where $e_k$ is the $k$th symmetric polynomial in $n$ variables.

At the same time, by Lemma $2$, for each $k=1,\ldots, n$, we have that for any $r_i \in \{0,1\}$,

\begin{align}
e_k(r_1 ,r_2, \ldots, r_n) = q_k(r_1+r_2+\ldots + r_n)
\end{align}

Where $q_k \in \mathbb R[x], \; q_k(x)=\binom{x}{k}$ and satisfies $\deg(q_k)\leq \deg (e_k)$.

Thence, substitute this back into our expression in (-1) [TODO: equation reference] to obtain

\begin{align}
p(x_1,\ldots, x_n) &= \sum_{k=1}^n a_k e_k(x_1, \ldots, x_n)\\
&= \sum_{k=1}^n a_k q_k(x_1 + \ldots + x_n)
\end{align}

Put $q(t) = \sum_{k=1}^n a_k q_k(t)$; then, by (-2) [TODO: equation reference], it is clear that

\begin{align}
p(x_1, \ldots, x_n) = \left . q(t)\right |_{t= x_1 + \ldots + x_n}
\end{align}
Now, let's prove that $\deg (q)\leq \deg(p)$. By Lemma 2, we have that $\deg(q_k) \leq \deg (e_k)$. So, we must also have that $\deg(q)\leq \deg(p)$. This gives the claim. $\blacksquare$.


## Open questions

**Question: [1213q1]**

1. What kind of object is the set of polynomials that are symmetric? What kind of object is that? That is, let $S=\{f \in F[x_1,\ldots, x_n]\colon \operatorname{isSymm}f\}$ be the set of polynomials with $n$ variables; then is $S$ a ring, ideal, etc.?

2. Would we say that the set of elementary polynomials generates such a set $S$ as in 1?

3. Can the previous two points be understood as a consequence of the fundamental theorem of symmetric polynomials?

**Answer:**

1. It is a subring.

2. The subring $S$ is generated by $\{\}$ [TODO: fill in the generators]

3. [TODO: answer]

## References and useful links

**Remark: useful links about subrings and elementary symm polynomials.**
1. [Smith: Lecture summary discussing subrings and generators of subrings and their connection to quotient rings](https://sites.lsa.umich.edu/kesmith/wp-content/uploads/sites/1309/2024/06/513DailyUpdate.pdf#page=16)

2. [Smith: this worksheet is also helpful](https://sites.lsa.umich.edu/kesmith/wp-content/uploads/sites/1309/2024/07/ImprovedMoreRings2018-ANSWERS.pdf?utm_source=chatgpt.com)

3. [this lecture note proves the elementary symmetric theorem, by Keith Conrad](https://kconrad.math.uconn.edu/blurbs/galoistheory/symmfunction.pdf)

4. [this note is also helpful](https://people.reed.edu/~jerry/332/20sympoly.pdf)