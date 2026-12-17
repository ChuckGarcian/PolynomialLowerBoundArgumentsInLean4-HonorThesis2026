## Multilinear-Symmetric Polynomials

**Definition: Symmetric multi-variate polynomial:**

**Definition: Multi-linearirty**

Show excertp:
  <!-- *lean4 version:*, we define mult-linear in lean four 'MvPolynomial.restrictDegree (Fin n) ℝ 1' -->

**Definition: Restricted degree**

Restricted degree is a submodule, (a subspace) of polynomials whose degree is at most 1

The following definiton we sample from [kenith conrad](https://kconrad.math.uconn.edu/blurbs/galoistheory/symmfunction.pdf) and will be the definition used in this paper, then we state the lean4 mathlib equivelant.

In lean4, we wll content with two definitions of symmetric elementary polynomials. The first is symmetric elementary polynomials as functions.

**Definition: kth elementary symmetric function in n variables.** 

\begin{align}
s_k = \sum_{1\leq i_1< \dots <i_k \leq n} x_{i_1} \ldots x_{i_k}
\end{align}




**Definition: Power set of size k.** Let the power set of cardinality $k$ of a set $S = \{1, \ldots, n\}$ be the set of all subsets of $S$ of size $k$: $P_k(n) = \{ b \subseteq [n] : |b| = k \}$. 

$$
$$

**Definition: kth elementary symmetric polynomial** 

----------------------------------------------------

This first lemma, titled [lemmma esymm_counting_identity] in 'multlinear_symmetric.lean', states that the polynomial function of any elemtnary symmetric polynomial in $n$ vairables, equals the binomial of the sum of the inputs of the polynomial choose k.

--------------------------------------------------------------------------------

## Vector space of multlinear symmetric polynomials

Our implementation defines the set of multi-linear symmetric polynomials as a vector space and then proves that the set of elementary symmetric polynomials is 
a basis for it. From this we can conclude that any polynomial; one can also view this as a consequence of the fundamental theorem of elementary symmetric polynomials.  
 
 
a proof of this is also given by [Gopalan, section 2.2, proposition 2.12, page](https://sites.cc.gatech.edu/people/home/parik/RESEARCH/thesis.pdf).

**Proof:**
Let $p \in \mathbb R[x]$. Let $e_1, \ldots, e_n$ be a basis for the vector space of polynomials. $p$ can be expressed as the sum of monomials $e_i$ over the range $\{0,1, \ldots, \deg (p)\}$: 

$p=\sum_{k=0}^{\deg(p)} a_i e_i$, where $a_i$ is the ith coefficient of the monomial e_i

By lemma [x] the set of symmtric and multilinear polynomials in $n$ variables form a vector space of dimension $n$. Thus,  since $p$ is symmtric and multlinear, $p(x)$ can be expanded as

$$p(x) = \sum_{k=1}^{n} a_k e_k$$

for some real coefficients $a_1,a_2, \ldots, a_n$. However, since $p(x)=$




--------------------------------------------------------------------------------

<!-- ~~~~Characterization on symmetric multivariate polynomials evaluated at a boolean value~~~~ -->

TODO: find a better way to express the set's below

**Lemma 1: Counting Identity.** Let $n$ be a positive integer. If $(r_1 ,r_2, \ldots, r_n) \in \{0,1\}^n$, then

\begin{align}
% e_k(x)\rvert_{x=(r_1 ,r_2, \ldots, r_n)} \\
\sum_{\substack{S\subseteq\{0,1,\ldots, n\}\\ \#S=k},}\space\prod_{i \in S}r_i =\binom{r_1 +r_2+\ldots+r_n}k{}
\end{align}

[The one below is the version i actually want to use]

\begin{align}
\sum_{1\leq i_1< \dots <i_k \leq n} r_{i_1} \cdots r_{i_k}=\binom{r_1 +r_2+\ldots+r_n}k{}
\end{align}


<!-- From the above it can be then concluded that the polynomials $f_k(x) = \sum_{i1<i2<\ldots <k} x_{i1}\ldots x_{in}$ and $g_k(x)=\binom{x_1+\ldots x_n}{k}$ where $f_k$ is the kth symmetric elementary polynomial.  -->
<!-- $e_k (x_1,\ldots,x_n) = \sum_{i1<i2<\ldots <k} x_{i1}\ldots x_{in}$. -->

Where $\#S$ denotes the cardinality of $S\subseteq \{0,1,\ldots, n\}$.

**Proof:** Define the set $W \subseteq \{0,1,\ldots, n\}$ where integer $i \in \{0,1,\ldots, n\}$ also satisfies $i \in W$ if and only if $x_i = 1$.
<!-- ~~~~By definition of elementary symmetric we get~~~~ -->

<!-- \begin{align}
e_k(x) &=\sum_{\substack{S\subseteq\{0,1,\ldots, n\}\\ \#S=k},}\space\prod_{i \in S}x_i
\end{align}-->

Then we can rewrite (2) in the following way

\begin{align}
\sum_{\substack{S \subseteq \{0,1,\ldots,n\} \\ \#S = k}} \prod_{i \in S} r_i
= \sum_{\substack{S \subseteq W \\ \#S = k}} \prod_{i \in S} r_i
\;+\; \sum_{\substack{S \subseteq \{0,1,\ldots,n\},\ S \not\subseteq W \\ \#S = k}} \prod_{i \in S} r_i
\end{align}

That is, we can write it as a sum of two terms where the first contains summands with no zeros and the second term contains summands with only zeros.

Therefore,

\begin{align}
\sum_{\substack{S \subseteq \{0,1,\ldots,n\} \\ \#S = k}} \prod_{i \in S} r_i
= \sum_{\substack{S \subseteq W \\ \#S = k}} 1
\;+\; \sum_{\substack{S \subseteq \{0,1,\ldots,n\},\ S \not\subseteq W \\ \#S = k}}0
\end{align}

At the same time $\# \{S\subseteq W\colon \# S=k\}=\binom{\#W}{k}=\sum_{\substack{S \subseteq W \\ \#S = k}} 1$

This gives the claim. $\blacksquare$.

--------------------------------------------------------------------------------

**Lemma: Multlinearity expansion.** Any multlinear polynomial $p$ can written as a linear combination of monomials that are also multlinear. In particular, Let $\deg (p)=n$, and Put $M_S(x) = \prod_{i\in S} x_i$, then

$$
p(x) =
\sum_{k=0}^{n} \;
\sum_{\substack{S\subseteq\{0,1,\ldots n\}\\ \#S=k}} \;
c_SM_S(x)
$$

Or equivelently, 

$$
p(x) =
\sum_{\substack{S\subseteq\{0,1,\ldots n\}}} c_S M_s(x)
$$

The first This admits the folowing interpretation: In the inner summation, take the sum of all monomials with exactly $k$ total degree and that are multilinear, then, in the outer summation, take the sum as $k$ ranges from zero to the degree of $p$.

**Proof:** We will prove this by induction on the degree $n$.

*Inductive case:* Assume that any $\deg(p)=n-1$ multlinear polynomial can be expressed as (-1). Let's show that is also true for $\deg(p)=n$.

Then consider all monomials with total degree $d$. Let's show that each such monoial necessarly has variables with degree no more then one. 

Assume otherwise,

------------------------------------------------------------------------------

### Multivariate polynomial representation in lean4

First we briefly recall how multivariate polynomials are represented in lean4.

In lean4, multivariate polynomials are determined/characterized by exactly two parameters, their monomials and coresponding cofficients. In particular, for this paper we will have the following two definitions

**Definition: Monomial.** Let $p \in \mathbb R[x_1, \ldots, x_n]$ be a polynomial in $n$ variables. A monomial in lean4 is given by an ordered tuple $s=(s_0,s_1,\ldots, s_n)$ where the entries $s_i \in \mathbb Z^+$ and determine the exponents of the monoial

**remark:** Technically the exponent vector is a function in lean4 $s\colon\mathbb Z^+\rightarrow Z^+$ that takes in an index and a.


**Definition: Coefficient.** Coffecients is the sequence of $\{c_i\}$ where elements are indexed by a monomial exponent vector $s$.


**Definition: Support of a multivariate polynomial.** Support of a multivariate polynomial, denoted $\sup p$, is the set of monomial exponent vectors with non-zero coefficient. that is, for $p \in \mathbb R[x_1, \ldots, x_n]$

$$
\begin{align}
\sup{(p)} = \{s\colon c_{s}\neq0\}
\end{align}
$$

Putting this together we have the followign characterization of a multivairate polynomial in lean four

$$
p(x) = \sum_{s \in \sup (p)}c_m M_s(x), \quad M_s(x) = x_1^{s_1} x_2^{s_2}\dots x_n^{s_n}
$$

**Remark:** the repreesentation of the polynomial p given above is equal to 'MvPolynomial.as_sum', 'MvPolynomial.monomial_eq'. 

**Definition: Degree of a multivairate polynomial.** The degree of a multivariate polynomial, also called *total degree*, take the sum of the degrees in each monomial, the max of this quantity is the degree of $p$. That is, $p \in\mathbb R[x_1, \ldots, x_n]$

$$
\deg (p)=\max \{s_1 + \ldots+ s_n\colon s\in \sup p\}
$$

$$
\operatorname{totDeg} (p)=\max \{\deg(m_s)\colon s\in \sup p\}
$$


------------------------------------


Let $q$ be the sum of all the monomials, and their coefficients, in $f$. Then $let r=f-q$. 

Then, $r$ is either the zero polynomial, or it is not. 

If it is not s
Let $q$ be the sum of all the monomials, and their coefficients, in $f$. Then let $r=f-q$.

Then, $r$ is either the zero polynomial, or it is not.

*Base Case:* Assume $\deg(p)=0$. Let's prove theres $C_0 \in \mathbb R$ such that $p(x)=C_0 e_0(x)$ where $e_0$ is the first symmetric elementary polynomial in $n$ variables given by $e_0=1$.

Observe that $p(x)$ can be expanded in the following way

$$\begin{align}
p(x) &=\sum_{\substack{s \in \sup (p)\\ s_0+\ldots + s_n=0}}c_s + \sum_{\substack{s \in \sup (p)\\s_0+\ldots + s_n>0}}c_s M_s
\end{align}
$$

$$\begin{align}
p(x) &=
\sum_{\substack{\deg(m_s) =0}}c_s m_s + 
\sum_{\substack{\deg(m_s)>0}}c_s M_s
\end{align}
$$


Where we use the fact that $M_s =1$, whenever $s_0+\ldots +s_n =0$. Choose $C_0$ to be the first summation, then put $r (x) = p(x) - C_0$. That is

$$\begin{align}
r(x) &= p(x) - C_0 = \sum_{\substack{s \in \sup (p)\\s_0+\ldots + s_n>0}}c_m M_s
\end{align}
$$

It suffices to prove that $r(x)=0$ is the zero polynomial. Assume, by contradiction, that $r(x) \neq 0$.

Since $r(x)\neq 0$, we get that $\sup (r)\neq \empty$, this means that there is atleast one monomial in the expansion of $r$ with non-zerocoffiecient. Moreover, for any $s \in \sup (r)$, $s_1 + \ldots + c_n >0$. Therefore, $0<\deg (r)$.

At the same time, since $C_0$ is a constant, we get that $\deg(r)=\deg(p - C_0)\leq \deg(p)$.

Putting these two together, we get $0<\deg(p)$, which contradictions the base case assumption that $\deg(p)=0$. This completes the base case.

*Inductive case*
Let $p$ be a multivariate polynomial such that it is multilinear and symmetric. Then $p$ can be written as the sum of two terms: a summation over monomials of total degree smaller than $d$ and a second summation over monomialn with k hks of total degree equal to $d$. That is,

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

Assume for the sake of contradiction that there is a $\tau \in S_n$ such that $r(x)\neq r(\tau x)$ and thus $r(x)-r(\tau x)\neq 0$. Hence, $r(x)-r(\tau x) \in R[x_1,\ldots, x_n]$ and is not the zero polynomial.

Since $r(x)-r(\tau x)\neq 0$ and since $\deg(r) < d, \deg(\tau) < d$, we get that $\deg (r(x) - r(\tau x))< d$.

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

Since $r(x)$ is both multilinear and symmetric and since $\deg(r)<d$, by the inductive hypothesis, we get $a_i$ such that $r(x) = \sum_{k = 0}^{d-1}a_k e_k$.

Substitute this back into [] to obtain

$$
\begin{align}
p(x) =  \sum_{k = 0}^{d-1}a_k e_k + q(x), \deg (q)=d
\end{align}
$$

It will suffice to show that $q(x) = ce_d$, i.e., that $q$ is a multiple of the $d$th elementary symmetric polynomial in $n$ variables.

Let's first show that the coefficients in the expansion

$$q(x)=\sum_{\deg(m_i)=d}c_im_i$$

satisfy $c_i=c_k$ for $0 \leq i < k \leq \binom{n}{d}$. Assume otherwise. Assume there exist $i$ and $k$ satisfying $0 \leq i < k \leq \binom{n}{d}$ such that $c_i\neq c_k$.

Observe, since both $r(x)$ and $p(x)$ are symmetric polynomials, then $r(x)-p(x)=q(x)$ is also symmetric. This means for any $\tau \in S_n$ we have

$$q(x)- q(\tau x)=0$$


now, $\tau x$ must be a monomial in $q(x)$


[then apply fact that p is mln so each monomial is iteself symmetric and therefore c_i's are ;.].

We have shown that 


⊢ ∀ b ∈ powersetCard (d + 1) Finset.univ, ∃ a, ∃ (_ : a ∈ S_qmon), a.support = b

Suppose $b \subseteq [n]$, $\#b=k$, define the indicator vector  $\vec b= (i_{b_0}, i_{b_1}, \ldots, i_{b_n})$ where $i_{b_*}=1$  if $* \in b$, then there is $\vec s \in \sup (p)$ such that $\vec s \neq \vec b$.

------------------------------------------------------------------

## Symmetrization

Assume $\sum_{\deg(m_i)< d}c_i m_i=0$. Then, 

$$p = \sum _{deg (m_i)=d}c_im_i$$

Let's prove that $p = \sum_{k} esym$

In particular, it sufficies to show that $c_i=c_k$ for $0 \leq i<$, since then, since $p$ is symmetric and each monomial is multilinear, it is mantifestlty the $dth$ elementary symmetric polynomial

Assume otherwise.  that is assume that there are $i<k$ for which $c_i \neq c_k$. 

*case 2:* Assume that $\sum_{\deg(m_i)< d}c_i m_i>0$. Then,  first off, it is clear that $\sum_{\deg(m_i)< d}c_i m_i$ is multlinaer and symmetric, by simular argument as to the case of $q$ in case 1. Therefore, applying the fact that $\deg (r) <d$ to thei nductive hypothesis, we get q can be written as a linear combination of esymms.


-------




------------------------------------------------------------------------------

We have just shown a multlinear polynomial can be written in terms of monomials that are also multilinaear. We now can show we now can show that the added condition that $p$ be symmtric, force the monomials to also be symmetric. 

That is, a multlinear and symmetric polynoimal $p$ must also be able to be written as a linear combination of monomials that are also multilinear and symmetric.

**Lemma:** 

--------------------------------------------------------------------------------

[esymm_exists_univariate], Evaluated at boolean string x of length n is equal to Com(|x|, k), where |x| is the hamming weight of x.

**Lemma 2: The kth multi-variable polynomial has a univariate counterpart.** Let $e_k\in \mathbb R[x_1,\ldots, x_n]$ be the $k$th symmetric polynomial in $n$ variables. Let $q_k \in \mathbb R[x]$, $q_k(x)=\binom{x}{k}$. Then $\deg (q_k)\leq \deg (e_k)$ and for any $(r_1, r_2, \ldots, r_n)\in \{0,1\}^n$

\begin{align}
q (r_1 + r_2 +\ldots + r_n) = e_k (r_1, r_2, \ldots, r_n)
\end{align}

**Proof:** First let's show that $\deg(q_k)\leq \deg(e_k)$.

Observe that the total degree of $e_k$ is $k$ [either prove this or in the definition of kth symmetric polynomial, show it is true]. At the same time, 

$$
\binom{x}{k} = (x)(x-1)(\ldots) (x-k+1)\frac{1}{k!}
$$

Each factor contains an $x$ in the product. There are $k$ such factors, therefore the degree of $\binom{x}{k}$ is at most $k$.

Therefore, we conclude that $\deg(q_k)\leq k=\deg(e_k)$

Now, let's prove that $q (r_1 + r_2 +\ldots + r_n) = e_k (r_1, r_2, \ldots, r_n)$ for any $(r_1, r_2, \ldots, r_n)\in \{0,1\}^n$. By lemma 1, we this is true. 

This completes the proof. $\blacksquare$

[Remark: 1213rmk1] We remark that an alternative proof might be given by showing equality between $e_k$  and $q_k$ in the qioutient ring modulo the polynomial ideal $x_1^2-x_1, \ldots, x_n^2-x_1$. In particular, if one can show that 

$$
\binom{x_1+\ldots + x_n}{k}\equiv e_k(x_1, \ldots,x_n) \pmod {x_1^2-x_1, \ldots, x_n^2-x_1}
$$ 

Then, what follows manifestly from this is the evaluation equality as in lemma 2, and then also somehow one can then show the deg lower bound by lower bounding $\deg{\binom{x}{k}}\leq \deg{\binom{x_1 + \ldots + x_n}{k}}$.

--------------------------------------------------------------------------------

## Elementary symmetric basis decomposition


In this section we contend with making a decomposition of multilinear symmetric polynomials into elementary symmetric polynomials [https://leanprover-community.github.io/mathlib4_docs/Mathlib/RingTheory/MvPolynomial/Symmetric/Defs.html#MvPolynomial.esymm]. One can see this as a special case of the fundamental theorem of symmetric polynomials; in particular, there are two ontological perspectives: the expansion of a multilinear symmetric polynomial into a decomposition of elementary symmetric polynomials as being a special case of the fundamental theorem of symmetric polynomials: it's exactly what you get when you also add the condition of multilinearity.

On the other hand, there is a nice linear algebraic interpretation: the condition of multilinearity, along with symmetricity, forces the set of all such polynomials in n variables to be a vector space -- this is easy to see since any two symmetric polynomials added together are also symmetric, and since trivially any two multilinear polynomials added together still remain multilinear. From there, it is natural to see that the elementary polynomials arise manifestly as the basis for such a vector space.

In regard to Lean 4, we take the latter interpretation so as to simplify the proof and not call upon the fundamental theorem of symmetric polynomials [https://leanprover-community.github.io/mathlib4_docs/Mathlib/RingTheory/MvPolynomial/Symmetric/FundamentalTheorem.html#MvPolynomial.esymmAlgEquiv], which itself calls upon rather complicated algebraic theory.

In particular, this section will concentrate on proving a weaker statement than strictly the statement that the elementary polynomials are a basis: we need only show that any multilinear symmetric polynomial can simply be decomposed into a decomposition over elementary symmetric polynomials, but not necessarily a unique one.

**Lemma:** When $p \in \mathbb R[x_1, \ldots, x_n]$, is multilinear, a permutation on variable subscripts is tantamount to a permutation on exponents.

Let $\pi\in S_n$ be the permutation operator on $n$ elements. That is, $S_n$  is the set of bijective maps from $[n]$ to $[n]$.

$$
\begin{align}
p(x)&=\sum_{m \in \operatorname{supp}(p)}c_m \prod_{i=1}^nx^{m(i)}_{i}\\
\end{align}
$$

Where $m\in \{0,1\}^n$, such that $m(i)$ is the exponent of the variable $x_i$.

Then, for any $\pi \in S_n$,

$$
\begin{align}
\sum_{m \in \operatorname{supp}(p)}c_m \prod_{i=1}^nx^{m (i)}_{\pi(i)}
=\sum_{m \in \operatorname{supp}(p)}c_m \prod_{i=1}^nx^{m(\pi^{-1}(i))}_{i}\\
\end{align}
$$

Or equivelenlty, let $\pi (i)= k$, then $i=\pi^{-1}(k)$

$$
\begin{align}
\sum_{m \in \operatorname{supp}(p)}c_m \prod_{i=1}^nx^{m (i)}_{k}
=\sum_{m \in \operatorname{supp}(p)}c_m \prod_{i=1}^nx^{m(k)}_{i}\\
\end{align}
$$

*Example:* $p(x,y,z)=xy -y$, 

Remark: There is a nice balls and bins interpretation of the a priori lemma. In particular, any multivariate polynomial, not necessarily symmetric or multilinear, can be thought of as corresponding to a balls and bins model: take each monomial determined by the exponent vector $s = (s_1, \ldots, s_n)$; then there is an equivalent cells and balls model with $n$ cells and $d$ balls, wherein, when a finite number of numbered balls are chosen for placement into numbered cells, the description of such a scenario is equivalent regardless of whether it is done by describing the balls as a vector with indices the ball number and corresponding entries the cell it resides in, or equivalently, as an occupancy vector $\vec r = (r_1, \ldots, r_n)$, where each entry $r_i$ is the exact number of balls placed inside cell number $i$.


**Lemma 1** Two bit vectors $x, y \in \{0,1\}^n$ have the same count if and only if there exists a permutation $\pi \in S_n$ such that $\pi x = y$:

$$
\forall x, y \in \{0,1\}^n, \quad |x| = |y| \iff \exists\, \pi \in S_n : \pi x = y
$$


**Lemma 3:**

Let the power set of cardinality $k$ of a set $S = \{1, \ldots, n\}$ be the set of all subsets of $S$ of size $k$: $P_k(n) = \{ b \subseteq [n] : |b| = k \}$

Let $b \in P_k(n)$ and define $\operatorname{vec}(b) \in \{0,1\}^n$ of $n$ elements such that $\operatorname{vec}(b)$ has the value 1 at position $i$ if $i$ is in $b$, and 0 otherwise. That is ,

$$
\operatorname{vec}(b) = (b_1, \ldots, b_n), \qquad \langle \operatorname{vec}(b), i\rangle  =
\begin{cases}
1 & \text{if } i \in b \\
0 & \text{otherwise}
\end{cases}
$$

Let's prove that for any such $b \in P_k(n)$, there is $\vec s\in \operatorname{supp}(p)$ such that $\operatorname{vec}(b)=s$.

**Proof:** Assume otherwise. That is, assume there is $b \in P_d(n)$ with $\operatorname{vec}(b)\neq s$ for any $s \in \operatorname{supp} (p)$.

Since $p$ is multilinear, we have that for any $s \in \operatorname{Supp}(p)$, $s_i\in \{0,1\}$ and were $i=0,\ldots, n$

Moreover, since $p$ has total degree $d$, each $s\in \operatorname{Supp}(p)$, thus for every $s\in \operatorname{supp} (p)$, $|s|\leq d$, as otherwise $p$ would not have degree equal to $d$.

Thus, by the previus two statements, $\operatorname{Supp} (p) \subseteq \operatorname{vec}(P_d (p))$.

Assume , $\operatorname{vec}(P_d (p)) \not \subseteq \operatorname{Supp} (p)$ then 

Thenn that means there is $\vec b \in \operatorname{vec}(P_d (p))$ such that $\vec{a}\neq \vec b$ for any $\vec a \in \operatorname{Supp} p$.

1. Since  $\operatorname{Supp} (p) \subseteq \operatorname{vec}(P_d (p))$,, $|\vec{b}| = |a|$

2. Since $|\vec{b}| = |\vec{a}|$, by lemma 1, there is $\pi\in S_n$ such that $\vec b = \pi^{-1}\vec a$.

3. But, by lemma 2 that means that 

$$\prod_{i=1}^n x^{b_i}=\prod_{i=1}^n x_{a_i}$$

this gives the claim.

**Lemma 1:** Two bit vectors $x, y \in \{0,1\}^n$ have the same count if and only if there exists a permutation $\pi \in S_n$ such that $\pi x = y$:

$$
\forall x, y \in \{0,1\}^n, \quad |x| = |y| \iff \exists\, \pi \in S_n : \pi x = y
$$

**Lemma 2:** Let $p \in \mathbb R[x_1,\ldots, x_n]$. For any $\pi \in S_n$,

$$
\begin{align}
\sum_{m \in \operatorname{supp}(p)}c_m \prod_{i=1}^nx^{m(i)}_{\pi(i)}
=\sum_{m \in \operatorname{supp}(p)}c_m \prod_{i=1}^nx^{m(\pi^{-1}(i))}_{i}
\end{align}
$$

**Lemma 3:**

Let $p$ be a symmetric, multilinear polynomial of total degree $d$ such that every monomial of $p$ has total degree $d$.

Finally, Let $b \in P_k(n)$ and define $\operatorname{vec}(b) \in \{0,1\}^n$ to be a vector of $n$ elements such that $\operatorname{vec}(b)$ has the value 1 at position $i$ if $i$ is in $b$, and 0 otherwise. That is,

$$
\operatorname{vec}(b) = (b_1, \ldots, b_n), \qquad \langle \operatorname{vec}(b), i\rangle =
\begin{cases}
1 & \text{if } i \in b \\
0 & \text{otherwise}
\end{cases}
$$

There is a surjection between $P_d (n)$, and $\operatorname {supp} (p)$. That is, for every $b \in P_{d}(n)$, there is a $\vec s\in \operatorname{supp}(p)$ such that $\operatorname{vec}(b)=s$.

**Proof:** Assume otherwise. That is, assume there is a $b \in P_{d}(n)$ with $\operatorname{vec}(b)\neq s$ for any $s \in \operatorname{supp}(p)$.

Since $p$ has positive total degree, there is an $a \in \operatorname{supp}(p)$. Since $p$ is multilinear, we have that for any $a \in \operatorname{supp}(p)$, $a(i)\in \{0,1\}$, where $i=1,\ldots,n$. Moreover, since every monomial of $p$ has total degree $d$, $|a|=d$. Thus, by the previous statements, $\operatorname{supp}(p) \subseteq \operatorname{vec}(P_{d}(n))$.

Now, observe,

1. Since $\operatorname{supp}(p) \subseteq \operatorname{vec}(P_{d}(n))$, $|\operatorname{vec}(b)|=|a|$.

2. Since $|\operatorname{vec}(b)|=|a|$, by Lemma 1, there is a $\pi \in S_n$ such that $\operatorname{vec}(b)=\pi^{-1}a$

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

--------------------------------------------------------------------------------


--------------------------------------------------------------------------------

**Remark: usefull links abount subrings and elementary symm polynomials.**
1. [Smith: Lecture summary discussing subrings and generators of subrigns and their conenction to quiotient rings](https://sites.lsa.umich.edu/kesmith/wp-content/uploads/sites/1309/2024/06/513DailyUpdate.pdf#page=16)

2. [Smith: this worksheet is also helpfull](https://sites.lsa.umich.edu/kesmith/wp-content/uploads/sites/1309/2024/07/ImprovedMoreRings2018-ANSWERS.pdf?utm_source=chatgpt.com)

3. [this lecture note proves the elementary symmetric theorem, by Kenith Conrad](https://kconrad.math.uconn.edu/blurbs/galoistheory/symmfunction.pdf)

4. [this note is also helpfull](https://people.reed.edu/~jerry/332/20sympoly.pdf)

**Question: [1213q1]** 

1. What kind of object is the set of polynomials that are symmetric, what kind of object is that? That is, let $S=\{f \in F[x_1,\ldots, x_n]\colon \operatorname{isSymm}f\}$, be the set of polynomials with n variables, then is $S$ a ring, ideal ect? 

2. Would we say that the set of elementary polynomials generates such a as set $S$ in 1? 

3. Can the previus two points be understood as a consequence of the fundamental theorem of symmetric polynomials?

**Answer:**

1. It is a subring.

2. The subring $S$ is generated by $\{\}$

--------------------------------------------------------------------------------

[mlSym_sum_expansion]

The following result shows that any Multlinear-symmetric can be expanded: If $p$ is a multlinear symmetric polynomial, then there are $\{a_k\}_k$ such that $p$ can be written linear combination of symmetric polynomials.

**Lemma 3: Symmetric Multivariate polynomials as linear combination over elementary symetric polynomials.** Let $p\in \mathbb R[x_1,x_2,\ldots, x_n]$ be a symmetric polynomial of restricted degree 1. Then there exists $a_1, a_2,\ldots, a_d$ such that

--------------------------------------------------------------------------------

We now have the tools to prove a theorem that will let us take the polynomial reprsentive of a  symmetric boolean function and turn it into a single variable polynomial: Any symmetric, multlinear polynomial $p$ can be written as a univariate polynomial whose deg is no more then $p$.

[mlsym_exists_univariate]

**Theorem: Symmetric-Multiinear-univariate corespondence.** Assume $p \in \mathbb R[x_1, x_2, \ldots, x_n]$ is a symmetric, multlinear polynomial. Then there is $q \in [x]$ such that $\deg(q)\leq \deg (p)$ and for any $n$ bit string, $(x_1,x_2, \ldots, x_n)\in \{0,1\}^n$, satisfies

\begin{align}
q (x_1 + x_2 +\ldots + x_n) = p (x_1, x_2, \ldots, x_n)
\end{align}

**Proof:** Observe, since $p$ is multilinaer and symmetric, by lemma 3, we get constant coefficients $a_1, \ldots, a_n$ such that

\begin{align}
p(x_1, \ldots, x_n) &= \sum_{k=1}^n a_k e_k(x_1, \ldots, x_n)
\end{align}

Where $e_k$ is the $k$th symmetric polynomial in $n$ variables.

At the same time, by lemma $2$,  for each $k=1,\ldots, n$, we have that for any $r_i \in \{0,1\}$,

\begin{align}
e_k(r_1 ,r_2, \ldots, r_n) = q_k(r_1+r_2+\ldots + r_n)
\end{align}

Where $q_k \in \mathbb R[x], \; q_k(x)=\binom{x}{k}$ and statisfies $\deg(q_k)\leq \deg (e_k)$.

Thence, subsitute this in back in our expression in (-1) to obtain

\begin{align}
p(x_1,\ldots, x_n) &= \sum_{k=1}^n a_k e_k(x_1, \ldots, x_n)\\
&= \sum_{k=1}^n a_k q_k(x_1 + \ldots + x_n)
\end{align}

Put $q(t) = \sum_{k=1}^n a_k q_k(t)$, then by (-2), it is clear that 

\begin{align}
p(x_1, \ldots, x_n) = \left . q(t)\right |_{t= x_1 + \ldots + x_n}
\end{align}
Now, let's prove each $\deg (q)\leq \deg(p)$. By lemma 2, we have that $\deg(q_k) \leq \deg (e_k)$. So, we also must that $\deg(q)\leq \deg(p)$. This gives the claim. $\blacksquare$.



