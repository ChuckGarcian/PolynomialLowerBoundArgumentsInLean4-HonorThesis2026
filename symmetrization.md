## Symmetrization

**Definition: Symmetric elementary polynomials in variables.**

----------------------------------------------------

This first lemma, titled [lemmma esymm_eval_eq_choose] in 'multlinear_symmetric.lean', states that any elemtnary symmetric polynomial in $n$ vairables, equals can be

**Lemma 1: Characterization on symmetric multivariate polynomials evaluated at a boolean value.** Let $e_k \in \mathbb R[x_1, x_2, \ldots, x_n]$ be the $k$th symmetric polynomial in $n$ variables, then for any $(r_1 ,r_2, \ldots, r_n) \in \{0,1\}^n$

$$
\begin{align}
e_k(x)\rvert_{x=(r_1 ,r_2, \ldots, r_n)} =\binom{r_1 +r_2+\ldots+r_n}k{}
\end{align}
$$

<!-- From the above it can be then concluded that the polynomials $f_k(x) = \sum_{i1<i2<\ldots <k} x_{i1}\ldots x_{in}$ and $g_k(x)=\binom{x_1+\ldots x_n}{k}$ where $f_k$ is the kth symmetric elementary polynomial.  -->
<!-- $e_k (x_1,\ldots,x_n) = \sum_{i1<i2<\ldots <k} x_{i1}\ldots x_{in}$. -->

**Proof:** By definition of elementary symmetric we get 

$$
\begin{align}
e_k(x) &=\sum_{\substack{S\subseteq\{0,1,\ldots, n\}\\ \#S=k},}\space\prod_{i \in S}x_i
\end{align}
$$

Where $\#S$ denotes the cardinality of $S\subseteq \{0,1,\ldots, n\}$. Now, define the set $W \subseteq \{0,1,\ldots, n\}$ where integer $i \in \{0,1,\ldots, n\}$ also satisfies $i \in W$ if and only if $x_i = 1$. 

Then we can rewrite (2) in the following way

$$
\begin{align}
\sum_{\substack{S \subseteq \{0,1,\ldots,n\} \\ \#S = k}} \prod_{i \in S} r_i
= \sum_{\substack{S \subseteq W \\ \#S = k}} \prod_{i \in S} r_i
\;+\; \sum_{\substack{S \subseteq \{0,1,\ldots,n\},\ S \not\subseteq W \\ \#S = k}} \prod_{i \in S} r_i
\end{align}
$$

That is, we can write it as a sum of two terms where the first contains summands with no zeros and the second term contains summands with only zeros.

Therefore,

$$
\begin{align}
\sum_{\substack{S \subseteq \{0,1,\ldots,n\} \\ \#S = k}} \prod_{i \in S} r_i
= \sum_{\substack{S \subseteq W \\ \#S = k}} 1
\;+\; \sum_{\substack{S \subseteq \{0,1,\ldots,n\},\ S \not\subseteq W \\ \#S = k}}0
\end{align}
$$

At the same time $\# \{S\subseteq W\colon \# S=k\}=\binom{\#W}{k}=\sum_{\substack{S \subseteq W \\ \#S = k}} 1$

This gives the claim. $\blacksquare$.


----------------------------------------------------

[esymm_exists_univariate], Evaluated at boolean string x of length n is equal to Com(|x|, k), where |x| is the hamming weight of x.

**Lemma 2: Every symmetric polynomial has a univariate counterpart.** Let $e_k\in \mathbb R[x_1,\ldots, x_n]$ be the $k$th symmetric polynomial in $n$ variables. There exists polynomial $q_k \in \mathbb R[x]$ satisfying

1. $q (x_1 + x_2 +\ldots+ x_n) = e_k (x_1, x_2, \ldots, x_n)$ for any $(x_1,x_2, \ldots, x_n)\in \{0,1\}^n$
  2. $\deg (q_k) ≤ \deg (e_k)$

--------------------------------------------------------------------------------

[mlSym_sum_expansion]

The following result shows that any Multlinear-symmetric can be expanded: If $p$ is a multlinear symmetric polynomial, then there are $\{a_k\}_k$ such that $p$ can be written linear combination of symmetric polynomials.

**Lemma 3: Symmetric Multivariate polynomials as.** 

--------------------------------------------------------------------------------

We now have the tools to prove a theorem that will let us take the polynomial reprsentive of a  symmetric boolean function and turn it into a single variable polynomial: Any symmetric, multlinear polynomial $p$ can be written as a univariate polynomial whose deg is no more then $p$.

[mlsym_exists_univariate]

**Theorem: Symmetric-Multiinear-univariate corespondence.** Assume $p \in \mathbb R[x_1, x_2, \ldots, x_n]$ is a symmetric, multlinear polynomial. Then there is $q \in [x]$ such that $\deg(q)\leq \deg (p)$ and for any $n$ bit string, $(x_1,x_2, \ldots, x_n)\in \{0,1\}^n$, satisfies

$$
\begin{align}
q (x_1 + x_2 +\ldots + x_n) = p (x_1, x_2, \ldots, x_n)
\end{align}
$$

**Proof:** Observe, since $p$ is multilinaer and symmetric, by lemma 3, we get $\{a_1, \ldots, a_n\}$ such that

$$
\begin{align}
p(x_1, \ldots, x_n) &= \sum_{k=1}^n a_k e_k(x_1, \ldots, x_n)
\end{align}
$$

Where $e_k$ is the $k$th symmetric polynomial in $n$ variables.

At the same time, by lemma $2$,  for each $k=1,\ldots, n$, $e_k(r_1 ,r_2, \ldots, r_n) = f_k(r_1+r_2+\ldots + r_n)$ for any $r_i \in \{0,1\}$,and  $f_k (x)=\binom{x}{k}$ and where $\deg(f_k)\leq \deg (e_k)$.

Thence, subsitute this in back in our expression in (3) to obtain

$$
\begin{align}
p(x_1,\ldots, x_n) &= \sum_{k=1}^n a_k e_k(x_1, \ldots, x_n)\\
&= \sum_{k=1}^n a_k f_k(x_1 + \ldots + x_n)
\end{align}
$$

Put $q(t) = \sum_{k=1}^n a_k f_k(t)$, then by (4), it is clear that 

$$
\begin{align}
p(x_1, \ldots, x_n) = \left . q(t)\right |_{t= x_1 + \ldots + x_n}
\end{align}
$$
Now, let's prove each $\deg (q)\leq \deg(p)$. By lemma 2, we have that $\deg(f_k) \leq \deg (e_k)$. So, we also must that $\deg(q)\leq \deg(p)$. This gives the claim. $\blacksquare$.
