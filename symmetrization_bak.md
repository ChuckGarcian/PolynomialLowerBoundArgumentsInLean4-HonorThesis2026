## Symmetrization

**Definition: Symmetric multi-variate polynomial:**

**Definition: Multi-linearirty**

Show excertp:
  *lean4 version:*, we define mult-linear in lean four 'MvPolynomial.restrictDegree (Fin n) ℝ 1'

**Definition: Restricted degree**

The following definiton we sample from [kenith conrad](https://kconrad.math.uconn.edu/blurbs/galoistheory/symmfunction.pdf) and will be the definition used in this paper, then we state the lean4 mathlib equivelant.

**Definition: kth elementary symmetric function in n variables.** 

$$
\begin{align}
s_k = \sum_{1\leq i_1< \dots <i_k \leq n} x_{i_1} \ldots x_{i_k}
\end{align}
$$

----------------------------------------------------

This first lemma, titled [lemmma esymm_counting_identity] in 'multlinear_symmetric.lean', states that the polynomial function of any elemtnary symmetric polynomial in $n$ vairables, equals the binomial of the sum of the inputs of the polynomial choose k.


~~Characterization on symmetric multivariate polynomials evaluated at a boolean value~~

TODO: find a better way to express the set's below

**Lemma 1: Counting Identity.** Let $n$ be a positive integer. If $(r_1 ,r_2, \ldots, r_n) \in \{0,1\}^n$, then

$$
\begin{align}
% e_k(x)\rvert_{x=(r_1 ,r_2, \ldots, r_n)} \\
\sum_{\substack{S\subseteq\{0,1,\ldots, n\}\\ \#S=k},}\space\prod_{i \in S}r_i =\binom{r_1 +r_2+\ldots+r_n}k{}
\end{align}
$$

[The one below is the version i actually want to use]

$$
\begin{align}
\sum_{1\leq i_1< \dots <i_k \leq n} r_{i_1} \cdots r_{i_k}=\binom{r_1 +r_2+\ldots+r_n}k{}
\end{align}
$$


<!-- From the above it can be then concluded that the polynomials $f_k(x) = \sum_{i1<i2<\ldots <k} x_{i1}\ldots x_{in}$ and $g_k(x)=\binom{x_1+\ldots x_n}{k}$ where $f_k$ is the kth symmetric elementary polynomial.  -->
<!-- $e_k (x_1,\ldots,x_n) = \sum_{i1<i2<\ldots <k} x_{i1}\ldots x_{in}$. -->

Where $\#S$ denotes the cardinality of $S\subseteq \{0,1,\ldots, n\}$.

**Proof:** ~~By definition of elementary symmetric we get~~

<!-- $$
\begin{align}
e_k(x) &=\sum_{\substack{S\subseteq\{0,1,\ldots, n\}\\ \#S=k},}\space\prod_{i \in S}x_i
\end{align}
$$ -->

Define the set $W \subseteq \{0,1,\ldots, n\}$ where integer $i \in \{0,1,\ldots, n\}$ also satisfies $i \in W$ if and only if $x_i = 1$. 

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

--------------------------------------------------------------------------------

[esymm_exists_univariate], Evaluated at boolean string x of length n is equal to Com(|x|, k), where |x| is the hamming weight of x.

**Lemma 2: The kth multi-variable polynomial has a univariate counterpart.** Let $e_k\in \mathbb R[x_1,\ldots, x_n]$ be the $k$th symmetric polynomial in $n$ variables. Let $q_k \in \mathbb R[x]$, $q_k(x)=\binom{x}{k}$. Then $\deg (q_k)\leq \deg (e_k)$ and for any $(r_1, r_2, \ldots, r_n)\in \{0,1\}^n$

$$
\begin{align}
q (r_1 + r_2 +\ldots + r_n) = e_k (r_1, r_2, \ldots, r_n)
\end{align}
$$  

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

$$
\begin{align}
q (x_1 + x_2 +\ldots + x_n) = p (x_1, x_2, \ldots, x_n)
\end{align}
$$

**Proof:** Observe, since $p$ is multilinaer and symmetric, by lemma 3, we get constant coefficients $a_1, \ldots, a_n$ such that

$$
\begin{align}
p(x_1, \ldots, x_n) &= \sum_{k=1}^n a_k e_k(x_1, \ldots, x_n)
\end{align}
$$

Where $e_k$ is the $k$th symmetric polynomial in $n$ variables.

At the same time, by lemma $2$,  for each $k=1,\ldots, n$, we have that for any $r_i \in \{0,1\}$,

$$
\begin{align}
e_k(r_1 ,r_2, \ldots, r_n) = q_k(r_1+r_2+\ldots + r_n)
\end{align}
$$

Where $q_k \in \mathbb R[x], \; q_k(x)=\binom{x}{k}$ and statisfies $\deg(q_k)\leq \deg (e_k)$.

Thence, subsitute this in back in our expression in (-1) to obtain

$$
\begin{align}
p(x_1,\ldots, x_n) &= \sum_{k=1}^n a_k e_k(x_1, \ldots, x_n)\\
&= \sum_{k=1}^n a_k q_k(x_1 + \ldots + x_n)
\end{align}
$$

Put $q(t) = \sum_{k=1}^n a_k q_k(t)$, then by (-2), it is clear that 

$$
\begin{align}
p(x_1, \ldots, x_n) = \left . q(t)\right |_{t= x_1 + \ldots + x_n}
\end{align}
$$
Now, let's prove each $\deg (q)\leq \deg(p)$. By lemma 2, we have that $\deg(q_k) \leq \deg (e_k)$. So, we also must that $\deg(q)\leq \deg(p)$. This gives the claim. $\blacksquare$.
