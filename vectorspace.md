
- Connection/generalization/isomorphism to symmetric subspace 
  - Future work could be to implement the general symmetric subspace, a notion of symmetric vector space is very usefull in quantum information theory where it used in shur wheyl (see protocol notes lecture 12 for more exmaples) (if not done already).

### Correspondance between occupancy vectors and multivariate polynomials

- *remark:* corespondance between balls and bins and occupancy vector:  As per feller, we know a cells and balls model can be represented in two ways 1. A vector of 'random variables' whose entries represent the cell number the ith ball fell into; namely, $r=(r_0, \ldots, r_n)$, such that $r_i$ is the cell number ith ball ball fell into, there are n total balls. Conversely, if there are $m$ total cells, then we can represent this as an occumpancy vector -- an m length vector whose ith entry admits the number of balls in the ith bin.

This two way of describing the same model is made concrete by count vectors. In particular, $count (x)$ is the occupancy vector (method 2) and $x$ is the ball distribution vector method one. The function Count (x) makes their conenction precise and mathamtical . 

**Lean4 corespondence: Corespondance between multisets and symmetric polynoimals**. The balls and bins interpretaiont is made ontologically precise in lean4 by the coresponce between elementary symmetric polynomials and symmmetric multisets. In particular, theorem MvPolynomial.esymm_eq_multiset_esymm, in fact ti
> Computes the n-th elementary symmetric function directly on a multiset s :    > Multiset R:lean def Multiset.esymm (s : Multiset R) (n : ℕ) : R :=
  (Multiset.map Multiset.prod (Multiset.powersetCard n s)).sum

We mention the following connection as it may clarify how the proofs for the symmetric polynomial subspace: The 

The following theorems 

### Equality of polynomials in lean 4, extensionality versus intensionality

<!-- Assume there are two $c_i, c_k \in \operatorname{Supp}(\psi_n), i <k$, such that $c_i\neq c_k$. -->

~~**Lemma:** Define $count(\psi_n) = (r_1, r_2,\ldots, r_n)$ to tuple  such that the $k$th entry has monomial of total degree $r_k$.~~

**Definition: Count of a polynomial.** Let $\psi \in R[x_1, \ldots, x_n]$. Define $\operatorname{Ord}_\psi(m) \in \mathbb N$ to be the number of monomials in $\psi$ with total degree $m$.

to tuple  such that the $k$th entry has monomial of total degree $r_k$.

**Lemma: Multilinearirty**  Let $\psi$ be restricted degree 1. Then $s \in \operatorname{Supp}(\psi)$, then $s \in \{0,1\}^n$

**Lemma 1: Permutation Invariance.** Let $\psi \in \mathbb R[x_1, \ldots, x_n]$, $\deg (\psi)=k$, then  $\operatorname{\#Supp}(\psi) = \binom{n}{r_1, \ldots, r_n}$ if and only if  $s \in \operatorname{Supp} (\psi)$ for any $\tau S_n$, then $\tau s \in \operatorname{Supp}(\psi)$.

**Proof:** Each $i \in \operatorname{Supp} (e_k)$ by definition has monomial $i=(k,\ldots, k)$.

$$\binom{n}{r_1, \ldots, r_n}$$

**Lemma:** If $\psi_n \in Res_n$, then $i,k\in \{0,1\}^n$

**Lemma: Membership for mulitlinearirty.** it is said to be multilinear iff $\psi \in Res 1$.

**Lemma: Elementary symmetric polynomial.** e_k is multilinear 

**Lemma 2: Support size of elementary symm polynomials** Let $e_k$ be the $k$th symmetric polynomial in $n$ variables. Then $\operatorname{\#Supp}(e_k)=\binom{n}{k}$.  

~~Since $e_k \in Res (1)$, any $s \in \operatorname{Supp} (e_k)$ satisfies $s \in \{0,1\}^n$. the rest is basically true by construction.~~

**Theorem:** Let $\psi_n \in \mathbb R[x_1,\ldots, x_n]$ such that $\psi_n\in \operatorname{Span} (e_n)$ where $e_n$ is the nth elementary symmetric polynomial in $N$ variables.

**Proof:** Let's prove that $c_i=c_k$ for $i,k \in \operatorname{Supp}(\psi_n)$. [alt] Let's prove that $c_i, c_k \in \operatorname{Supp}(\psi_n)$ satisfy $c_i=c_k$ for $i,k \in \{0,1\}^n$.

By lemma 2, $e_k$ has $\#\operatorname{Supp}(e_k)=\binom{n}{k}$ and thus by lemma 1, then there is $\pi \in S_n$ such that $\pi (i) = k$. At the same time, since $\psi_n$ is symmetric, for any permutation $\tau$ on $n$ elements, $\psi (\tau x)= \psi (x)$. By intensionality, this means that $c_i=c_{\tau i}$ for any $\tau \in S_n$.

Putting these two together, we get that $c_i = c_{k}$

**Theorem: Independence of esymms:** It is easy to see that by epxanding the sum into the sum over the monomial defintiions of the esymm, that the coefficients have to be equal by the independence of the monomials. that is assume we have a plynomial that can be expanded over two different sets of coefficients over esymms; by furhter expanding each esym into monomials, it's easy tosee that independence is given.

**Lemma 1: multilinear, symmetric polynomial**. Let $\psi_k \in \mathbb R[x_1, \ldots, x_n]$, be a multlinear symmetric polynomial, $\deg (\psi_k)=k$, then there is a coefficient $c \in \mathbb R$, such that $\psi_k = c e_k$. (it can be shown then from these conditions that also support $\#\operatorname{Supp} (\psi_k)=\binom{n}{k})$

**Theorem 1: Esymm are in the span of Multlilinaer symmetric polynomiasl.**  By construction, each $e_k$ is symmetric. Moreover, each $s\in \operatorname{Supp}(e_k)$ is set to $e_k \in \{0,1\}^n$, therefore, $e_k$ is both symmetric and multlineaniner.

**Theorem 2: Multlilinaer symmetric polynomiasl are in the span of esymm.**  

Induction: split into $q$

**Theroem: 3. Basis for the vector space of multlinear-symmetric polynomials:** By theorem 1, every multilinear-symmtric polynomial in $n$ variables is in the span of $e_n$. MOreover, each $e_k$ is linearly independent. Therefore it is a basis.

$$\sum_{x \subseteq A} \sum_{a\in x} f(a) = 0$$

