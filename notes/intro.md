## Intro 

- Our proves are noncomputable/nonconstructive proofs. This is in contrast to other recent lean4 formalizations that target multlinearity. 

Other work: 
- [groberbasis](https://arxiv.org/pdf/2602.12772#page=3)

## Oracle review

## Symmetrization

**Remark: [1212rmk1]** provided $f,p \in \mathbb Z_2[x]$, The following four statements are logically equivelent

$$
\begin{align}
\forall x \in \{0,1\} &= \mathbb Z_2, p(x)=f(x) \\
&\iff \\
\forall x \in \mathbb Z, p(x)&\equiv f(x)\pmod 2 \\
&\iff \\
p(x)&\equiv f(x)\pmod {x^2-x}\\
&\iff \\
p(x) &= f(x), f,p, \in \mathbb Z/\langle x^2-x\rangle \\
\end{align}
$$

----------------------------------------

**Remark: [1212rmk2]**

Let $q$ be uni-variate polynomial, and let $p=q(x_1 +x_2+\ldots +x_n)$ is a polynomial in $x_1 +x_2+\ldots +x_n$, then $\deg(q)<Totaldeg(p)$.

So if we establish that (1) and (2) of [1212rmk1] are correct, and also ahow show the degree relation as above, we may necessaryly.