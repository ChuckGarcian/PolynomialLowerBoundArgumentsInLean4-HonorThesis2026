## Markov-brother's inequality

In this section, we discuss and prove a corollary of the Markov brothers' lower bound theorem for polynomials, which states that any polynomial confined to a rectangular box in the Cartesian plane can move only so fast within it. In particular, the Markov brothers tell us that for any region given by intervals $[a,b]$ and $[f(a), f(b)]$, if every point in the domain lies within those intervals, then the derivative of $f$ is upper-bounded by its degree, where $a$ and $b$ are interval endpoints and $f$ is the polynomial.

**Example:** Although not of primary concern to this section, a nevertheless enlightening example is Chebyshev polynomials, where a Chebyshev polynomial is a polynomial that saturates the upper bound prescribed by the Markov brothers. It is easy to see, as shown in figure [x], that Chebyshev polynomials saturate the upper bound prescribed by the Markov brothers.

--------------------------------------------------------------------------------

The central object this section is markov brother's inequality, which states that If a polynomial with real coefficients p is bounded to a rectangular box, [$y_0$, $y_1$], [$x_0$, $x_1$], then it is upper bounded by the derivative. Conversely, how big the derivative gets is lower bounded by its degree: A polynomial in a box can only move so fast.

Before we prove the cororaly, we first must prove the following lemma.

Let $w\in [0, n]$ be a fixed number. Then the maximum derivative magnitude is atleast as big as any slope of a secant line formed by w and any arbitrary integer $j \in \{0, 1, \dots, n\}$.

Intuitively understand this by iteratively considering all integer points on the number line that lie between $0$ and $n$, where $n$ is a positive integer; the secant lines admitted by each such point together with the fixed point $(w, f(w))$, where $w$ is a point in the interval, have a particular slope magnitude which must necessarily, by the mean value theorem, equal some derivative value on $[0,n]$.

Intuitively understand this by iteratively considering all integer points on the number line that lie between $0$ and $n$, where $n$ is a positive integer; The average rate of change between each such point and the fixed point $(w, f(w))$, where $w$ is a point in the interval, has a magnitude which must necessarily, by the mean value theorem, equal some derivative value on $[0,n]$.

We now state the theorem:

**Lemma:**  Let $n$ be a positive integer, and let $f$ be a real-valued, continuous, differentiable function. Fix $x\in \mathbb R$ such that $0<x<n$ but $x\notin \{0,1,\ldots, n\}$. Then for $k=0,1,\ldots, n$, we have that

\begin{equation} C_{\text{max}}\geq \left\lvert \frac{f(k)- f(x)}{k-x}\right\rvert\end{equation}

Where $C_{\text{max}}$ denotes the maximum maginitude of $f^\prime$ achieved on the closed interval $[0, n]$.

**Proof:** Assume $k \in \{0,1,\ldots,n\}$

<!-- Which version is better? 

First, let's prove there is a real number on the open interval $(0,n)$, say $t$, such that $f^\prime(t)$ equals the secant line slope formed by the ordered pairs $\left(k, f \left(k\right)\right)$ and $\left(x, f \left(x\right)\right)$.

Or -->

First, let's prove there is $t \in \mathbb R$ satisfying $0 < t < n$ and such that 

$$
f^\prime(t) = \left\lvert \frac{f(k) - f(x)}{k - x} \right\rvert % \label{eq:fact_2_mean_val}
$$

<!-- $f^\prime(t)$ equals the secant line slope formed by the ordered pairs $\left(k, f \left(k\right)\right)$ and $\left(x, f \left(x\right)\right)$. -->

Since $x\notin \{0,1,\ldots, n\}$ but $k \in \{0,1,\ldots,n\}$ and since both $x, k \in [0,n]$, it must mean that $x<k$ or $k<x$ and thus $(k, x) \subseteq (0, n)$ or $(x, k) \subseteq (0, n)$.

Therefore $\lvert x-k\rvert \neq0$. Thence, by the mean value theorem, we get $t\in \mathbb R$ where $t\in (k,x)\subseteq (0,n)$ or $t\in (x,k)\subseteq (0,n)$ and such that $f^\prime(t) = \left\lvert\frac{f(k)-f(x)}{k-x}\right\rvert$.

At the same time, since $C_{\text{max}}$ is the maximum, we have that for any real valued $x$ satisfying $0 \leq x \leq n$, $C_{\text{max}}\geq \left\lvert f^\prime (x)\right\rvert$

Therefore, putting these two together, we get 

\begin{align}
C_{\text{max}}\geq \left\lvert f^\prime (t)\right\rvert  =  \left\lvert \frac{f(k) - f(x)}{k - x} \right\rvert 
\end{align}

This completes the proof. $\blacksquare$

<!-- 
Putting this together, by $\eqref{eq:fact_2_mean_val}$, $t$ is the value on the open interval $(0,n)$ for which the derivative, $f^\prime(t)$, evaluates to the secant line slope magnitude formed by points $(x, f(x))$ and $(k, f(k))$, and by $\eqref{eq:fact_1_d_is_max}$, we must have that $C_{\text{max}} \geq f^\prime(t)$. This completes the proof. $\blacksquare$ -->

---------------

The following theorem roughly states that any bounded polynomial on $[0,n]$ has a well-defined rectangle in the Cartesian plane that encloses it--a necessary condition to invoke the Markov brothers' inequality.

**Theorem: A bound on the derivative bounds the range.** Let $n$ be a positive integer, and let $f:\mathbb{R}\to\mathbb{R}$ be continuously differentiable with $f(i)\in[0,1]$ for $i=0,1,\ldots,n$; that is, $f$ is bounded at the integers $0,1,\ldots,n$. Define $C_{\text{max}}=\max_{x\in[0,n]}|f'(x)|$. Then for $\beta\in\mathbb{R}$, if $\beta\geq C_{\text{max}}/2$, we have

$$
f(a)\in\left[-\beta,\,1+\beta\right]\qquad\text{for every } a\in[0,n].
$$

**Proof:** Let's prove the claim by contraposition.

Assume $a\in\mathbb{R}$ satisfies $0<a<n$ such that $f(a)\notin[-\beta,\,\beta+1]$, where $\beta\in\mathbb{R}$ and $\beta\geq 0$.

Let's prove that it is necessarily the case that $\beta<C_{\text{max}}/2$.

*Fact 1:* Let's lower bound $C_{\text{max}}$ by the slope magnitude of the secant line through $(a,f(a))$ and $(i,f(i))$, for any $i\in\{0,1,\ldots,n\}$.

We note that $a$ is not in the set $\{0,1,2,\ldots,n\}$, since otherwise, by boundedness of $f$, we get that $f(a)\in[0,1]$, contradicting our contrapositive assumption that $f(a)\notin[-\beta,\,\beta+1]\supseteq[0,1]$. Therefore, $a\in[0,n]$ but $a$ is not an integer.

Since $a\in[0,n]$ and $a$ is not an integer, by Lemma 1, we get for any $i\in\{0,\ldots,n\}$,

$$
C_{\text{max}}\geq\left\lvert\frac{f(i)-f(a)}{i-a}\right\rvert \tag{1}
$$

*Fact 2:* Now, let's show that there is an $i\in\{0,1,\ldots,n\}$ for which the secant line through $(a,f(a))$ and $(i,f(i))$ has slope magnitude larger than $2\beta$.

We use the following fact: if $x\in[0,n]$, then there is $i$ in $\{0,1,2,\ldots,n\}$ such that $\lvert x-i\rvert\leq 1/2$.

Thence, put $i$ as the non-negative integer, smaller than n, which satisfies $\lvert a - i\rvert \leq 1/2$.

Since $i \in \{0,1,\ldots, n\}$, by boundedness of $f$, $f (i)\in[0,1]$ ,and so $0 \leq f(i)\leq 1$. At the same time, the contrapositive assumption gives $f(a)<-\beta$ or $f(a)>\beta+1$. Therefore, $\lvert f(a)-f(i)\rvert>\beta + 1$.

Observe that, since $\lvert f(a)-f(i)\rvert>\beta$, and $\lvert a-i\rvert\leq\frac{1}{2}$, i.e., since the numerator is bigger than $\beta$ and since the denominator is smaller than $1/2$, we must have that

$$
\left\lvert\frac{f(a)-f(i)}{a-i}\right\rvert>\frac{\beta}{1/2}
$$

And therefore,

$$
\left\lvert\frac{f(a)-f(i)}{a-i}\right\rvert>2\beta\tag{2}
$$

Putting this all together, by (1), the maximal derivative value on $[0,n]$ is lower bounded by the magnitude of the slope of any secant, and by (2), there exists a particular secant whose slope magnitude is larger than $2\beta$.

That is, we have  $C_{\text{max}} >2\beta$ and therefore $\tfrac{C_{\text{max}}}{2}>\beta$.

This gives the claim. $\blacksquare$.

---------------

Now, we have the required tools to prove Markov's inequality. The following ienquality is a statement concerning how fast a polynomial can move provided the polynomial is bounded in a rectanglar region in the carsian plane on integer inputs. 

**Theorem: Markov Brother's Inequality Corrolary.** Let $p \in \mathbb R[x]$ such that $p(i) \in [0,1]$ whenever $i \in \{0,1,\ldots, n\}$, and let $C_{\text{max}} = \max \biggl.\frac{d}{dx}\lvert p(x)\rvert \biggl\rvert_{x=j}$ be the maximum the derivative of $p$ assumes on the x-axis interval $[0,n]$. Then $\deg(p) \geq \sqrt{\frac{nM}{1+C_{\text{max}}}}$.

**Proof:** From theorem 1 we have $f(a) \in [-\frac{f^\prime(c)}{2}, 1+ \frac{f^\prime(c)}{2}]$ while $a \in [0,n]$.

By Markov's brothers inequality, $\deg(f)\geq \sqrt{\frac{f(x)^\prime}{m_{sec}}}$.

Therefore, put $m_{sec}=\frac{1+f^\prime(c)}{n}$, and thus $\deg(f)\geq \sqrt{\frac{nf^\prime(c)}{1+f^\prime (c)}}$. This completes the proof. $\blacksquare$

**Theorem: Promise-Or lower bound:** If $P\in \mathbb R[x]$ is a polynomial such that $P$ approximates $\mathsf{Promise\text{-}Or}$, then $P$ has degree at
least $\frac{\sqrt n}{2}$

**Prooof:** Since $P$ is a multilinear, symmetric multivariate polynomial, by lemma [x], we obtain $q \in \mathbb{R}[X]$ such that $q$ agrees with $P$ on Boolean inputs and such that $\deg(q) \leq \deg(P)$.

Since $q$ is a univariate polynomial that agrees with $P$ on all bit strings, we get that $q$ also approximates promise or.

$\frac{dq}{dx}(x)$ obtains a maximum on the interval $[0, 1]$; call it $c$.

Therefore, by the Markov brothers' inequality, the $q$ degree is bounded below by this maximum $c$.

Moreover, a lower bound on $c$ is given by the mean value theorem. In particular, let's prove $c \geq 1/3$.

By the mean value theorem, there is $\alpha \in \mathbb{R}$ such that $0 \leq \alpha \leq 1$ and $\alpha$ satisfies $q'(\alpha) = q(1) - q(0)$.

Howoever, By definition of approximating $q$, we get $q(0) \leq \frac13$ and $q(1) \geq \frac23$. Thus we that $q(1) - q(0) \geq \frac13$ and therefore the derivative at $\alpha$ is bounded below by $\frac13$: $p'(\alpha) \geq \frac13$

[Use a transitive statement here]

Expand the definition of maximum of the derivative on interval $[0,n]$

Since $\alpha \in (0, 1)$, we get that $\alpha \in [0,n]$

Since $\alpha$ in interval $[0,n]$ then the derivative must be bigger: $f'(\alpha) \leq f'(c)$

[Simplify fractions]

[Show sqrt of $4$ is $2$]

[Conclude the proof with transitivity of inequalities]. $\blacksquare$.