

## Markov-brother's inequality

In this section, we discuss and prove a corollary of the Markov brothers' lower bound theorem for polynomials, which states that any polynomial confined to a rectangular box in the Cartesian plane can move only so fast within it. In particular, the Markov brothers tell us that for any region given by intervals $[a,b]$ and $[f(a), f(b)]$, if every point in the domain lies within those intervals, then the derivative of $f$ is upper-bounded by its degree, where $a$ and $b$ are interval endpoints and $f$ is the polynomial.

**Example:** Although not of primary concern to this section, a nevertheless enlightening example is Chebyshev polynomials, where a Chebyshev polynomial is a polynomial that saturates the upper bound prescribed by the Markov brothers. It is easy to see, as shown in figure [x], that Chebyshev polynomials saturate the upper bound prescribed by the Markov brothers.

--------------------------------------------------------------------------------

The central object this section is markov brother's inequality, which states that If a polynomial with real coefficients p is bounded to a rectangular box, [y₀, y₁], [x₀, x₁], then it is upper bounded by the derivative. Conversely, how big the derivative gets is lower bounded by its degree: A polynomial in a box can only move so fast.

Before we prove the cororaly, we first must prove the following lemma.

Let $w\in [0, n]$ be a fixed number. Then the maximum derivative magnitude is atleast as big as any slope of a secant line formed by w and any arbitrary integer $j \in \{0, 1, …, n\}$.

Intuitively understand this by iteratively considering all integer points on the number line that lie between $0$ and $n$, where $n$ is a positive integer; the secant lines admitted by each such point together with the fixed point $(w, f(w))$, where $w$ is a point in the interval, have a particular slope magnitude which must necessarily, by the mean value theorem, equal some derivative value on $[0,n]$.

Intuitively understand this by iteratively considering all integer points on the number line that lie between $0$ and $n$, where $n$ is a positive integer; The average rate of change between each such point and the fixed point $(w, f(w))$, where $w$ is a point in the interval, has a magnitude which must necessarily, by the mean value theorem, equal some derivative value on $[0,n]$.

We now state the theorem:

**Lemma:**  Let $n$ be a positive integer, and let $f$ be a real-valued, continuous, differentiable function. Fix $x\in \mathbb R$ such that $0<x<n$ but $x\notin \{0,1,\ldots, n\}$. Then for $k=0,1,\ldots, n$, we have that

$$\begin{equation} C_{\text{max}}\geq \left\lvert \frac{f(k)- f(x)}{k-x}\right\rvert\end{equation}$$

where $C_{\text{max}}$ denotes the maximum magnitude of $f^\prime$ achieved on the closed interval $[0, n]$.

**Proof:** Assume $k \in \{0,1,\ldots,n\}$.

First, let's prove there is $t \in \mathbb R$ satisfying $0 < t < n$ and such that

$$
f^\prime(t) = \left\lvert \frac{f(k) - f(x)}{k - x} \right\rvert. % \label{eq:fact_2_mean_val}
$$

Since $x\notin \{0,1,\ldots, n\}$ but $k \in \{0,1,\ldots,n\}$, and since both $x, k \in [0,n]$, it must mean that $x<k$ or $k<x$, and thus $(k, x) \subseteq (0, n)$ or $(x, k) \subseteq (0, n)$.

Therefore $\lvert x-k\rvert \neq0$. Thence, by the mean value theorem, we get $t\in \mathbb R$ where $t\in (k,x)\subseteq (0,n)$ or $t\in (x,k)\subseteq (0,n)$ and such that $f^\prime(t) = \left\lvert\frac{f(k)-f(x)}{k-x}\right\rvert$.

At the same time, since $C_{\text{max}}$ is the maximum, we have that for any real-valued $x$ satisfying $0 \leq x \leq n$, $C_{\text{max}}\geq \left\lvert f^\prime (x)\right\rvert$.

Therefore, putting these two together, we get

$$
\begin{align}
C_{\text{max}}\geq \left\lvert f^\prime (t)\right\rvert  =  \left\lvert \frac{f(k) - f(x)}{k - x} \right\rvert
\end{align}
$$

This completes the proof. $\blacksquare$

---------------

The following theorem roughly states that any bounded polynomial on $[0,n]$ has a well-defined rectangle in the Cartesian plane that encloses it--a necessary condition to invoke the Markov brothers' inequality.

**Theorem: A bound on the derivative bounds the range.** Let $n$ be a positive integer, and let $f:\mathbb{R}\to\mathbb{R}$ be continuous, differentiable, and bounded at the integers $0,1,\ldots,n$; that is, $f(k)\in[0,1]$ for $k=0,1,\ldots,n$. Assume $C_{\text{max}}=\max_{t\in[0,n]}|f'(t)|$. Then for $\beta\in\mathbb{R}$, if $\beta\geq C_{\text{max}}/2$, we have

$$
f(x)\in\left[-\beta,\,1+\beta\right]\qquad\text{for every } x\in[0,n].
$$

**Proof:** Let's prove the claim by contraposition.

Assume $x\in\mathbb{R}$ satisfies $0<x<n$ such that $f(x)\notin[-\beta,\,\beta+1]$, where $\beta\in\mathbb{R}$ and $\beta\geq 0$.

Let's prove that it is necessarily the case that $\beta<C_{\text{max}}/2$.

*Fact 1:* Let's lower bound $C_{\text{max}}$ by the slope magnitude of the secant line through $(x,f(x))$ and $(k,f(k))$, for any $k\in\{0,1,\ldots,n\}$.

We note that $x$ is not in the set $\{0,1,2,\ldots,n\}$, since otherwise, by boundedness of $f$, we get that $f(x)\in[0,1]$, contradicting our contrapositive assumption that $f(x)\notin[-\beta,\,\beta+1]\supseteq[0,1]$. Therefore, $x\in[0,n]$ but $x$ is not an integer.

Since $x\in[0,n]$ and $x$ is not an integer, by Lemma 1, we get for any $k\in\{0,\ldots,n\}$,

$$
C_{\text{max}}\geq\left\lvert\frac{f(k)-f(x)}{k-x}\right\rvert \tag{1}
$$

*Fact 2:* Now, let's show that there is an $k\in\{0,1,\ldots,n\}$ for which the secant line through $(x,f(x))$ and $(k,f(k))$ has slope magnitude larger than $2\beta$.

We use the following fact: if $x\in[0,n]$, then there is $k$ in $\{0,1,2,\ldots,n\}$ such that $\lvert x-k\rvert\leq 1/2$.

Thence, put $k$ as the non-negative integer, no bigger than n, which satisfies $\lvert x - k\rvert \leq 1/2$.

Since $k \in \{0,1,\ldots, n\}$, by boundedness of $f$, $f (k)\in[0,1]$ ,and so $0 \leq f(k)\leq 1$. At the same time, the contrapositive assumption gives $f(x)<-\beta$ or $f(x)>\beta+1$. Therefore, $\lvert f(x)-f(k)\rvert>\beta$.

Observe that, since $\lvert f(x)-f(k)\rvert>\beta$, and $\lvert x-k\rvert\leq\frac{1}{2}$, i.e., since the numerator is bigger than $\beta$ and since the denominator is smaller than $1/2$, we must have that

$$
\left\lvert\frac{f(x)-f(k)}{x-k}\right\rvert>\frac{\beta}{1/2}
$$

And therefore,

$$
\left\lvert\frac{f(x)-f(k)}{x-k}\right\rvert>2\beta\tag{2}
$$

Putting this all together, by (1), the maximal derivative value on $[0,n]$ is lower bounded by the magnitude of the slope of any secant, and by (2), there exists a particular secant whose slope magnitude is larger than $2\beta$.

That is, we have  $C_{\text{max}} >2\beta$ and therefore $\tfrac{C_{\text{max}}}{2}>\beta$.

This gives the claim. $\blacksquare$.

---------------

Now, we have the required tools to prove Markov's inequality. The following ienquality is a statement concerning how fast a polynomial can move provided the polynomial is bounded in a rectanglar region in the carsian plane on integer inputs. 

**Theorem: Markov Brother's Inequality Corrolary.** Let $p \in \mathbb R[x]$ such that $p(k) \in [0,1]$ whenever $k \in \{0,1,\ldots, n\}$, and assume $C_{\text{max}} = \max \biggl.\left \lvert \frac{d}{dx}p(x) \bigl\rvert_{x=j}\right\rvert$ is the maximum the derivative magnitude of $p$ achieves on the x-axis interval $[0,n]$. Then $\deg(p) \geq \sqrt{\frac{nC_{\text{max}}}{1+C_{\text{max}}}}$.

**Proof:** From theorem 1 we have $p(x)\bigr|_{x=a} \in [- C_\text{max}, 1 + C_\text{max}]$ for $a \in [0,n]$.

By Markov's brothers inequality, $\deg(p)\geq \sqrt{\frac{C_{\text{max}}}{m_{sec}}}$.

Therefore, put $m_{sec}=\frac{1 + C_\text{max}}{n}$, and thus $\deg(p) \geq \sqrt{\frac{nC_{\text{max}}}{1+C_{\text{max}}}}$. This completes the proof. $\blacksquare$

---------------

**Theorem: Promise-Or lower bound:** If $P\in \mathbb R[x]$ is a polynomial such that $P$ approximates $\mathsf{promiseOr}$, then $\deg(P)\geq \frac{\sqrt n}{2}$ (tag 1).

**Proof:** Since $P$ is a multilinear, symmetric multivariate polynomial, by lemma [x], we obtain $q \in \mathbb{R}[X]$ such that $q$ agrees with $P$ on Boolean inputs and such that $\deg(q) \leq \deg(P)$.

Since $q$ is a univariate polynomial that agrees with $P$ on all bit strings, we get that $q$ also approximates promise or. That is, $q(0)\leq \frac{1}{3}$ and $q(1)\geq \frac{2}{3}$, and $q$ is bounded on the integers, that is, if $k \in \{0,1, \ldots, n\}$, then $0 \leq q(k)\leq 1$.

The derivative of the polynomial $q(x)$, $\lvert q^\prime(x)\rvert$, is continuous and differentiable and thus by the extreme value theorem obtains a maximum on the interval $[0, n]$; call it $C_\text{max}$.

So, by theorem [x] (mbc), the $q$ degree is bounded below by this maximum $C_\text{max}$ on the interval $[0,n]$.

$$
\begin{align}
\deg(q) \geq \sqrt{\frac{nC_{\text{max}}}{1+C_{\text{max}}}}\\
\end{align}
$$

Let's now show that $C_\text{max}\geq \frac13$.

In particular, by the mean value theorem, there is $\alpha \in \mathbb{R}$ such that $0 < \alpha < 1$ and $\alpha$ satisfies $q'(\alpha) = q(1) - q(0)$.

However, since $q$ approximates $\mathsf {promiseOr}$, we get $q(0) \leq \frac13$ and $q(1) \geq \frac23$. Thus we get that $q(1) - q(0) \geq \frac13$, and therefore the derivative at $\alpha$ is bounded below by $\frac13$: $q'(\alpha) \geq \frac13$.

At the same time, $C_{max}$ is the largest value $q^\prime(x)$ achieves in the closed interval $[0, n]$. So we conclude the derivative at $\alpha$ must be no bigger: $q'(\alpha) \leq C_\text{max}$, and so $C_\text{max}\geq \frac{1}{3}$.

Thence, we obtain the lower bound for (3) by the following

$$
\begin{align}
\deg(q) &\geq \sqrt{\frac{nC_{\text{max}}}{1+C_{\text{max}}}}\geq \sqrt{\frac{n\frac13}{1+\frac13}}\geq \frac{\sqrt{n}}{2}\\
\end{align}
$$

We conclude by tag 1

$$
\begin{align}
\deg(p) \geq \deg(q) \geq \frac{\sqrt{n}}{2}\\
\end{align}
$$

This completes the proof. $\blacksquare$