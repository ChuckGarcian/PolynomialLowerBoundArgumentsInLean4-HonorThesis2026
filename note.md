## note

**Lemma:** Let $n \in \mathbb Z^+$ and let $w \in \mathbb R$,  such that $0 \leq w \leq n$ and such that for every $i\in \{0,1,2\ldots, n\}$ $w\neq i$, then there is an $i\in \{0,1\ldots, n\}$   such that $\lvert i- w\rvert \leq 1/2$

**Proof:** Let $q$ be the integer part of $w$; this means that $q \leq w < q + 1$.

Since $q$ is the integer part of $w$ and $w$ is non-negative, we get that $0\leq q \leq w$.

However, by assumption $\forall i \in \{0,1\ldots, n\}$ we have $w \neq i$. So $0\leq q< w$.

Since $0\leq q < w$ and $0 \leq w \leq n$, we get that $q \in \{0,1\ldots, n-1\}$.

Since $q \in \{0,1\ldots, n-1\}$ we get that $q +1 \in \{0,1\ldots, n\}$

Let's show that we have either $|q-w|\leq 1/2$ or $|q+1-w|\leq 1/2$.

Let's discuss dependign on wether the fractional part, $w-q \leq 1/2$ or not.

*Case 1:* Assume $w-q\leq 1/2$.

Since $q < w$ and $0 <w$, we get that $\lvert w-q\rvert \leq 1/2$ and thus $\lvert q - w \rvert \leq 1/2$.

*Case 2:* Now assume $w-q>1/2$.

Then, 

\begin{align}
w-q&>1/2\\
w-(q+1) &> -1/2\\
(q+1)-w &< 1/2
\end{align}

At the same time, since $q$ is the integer part of $w$ we get that $w < q+1$. Therefore $q+1-w>0$ so $0<(q+1)-w$. Therefore, $\lvert q+1 -w \rvert \leq 1/2$.

*Conclusion:* we have shown both that $q, q+1\in \{0,1\ldots, n\}$ and that either $|q-w|\leq 1/2$ or $|q+1-w|\leq 1/2$. This completes the proof. $\blacksquare$

## Note 2

*Lemma:* 

$$
\begin{align}
c &\leq d^2 m \\
d \geq \sqrt\frac{c}{m}
\end{align}
$$