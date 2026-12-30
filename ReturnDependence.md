# Dependence and extremes of first returns

These are mathematical proofs. The exact joint counts and tail law used below are kernel-checked in Spectrum.lean. The asymptotic and association arguments here are separate from the Lean declarations.

Let $m$ of $N$ points be retained, $L=N-m$, and let $\tau$ be their positive first-return times under a uniform permutation. Write $D_i=\tau_i-1$. By joint_card, even conditional on any prescribed return permutation, $(D_1,\ldots,D_m,L-\sum_i D_i)$ is uniform on weak compositions of $L$ into $m+1$ parts. The same holds conditional on any nonempty event about that permutation alone.

## Negative association for entire blocks

For disjoint sets $A,B$ of labels and arbitrary coordinatewise increasing real functions $f,g$,

$$E[f(D_A)g(D_B)]\le E[f(D_A)]E[g(D_B)].$$

This also applies with a slack coordinate included. Empty blocks are trivial. Condition on $s=\sum_{i\in A}D_i$. Compositions inside and outside A form a Cartesian product, so the two blocks are conditionally independent. For a uniform composition of $s$ into $r>0$ parts, increment part $i$ with probability $(d_i+1)/(s+r)$. A target $e$ of size $s+1$ receives probability

$$\frac{\sum_i e_i}{(s+r)\binom{s+r-1}{r-1}}=\binom{s+r}{r-1}^{-1}.$$

This coupling makes $F(s)=E[f\mid s]$ increasing and $G(s)=E[g\mid s]$ decreasing, because the complement has size $L-s$. For an independent copy $s'$ the covariance is exactly

$$\tfrac12 E[(F(s)-F(s'))(G(s)-G(s'))]\le0.$$

It is strictly negative whenever both functions are nonconstant on attainable arguments. Indeed each differs somewhere from its value at the zero vector, hence its conditional mean differs at the two endpoints by monotonicity and full support. Both endpoints occur with positive probability. The argument works for return times after translation. It also works after arbitrary joint lower truncation by subtracting the thresholds and removing their total from the budget.

## A uniform lattice law

Suppose $m,L\to\infty$ without a relative growth assumption. Put $q=L/N$ and $M=\max_i\tau_i$. Then

$$\sup_{k\in\mathbb Z_{\ge0}}\big|P(M\le k)-\exp(-m q^k)\big|\to0.$$

More precisely, whenever $m q^k\to\lambda<\infty$, the number $Z_k$ of labels with $\tau_i>k$ converges to Poisson$(\lambda)$. The results hold under the same conditioning on the return permutation.

**Proof.** For fixed $j\ge1$, joint_tail gives
$$E[(Z_k)_{\underline j}]=(m)_{\underline j}p_{jk},\qquad
p_d=\frac{\binom{N-d}m}{\binom Nm}=\prod_{i=0}^{d-1}\frac{L-i}{N-i}$$
for $d\le L$, and zero afterwards. In particular $p_d\le q^d$. If $m q^k$ is bounded below by a positive constant then $k\le(\log m+O(1))/\log(N/L)$. Thus $k/L=o(1)$ and $mk^2/(NL)=o(1)$: for $L\ge m$ use $\log(N/L)\ge m/N$; for $\sqrt m\le L<m$ use $\log(N/L)\ge\log2$; for smaller $L$ use $\log(N/L)\ge\tfrac12\log m$. For $d=jk$ eventually $d\le L/2$ and
$$0\le\log(q^d/p_d)=\sum_{i<d}\log(1+im/[N(L-i)])\le md(d-1)/(NL)=o(1).$$
For finite positive $\lambda$ the factorial moments therefore converge to $\lambda^j$. Expanding $E[z^{Z_k}]$ at 1 is justified in the limit by the summable majorant $C^j|z-1|^j/j!$ for bounded $mq^k\le C$. This gives the Poisson generating function and the claimed zero-count probability. For limit zero apply Markov. For limit infinity, $E Z_k\sim m q^k$ and negative association gives $\operatorname{Var}Z_k\le E Z_k$, so the zero-count probability vanishes. Every sequence of thresholds has a subsequence on which $m q^k$ has a limit in the extended half-line. Applying this to any putative sequence of violations proves uniformity.

**Regimes.** If $m/N\to0$ and $m\to\infty$, then $-\log(q)M-\log m$ converges to standard Gumbel by taking $k=\lfloor(\log m+x)/(-\log q)\rfloor$. At fixed positive retention density below one, keep the integer threshold and the lattice phase. If $L$ stays fixed and positive while $m\to\infty$, then $M=2$ with probability tending to one since the slack absorbs all excess with probability $1/\binom{N}m$ and $P(M>2)\le m p_2=o(1)$. For $L=0$ and $m>0$, $M=1$. For fixed positive $m$ and $N\to\infty$, longest_return_short instead gives $P(M/N\le x)\to\sum_{j=0}^m(-1)^j\binom mj(1-jx)_+^m$ for $x\ge0$.
