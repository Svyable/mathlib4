# The global cost of incompatible reports

## Problem

Take a finite nonempty set of states, a finite nonempty family of deterministic reports $f_i$ and probability laws $p,q$. Each report is a partition into its label fibers. Different report alphabets can be padded by unused labels. Let

$$a_i=\sum_y \min\{p(f_i=y),q(f_i=y)\},\qquad R_i(w)=a_i-\Pr_w[f_i(X)=f_i(Y)].$$

The first quantity is the optimal agreement when only report $i$ matters. Write $\delta_F(p,q)=\min_{w\in\Pi(p,q)}\max_i R_i(w)$ and $\Delta_F=\sup_{p,q}\delta_F(p,q)$. In Lean, Within and GlobalBound give exact threshold formulations. All probabilities in the proofs are finite real sums.

## Two different local questions

* **Worst case.** For $d$ reports with at most $q$ labels each, the sharp upper bound is $1-1/\min(d,q)$. The coordinate partitions of the full $q$-ary cube attain it. In particular any Boolean coordinate cube with $d\ge2$ has price $1/2$, already realized by two coordinates. A ternary three-cube has price $2/3$ even though every pair has price at most $1/2$. In fact when $q\ge d\ge2$, every proper nonempty coordinate subfamily has strictly smaller worst-case loss.
* **Fixed laws.** In every Boolean dimension $d\ge2$, two fixed laws give zero regret for every proper subfamily but exactly $1/d$ for the whole family. The two quantifier orders give distinct conclusions.

### Upper bounds

Use the same independent coupling for all reports. If $s,t$ are one report's two label laws, then $\min(s_y,t_y)-s_y t_y\le s_y(1-s_y)$, so total regret is at most $1-\sum_y s_y^2\le1-1/q$. The proof in Lean sums tangent-line inequalities. Alternatively, mix one optimal coupling per report with equal weights. This costs at most $1-1/d$. The Lean report-count proof uses the weighted dual and optimizes the heaviest report.

### Matching lower bound

Identify the alphabet with a cyclic group of order $q$. Set $k=\min(d,q)$ and choose $k$ distinct shifts on $k$ selected coordinates. The other shifts may repeat. One law draws a uniform letter and repeats it everywhere. The other draws one uniform letter and adds the prescribed shifts. Both label marginals are uniform at every coordinate, so every individual optimum is one. Any supported pair of words agrees at most once among the selected coordinates, since agreement determines the shift. The average selected regret is at least $1-1/k$ under every coupling.

This witness uses only $q$ words per side. On three letters the two supports can be written as

$$\{000,111,222\},\qquad \{012,120,201\}.$$

Every supported pair matches exactly one coordinate. A uniform random relative shift balances the three losses. For any pair of coordinates one can mix the two corresponding shifts equally to get the individual pairwise price $1/2$ for these same laws.

### Boolean parity

Take the uniform laws on words of even and odd parity. Flipping an omitted bit preserves all requested reports and switches the laws. Every supported pair differs in at least one bit. Hence total regret is at least one; flipping a uniformly selected bit attains equal regret $1/d$ in every coordinate. This is a fixed-law separation at arbitrarily high order.

## General duality

There are two equivalent tests for a proposed tolerance $\varepsilon$. The first is

$$\delta_F(p,q)\le\varepsilon \iff
\forall\lambda\ge0,\ \exists w\in\Pi(p,q),\quad
\sum_i\lambda_i R_i(w)\le\varepsilon\sum_i\lambda_i.$$

For the second set $c_\lambda(x,y)=\sum_i\lambda_i(a_i-\mathbf1_{f_i(x)=f_i(y)})$. The same tolerance is feasible if and only if every $\lambda\ge0$ and every pair of real potentials $u,v$ with $u(x)+v(y)\le c_\lambda(x,y)$ satisfy

$$\sum_x p_xu(x)+\sum_y q_yv(y)\le\varepsilon\sum_i\lambda_i.$$

This removes the search over couplings from a lower-bound certificate. To disprove feasibility, give weights and potentials satisfying the pointwise constraints and violating the last inequality. A nonzero weight vector can be normalized to sum one. The zero vector cannot certify a violation because integrating the pointwise inequalities against the independent coupling bounds the potential objective by zero.

**Proof mechanism.** Separate the compact convex set of attainable regret vectors from the lower orthant with corner $\varepsilon\mathbf1$. Any strict separating functional has nonnegative coordinates because the orthant is unbounded below. This gives the weighted test. For the potential test, apply the same alternative to the finite matrix whose rows are state pairs and whose columns are the centered report costs and the two marginal residuals. A distribution on rows with nonpositive expected entries is a feasible coupling: both marginal inequalities are equalities by total mass. Otherwise the separating coefficients on the two sets of residuals give the two potentials after changing signs and adding a constant. The Lean proof uses finite-dimensional separation and elementary sum identities.

Equivalently, for normalized weights this identifies the value with the supremum of weighted transport cost less the weighted marginal TV distances. The ground cost is $\sum_i\lambda_i\mathbf1_{f_i(x)\ne f_i(y)}$. Thus the global price measures the largest failure of independently optimizing the projected transport problems.

## Lean declarations

See [FiniteReporting.lean](FiniteReporting.lean), namespace FiniteReporting.

- report_optimum, alphabet_bound, report_count_bound
- global_duality, potential_duality
- sparse_agreement_bound, cube_lower, cube_price, boolean_cube_price
- ternary_separation, parity_separation

The cube theorem is stated for a finite additive group alphabet, including positive finite cyclic alphabets. The upper bounds require no group structure. The parity theorem states the existence of the two laws and proves the sharp tolerance, with the laws defined in its proof. No priority claim is made.
