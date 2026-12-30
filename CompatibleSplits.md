# Universal simultaneous maximal coupling

Let $X$ be finite. A family of partitions is universally optimal if every pair of probability laws $p,q$ on $X$ admits **one** coupling $w$ maximizing the probability of matching cells for every partition in the family.

## Classification

For every two cells $C,D$, including cells from different partitions, check the four regions

$$C\cap D,\quad C\setminus D,\quad D\setminus C,\quad X\setminus(C\cup D).$$

**The family is universally optimal if and only if at least one region is empty for each pair of cells.** Equivalently the cells define pairwise compatible unordered splits. In particular, a nonnested overlap is allowed when $C\cup D=X$. No higher-order obstruction is possible.

Another equivalent test checks each pair of partitions separately on fair two-point laws. The pairwise tests permit different couplings. Passing them guarantees one common coupling for the entire family, for arbitrary real probability masses.

For example, the partitions $12|3|4$ and $1|2|34$ are incomparable but compatible. Even a nonnested overlap such as $123$ and $234$ is harmless on the four-state space: the partitions $123|4$ and $1|234$ are universally compatible. The partitions $12|34$ and $13|24$ fail.

## Why the test works

Write $w(C,C)=\sum_{i,j\in C} w_{ij}$. Each cell has upper bound $\min(p(C),q(C))$. For a partition $P$ the agreement bound is the sum of these minima, which equals one minus the TV distance of the projected laws. Equality of the sums is equivalent to equality at every cell. The Lean statement uses the sum directly, so it extends to cell collections even without partition hypotheses.

**Sufficiency.** Maximize the sum of internal masses over all distinct cells on the compact transport polytope. If some $C$ is deficient, some positive mass leaves $C$ and some enters it. Reroute an equal positive amount from $x\to y,u\to v$ to $x\to v,u\to y$ with $x,v\in C$ and $y,u\notin C$. The change in internal mass of $D$, divided by the moved amount, is

$$(1_D(x)-1_D(u))(1_D(v)-1_D(y)).$$

The two factors have equal weak sign if $D$ is a subcell or a supercell of $C$, if $C,D$ are disjoint, or if they cover $X$. Taking $D=C$ gives one. The total strictly increases, contradicting optimality.

**Construction.** For nonempty $X$ choose a root state and replace every cell containing it by its complement. Compatibility is invariant under these flips. All oriented cells miss the root, so they are nested or disjoint. Add singleton leaves and the whole space. Match residual source mass to residual target mass inside each node, children first, passing only one sign of residual mass to the parent. A node with exhausted supply or demand has attained its cell minimum. Flipping back preserves the deficit because
$$w(C^c,C^c)=1-p(C)-q(C)+w(C,C).$$
This gives a finite implementation of the existence argument. With $B$ distinct input cells the compatibility scan takes $O(B^2 |X|)$ membership operations on Boolean rows and returns four witness states on failure.

**Necessity.** If all four regions occur choose one representative $a,b,c,d$ in the displayed order. Put
$$p=(\delta_a+\delta_d)/2,\qquad q=(\delta_b+\delta_c)/2.$$
Both cell minima are $1/2$, but $w(C,C)+w(D,D)=1/2$. Thus two partitions already fail. The four regions force four distinct states. On three or fewer states every family succeeds.

## Exact price for these witness laws

For partitions $P,Q$ containing $C,D$ respectively, let $\alpha$ be two if $c,d$ share a cell of $P$ and one otherwise. Let $\beta$ be two if $b,d$ share a cell of $Q$ and one otherwise. Regret is the gap from the maximum **whole-partition** agreement.

With rows $a,d$ and columns $b,c$, every feasible coupling is

$$\begin{pmatrix}t&1/2-t\\1/2-t&t\end{pmatrix},\qquad 0\le t\le1/2.$$

The attainable regret pairs are exactly
$$(\alpha(1/2-t),\ \beta t).$$
Equating the coordinates gives $t=\alpha/[2(\alpha+\beta)]$. The minimum common additive tolerance is
$$\frac{\alpha\beta}{2(\alpha+\beta)}.$$

| Partitions on the witness states | Multiplicities | Sharp common tolerance |
|---|---|---|
| $ab\mid c\mid d$ and $ac\mid b\mid d$ | 1, 1 | 1/4 |
| $ab\mid cd$ and $ac\mid b\mid d$ | 2, 1 | 1/3 |
| $ab\mid cd$ and $ac\mid bd$ | 2, 2 | 1/2 |

The tolerances describe the two indicated partitions and the constructed laws. Other family members may impose more constraints. In particular, a family admitting a common coupling with regret strictly below $1/4$ on every pair of laws must already be universally optimal.

## Lean map

See `FiniteReporting.lean` in the same directory. The namespace is `FiniteReporting`.

- `UniversalAgreement`, `Saturates`, `saturates_iff` define and unpack the agreement objective.
- `universal_agreement_iff`, `fair_pair_test` give the classification and the fair two-point reduction.
- `compatible_transport` gives sufficiency by the compact optimization proof. The rooted greedy implementation above is a mathematical algorithm.
- `rectangle_four`, `small_universal`, `rectangle_obstruction` establish the minimal obstruction.
- `rectangle_tradeoff`, `rectangle_attain`, `rectangle_regrets`, `rectangle_minimax` and `quarter_rigidity` give the exact cell and partition bounds for the witness laws.

This is a formal result on the held branch. No historical priority claim is made.
