# Five finite reporting results

All alphabets are finite. Write $V(d)=\frac12\sum_x |d_x|$ for a signed vector. Thus TV is $V(P-Q)$. Mathlib's measure-level tvDist uses twice this convention for probability laws. The Lean development uses real arrays. The arguments below include interpretations and examples beyond the named Lean statements. No claim of historical priority is intended.

## 3. A single optimal coupling throughout a hierarchy

For any finite laminar family of cells $H$ (any two are nested or disjoint), one coupling $w$ of laws $p,q$ simultaneously satisfies
$$w(C,C)=\min(p(C),q(C)) \quad(C\in H).$$
The Lean theorem laminar_transport maximizes the sum of these internal masses on the compact transport polytope. If one cell is deficient, route equal positive amounts from $x\to y,u\to v$ to $x\to v,u\to y$, with $x,v\in C$ and $y,u\notin C$. The gain in C is strictly positive. A subcell or a disjoint cell loses no internal edge. For a supercell the gain per unit is one if both outside endpoints are outside the supercell and zero otherwise. This contradicts maximality.

A constructive implementation adds the whole space and all singleton cells, then processes children before parents. At each node pair surplus rows with deficit columns greedily until one side empties. Pass the remaining masses to the parent. The residual sign at a node is the sign of $p(C)-q(C)$, and no later pairing can add an internal edge to that node. At the root both sides exhaust. Each positive assignment exhausts a row or column, so at most $|\mathrm{supp}(p)|+|\mathrm{supp}(q)|-1$ entries are needed. At every partition cut the agreement is the sum of its cell minima, i.e. one minus the coarsened TV.

**Sharp crossing obstruction.** On the binary square take $p$ uniform on $00,11$ and $q$ uniform on $01,10$. Each bit separately has identical laws. Every supported pair agrees in exactly one bit. Consequently agreement probabilities satisfy $a_1+a_2=1$, although each alone can equal one. Every point of this segment is attained by mixing the two bit-preserving matchings. The best worst-resolution agreement is exactly $1/2$. Four states are minimal: on at most three states every nontrivial nondiscrete partition isolates a singleton. A coupling matching each singleton to its minimum mass is optimal for all such cuts, since agreement of the isolated singleton indicators has failure probability equal to the absolute singleton mass difference.

## 1. Graph coloring with randomized reports

For any signed tests $d_i$ put an edge between $x,z$ iff $d_i(x)d_i(z)<0$ for some $i$. For a stochastic matrix K and an output y define
$$A_y(d)=\sum_x (d_x)_+K_{xy},\qquad B_y(d)=\sum_x(-d_x)_+K_{xy}.$$
By conservation and $|a-b|=a+b-2\min(a,b)$ for nonnegative a,b,
$$V(dK)=V(d)-\sum_y\min(A_y(d),B_y(d)).$$
Thus every test is preserved iff each column's positive support is independent. Select one positive label at each state to obtain a proper coloring. Conversely use a coloring as a deterministic channel. Taking the tests to be all pairwise differences proves the probability-family claim. Lean names: variation_report, lossless_iff, lossless_alphabet.

For example, on three states take the three laws uniform on the three different two-element subsets. The graph is a triangle. Any individual pair needs two labels but simultaneous preservation needs three.

**Separation from Blackwell sufficiency.** On three states let $p=(1,2,3)/6$ and $q=(3,2,1)/6$. Sending the first two states to one label preserves TV. Their posterior ratios differ, so this report cannot be inverted stochastically on both laws.

## 2. All binary prior odds

Drop states where both laws vanish. Put $w=p+q$, $r=p/w$ and let $t\in[0,1]$ be the prior on q. Optimal correct classification probability is
$$\sum_x\max((1-t)p_x,tq_x)=\tfrac12+V(w(r-t)).$$
Distinct r values conflict at the midpoint threshold. Equal values never conflict. Thus the minimum alphabet is the number of distinct posterior values, including 0 and 1 when present (posterior_alphabet). This is the likelihood-ratio partition with infinite ratios allowed.

Moreover every preserving channel has a common reverse channel. On an output y of positive combined mass $w'_y$ use $L_{yx}=w_x K_{xy}/w'_y$. All inputs reaching y have the same r, namely $p'_y/w'_y$. Summing $p'_y L_{yx}$ over y gives $p_x$ and the complementary calculation gives $q_x$. Unused outputs can be assigned any probability law. Conversely a reverse channel forces equality in both data-processing inequalities for every contrast. This proves binary Blackwell equivalence directly.

## 4. Dobrushin contraction after reporting

For a finite nonempty family of rows $P_i$ and a stochastic report K,
$$\delta(PK)=\max_{i,j}\left[V(P_i-P_j)-\sum_y\min(A_y(P_i-P_j),B_y(P_i-P_j))\right].$$
This uses linearity of K and the cancellation identity. A controlling pair is exactly a maximizer of the corrected scores (contraction_witness). For a deterministic report the columns are fibers. In particular $\delta(PK)=\delta(P)$ iff at least one original maximizing pair has no cancellation. The usual contraction bound follows by decomposing a signed input difference into equal masses of positive and negative parts and averaging the row-pair bound. Point masses at a maximizing pair attain the coefficient.

For rows $(1,0,0),(0,1,0),(1/4,1/4,1/2)$ the first two uniquely maximize up to order, with TV one. Merging the first two columns leaves that pair at zero. Both pairs involving the third row attain the new coefficient $1/2$.

## 5. Repetition and the exact equality boundary

Write $d=V(p-q)$. The sum of the wordwise products of the singleton minima equals $(1-d)^n$. Each product is at most the minimum of the two word probabilities. Hence
$$V(p^{\otimes n}-q^{\otimes n})\le 1-(1-d)^n.$$
For $n\ge2$ strictness holds iff some x and y satisfy $0<p_x<q_x$ and $0<q_y<p_y$. Indeed the word with one x and all other letters y gives a strict gap. Without such a pair all common-support letters are ordered in one direction, and words outside that support contribute zero to both overlaps. Lean names: repeated_tv, repeated_strict_iff.

For every $0\le d\le1$, $(1-d,d,0)$ and $(1-d,0,d)$ attain equality. At identical one-draw TV, the swapped binary laws $((1+d)/2,(1-d)/2)$ and $((1-d)/2,(1+d)/2)$ have two-draw TV exactly d: the mixed words tie and the two constant words contribute absolute difference d each. At $d=1/2$ this is $1/2$ versus $3/4$.
