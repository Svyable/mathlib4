# The simultaneous agreement price

Let F be a finite list of partitions of a finite set X, encoded by reports Fᵢ from X to a finite label set. Unused labels are allowed. For probability laws p and q, let Aᵢ be the maximum probability that report i agrees under a coupling. A common coupling w pays the largest of the shortfalls Aᵢ − Pr_w[Fᵢ(x) = Fᵢ(y)]. The price is the least nonnegative tolerance sufficient for every p and q, allowing w to depend on p and q.

## A finite formula

Build two lists from the incidence table alone. Each list starts at the positive and negative coordinate vectors. For each inequality h ≥ 0 retain the current vectors with h ≥ 0. For every old pair with h(x) < 0 < h(y) also insert h(y)x − h(x)y. Discard exact duplicates. This rule uses only integer arithmetic on these rows.

* The first list has coordinates (p,q,t) ≥ 0. Impose equal totals M = Σ p = Σ q by two inequalities. For every i and label z require tᵢ𝓏 ≤ Σ_{x:Fᵢ(x)=z} pₓ and the corresponding inequality for q.
* The second list has coordinates (λ,u,v). Require λ ≥ 0 and uₓ + vᵧ ≤ −Σ_{i:Fᵢ(x)=Fᵢ(y)} λᵢ for every x,y. The potentials u and v are signed.

Take the maximum of zero and all cross-list scores with positive denominator

    (p·u + q·v + Σᵢ λᵢ Σ𝓏 tᵢ𝓏) / (M Σᵢ λᵢ).

Lean uses rational division with value zero at a zero denominator. The numerator is then nonpositive, by applying the universal bound of one before division. Empty families and empty state spaces have price zero.

## Why the finite test works

For one cut, suppose a linear test f is nonpositive on the new list. On the old list choose r as the maximum of zero and the ratios f(x)/(−h(x)) for f(x)>0. Such x must violate the new inequality. Testing the new boundary vectors shows f + r h ≤ 0 on the old list. Induction then proves f ≤ 0 throughout the feasible cone. This is `ray_test`, including the reverse implication.

For positive M, normalize p and q by M. The maximal individual agreements are sums of the smaller marginal cell masses. Maximizing over t gives exactly these sums after normalization. Shifting one transport potential by the weighted sum of these agreements turns the earlier `FiniteReporting.potential_duality` into the second list's inequalities. After clearing the denominator the threshold test is linear in each list separately. Apply `ray_test` twice.

## Lean interface

* `FinitePrice.priceOn` takes explicit row lists. The recursion reads each list from the tail. `priceOn_iff` requires coverage, allowing duplicates and arbitrary order.
* `FinitePrice.price` chooses row lists from finite types. `price_iff` gives the nonnegative threshold equivalence, and `sharp` drops the sign condition for nonempty state and report types.
* `price_mono` and `price_congr` compare families using only the equivalence relations they induce. `order_independent` identifies every exhaustive choice of lists with the same rational number.

The construction enumerates redundant vectors. It is a finite exact formula with no efficiency guarantee. In particular, equality of the invariant under duplicate reports does not bound the cost of generating the lists.

## When is the full report-count loss attained?

For n ≥ 2 reports the ceiling is 1 − 1/n. Theorem `extremal_iff` characterizes equality by two rational laws p and q satisfying both conditions below.

1. Each report has the same distribution under p and q.
2. For x in the support of p and y in the support of q, at most one report gives the same label on x and y.

The second condition makes the n agreement events disjoint under every coupling. The first makes each individual optimum one. Thus some report loses at least 1 − 1/n.

For necessity, `rational_adversary` extracts a maximizing pair and weights from the finite formula whenever the price is positive. At the ceiling, optimizing report j bounds its weight by the mean weight. As this holds for every j, the weights are equal. Every coupling optimal for j must lose one on all other reports. Hence every individual optimum equals one. Coupling independently inside each matching cell of j gives positive mass to every supported pair matching j. A second match would violate the unit loss on that other report.

For a positive p-atom x, the n matching cells in the opposite support are disjoint and each has mass at least p(x). So p(x) ≤ 1/n, and likewise for q. The supports are disjoint by the second condition. Theorem `extremal_size` forces at least 2n states. At equality `Trade.tight` forces every state to carry mass 1/n in exactly one law. Theorem `cyclic_extremal` attains this on two copies of the residues modulo n. Report i returns y on the first copy and i+y on the second. For n=3 this gives six states and price 2/3.
