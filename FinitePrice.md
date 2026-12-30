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

## Classification at the minimum size

For n ≥ 2 and exactly 2n states, `latin_iff` says that the ceiling is attained precisely when the states can be split into two lists u and v of length n and there is a Latin square s such that

    Fᵢ(uₐ) = Fᵢ(vᵦ)   iff   s(i,a) = b.

Rows are reports, columns are left states, and symbols are right states. This describes equality of labels within each report. Different reports can use different names for the same symbol, and unused labels are harmless.

The two uniform supports give the lists. Fix a left state. Each report must match it to at least one right state by marginal balance, and the n matches are distinct by the trade condition. Since there are only n right states these exhaust the possibilities. This proves the column bijections and uniqueness of the matches. Interchanging the sides gives the row bijections. Conversely, uniform laws on the two sides of any such square give a trade.

## Quantitative stability

Write r for a loss certified against every coupling of a pair p,q by a fixed nonzero vector of nonnegative report weights. Put Aᵢ = 1 − TV(pᵢ,qᵢ), where pᵢ and qᵢ are the two reported laws. For n ≥ 2 and r > (n−2)/(n−1), `stability` proves

    meanᵢ TV(pᵢ,qᵢ) ≤ 1 − nr/(n−1).

The mean is unweighted. By `near_extremal`, a family in this range has a rational worst pair satisfying the inequality at its global price.

Normalize the weights l to sum to one. Put T = Σ lᵢ Aᵢ and M = T − r. A coupling optimizing report i yields lᵢ Aᵢ ≤ M. The strict threshold forces (n−1)Aᵢ > n−2 for every i by summing the other inequalities. With a the mean of the Aᵢ, multiply each inequality by the positive coefficient Bᵢ = (n−1)Aᵢ − (n−2)a. Their sum is na. Expanding the squares (n−1)lᵢ(Aᵢ−a)² gives naT − (n−1)a² ≤ naM. Cancelling yields the stated result.

For `stability_sharp`, take the cyclic construction, give a fresh state a new label in every report, and move a fraction 1−c of the left law to that state. Each marginal TV is 1−c and the exact loss of this pair is c(1−1/n). These are sharp **pair** examples. The underlying family still contains the original extremizer. This does not establish sharpness restricted to globally worst pairs of nonextremal families.

The endpoint cannot be included in general. In `boundary_failure` a third report distinguishes the two sides of a two-report extremizer. The original two reports certify r = 1/2, yet the mean TV is 1/3, exceeding the proposed 1/4. The stability theorem controls marginal laws. It does not assert a bound on edits to a Latin square.

## Structural stability in agreement graph edits

One edit adds or deletes one unordered pair of distinct states within one report's agreement graph. A label permutation costs zero. Replacing one matching edge by another costs two. We measure endpoint symmetric difference, with no requirement that intermediate graphs be partitions. The implementation adds both directed incidences and divides by two.

For fixed finite types with 2n states, n ≥ 2 reports, and a reference Latin family H, `best_repair` minimizes over all Latin targets, including alternative splits of the states. `profile_exact` gives an exhaustive finite minimax formula at each rational deficit d ≥ 0, and proves attainment on both sides. `zero_radius` says the budget is zero precisely when d is strictly smaller than the ceiling minus the largest sub-ceiling price. This is an enumerative characterization. It does not give a closed expression for that breakpoint or an efficient search.

Two sharp obstructions on 2n states begin with cyclic reports, replacing the last row. Both have price 1 − 1/(n−1) and hence deficit 1/(n(n−1)).

* A constant final report requires exactly 2n(n−1) edits. Every target must remove all but n edges of the complete graph in this row. Restoring the missing cyclic matching attains this bound.
* A copy of the first matching requires exactly 2n edits. No two rows in a Latin target can retain the same edge. Across the two copies, at least n deletions and n insertions are unavoidable. Restoring the missing cyclic matching again attains the bound.

For n > 2 these give different distances at identical price. Even dividing by the n² edges of a Latin family, the unrestricted first example costs 2−2/n while its deficit tends to zero. This rules out stability tending to zero uniformly in n in this normalization. For inputs already made of perfect matchings, the second example costs 2/n after normalization, ruling out a dimension-independent linear rate in the deficit. Neither example proves a general upper rate for matching-only inputs.

## Distinct perfect matchings can require nearly complete replacement

The square-root conjecture fails. In fact no bound on edits divided by n² that tends to zero with the price deficit can hold uniformly in n, even when all reports are distinct as partitions.

Take n = km with k ≥ 2. Each side has m blocks of k states. Within each block the matching is a cyclic shift of the k points. Report (a,b) uses shift a everywhere except in block b when b is nonzero, where it uses a+1. Reading block zero recovers a. Reading the location of the exceptional block, if any, recovers b. This proves distinctness even after label permutations.

* `Blocks.exact_price` gives price 1−1/k. The k unmodified shifts furnish the lower bound. Every cell is a cell of one of those k partitions, so averaging their individual optimal couplings proves the upper bound via `cell_cover_bound`.
* `partner_capacity` proves a general lower bound. If every state has at most k possible partners, no Latin target can keep more than k of its matches. This holds even when the target changes the split. Across 2n states, the resulting cost is at least 2n(n−k) unordered edge edits.
* `Blocks.exact_edits` attains that bound. Keep the k unmodified shifts and complete them using translations of the product group. The n−k remaining translations move to different blocks. Every old edge of those rows is replaced.
* `matching_diameter` bounds the cost by 2n² to any Latin target. With m=k the normalized minimum is 2−2/k and the deficit is 1/k−1/k². The theorem `Blocks.no_uniform_stability` simultaneously places the deficit below any positive ε and the distance to every Latin target above (2−ε)n².

This resolves the dimension-independent question. It does not give a closed formula for the worst budget at each fixed n and deficit, or settle a stronger hypothesis requiring the deficit to be small compared with 1/n.

## Dimension-sensitive stability needs a coefficient of at least six

Let n = m+1. The proposed inequality in unordered edge edits reads D ≤ C n³ δ, where δ = 1−1/n−price. The target may choose any Latin split. In the following constructions a report matches the two exceptional states together and uses one cyclic shift on the other 2m states, except where explicitly changed.

* In `Pinned.family`, use the m shifts and repeat shift zero once. The original m shifts attain price 1−1/m on the ordinary states, while the duplicate adds no constraint. Hence δ = 1/(mn).
* No target can use the same edge twice. The two identical reports alone therefore cost at least 2n edits together. Outside these two reports, at most one target report can keep the exceptional pair. Breaking it costs at least four edits because both endpoints need new partners and another old edge must break. This yields D ≥ 2n+4(n−3) = 6n−12 for n ≥ 3. The argument never assumes a fixed bipartition of the target.
* Thus C = 2 fails for every n ≥ 5. Since n³δ = n²/(n−1), any coefficient below six fails at arbitrarily large sizes.
* In `Pinned.varied`, switch the two partners at the exceptional and zero positions in the duplicate. This costs four edits. Now all partitions are distinct. The m original shifts still force price at least 1−1/m, and the row triangle inequality gives D ≥ 6n−16. The same asymptotic obstruction follows even with distinct reports.

These are lower bounds. Neither optimality of six nor the existence of a universal finite coefficient is established. For the switched family only a lower bound on its price is used.

## Matching upper bound for the pinned sequence

Theorem `Pinned.six_iff` determines the optimal uniform coefficient for the entire pinned cyclic sequence, including even orders of the core. For nonnegative C, every member admits a Latin repair within C n³ δ if and only if C ≥ 6. The repair uses at most 6n−8 edits, compared with the lower bound 6n−12. This proves the sharp coefficient across the sequence, leaving a four-edit interval for individual minima.

More generally, `Prolong.Core` takes a Latin square of order m=n−1 with a partial transversal of size m−1, indexed on the diagonal after row and column relabelling. The unused index is r. The permutation d records the selected symbols and takes the missing symbol at r. The proof assumes this certificate for an arbitrary core. It constructs one explicitly for every cyclic order.

To add the exceptional point, switch the exceptional edge with the selected edge in each of the m−1 rows. Each switch deletes two edges and adds two. Leave row r alone. The new row takes the selected symbols in their original columns, the new symbol in column r, and the missing symbol in the exceptional column. This is a permutation and the column argument follows by transposition. Replacing the extra report costs at most 2n edits, for a total of 4(m−1)+2n. This edit guarantee allows an arbitrary perfect matching as the extra report.

For a repeated core row, `Prolong.core_price` proves price 1−1/m and `Prolong.core_six` proves the coefficient-six bound. For the distinct switched construction the edit upper bound still holds, but its actual price need not follow from the duplicate-row argument. No general coefficient bound for unrestricted perfect matching families is inferred.
