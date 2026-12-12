# Roadmap to the critical window

The [order-$d$ roadmap](critical-clt.md) studies the profile inside the transition.
The [latest manuscript](signed-angular-disproof.pdf) gives a counterargument to the one-leg comparison and proposes a new center.
The polynomial window below is independent of that comparison.

For every fixed `ε > 0` and every integer sample schedule `m d`, the goal is

| Eventual sample size | Limit of the probability of an ellipsoid fit |
|---|---|
| `m d ≤ d²/4 − d^(3/2+ε)` | `1` |
| `d²/4 + d^(3/2+ε) ≤ m d` | `0` |

`CriticalWindow ε` states these limits with prefactor one. The theorem
`criticalWindow_of_calibrated_certificates` proves them assuming the primal
construction at the lower calibrated sample and refutation at the upper
calibrated sample. The final declaration, `roadmap_criticalWindow`, supplies
both from the open estimates below. [Endpoint and proof](../../roadmap/critical_window_tasks.lean)

The two limits hold unconditionally for every $\varepsilon>13/30$, including
$\varepsilon=7/16$, which gives half-width $d^{31/16}$. The earlier production
thresholds use $\varepsilon=65/134=1/2-1/67$. The extension to every positive
$\varepsilon$ still uses the six estimates below.
[Unconditional range](../../roadmap/critical_thirty_one_sixteenths.lean) · [Production thresholds](../../main.lean)

The general roadmap takes `τ = min(ε/2, 1/4)`, `K = ⌈d^(1/6−τ/3)⌉`, and `δ = K⁻³`.
Rounding gives `d^(−1/2+τ)/8 ≤ δ ≤ d^(−1/2+τ)`. Multiplying by `d²`
gives the calibrated half-width up to a constant, and the gap between `τ`
and `ε` absorbs that constant. A common error budget below is
`r = d^(−1/2+τ/2) = o(δ)`. [Degree and witness estimates](../../roadmap/near_optimal_window.lean)

The unrestricted per-level backtracking estimate is false at $\varepsilon=1/12$.
A variance-normalized bare-stem family with $m(d)\ge d^3$ places a fixed
positive probability above the proposed operator radius along $d=n^{72}$.
The calibrated endpoint uses $m(d)/d^2\to1/4$ and a separate signed estimate.
[Lean proof of the exact negation](../../roadmap/critical_backtrack_obstruction.lean)

## The 31/16 window

**Both fitting-probability limits hold with prefactor one at $d^{31/16}$.**
The same theorem gives the limits for every fixed half-width exponent strictly
greater than $29/15$. [Two-sided theorem](../../roadmap/critical_thirty_one_sixteenths.lean)

At internal slack $\tau=13/30$, the degree is $K=\lceil d^{1/45}\rceil$.
The calibrated half-width is $O(d^{29/15})$. The difference
$31/16-29/15=1/240$ absorbs its constant and gives prefactor one at the
target exponent. Both horizontal certificates and the three upper-sample
Gram estimates hold at this degree.
[Horizontal estimates](../../roadmap/critical_intermediate_horizontal.lean) ·
[Upper-sample Gram estimates](../../roadmap/critical_intermediate_gram.lean)

The full signed vertical pairing is $O(d^{17/40})$ with probability tending
to one on both calibrated samples. The scalar budget allows any power below
$13/30$, so this leaves a margin of $1/120$. The proof truncates the native
stem sum at $\lceil(\log d)/3\rceil$ and solves the off-diagonal Gram
equations on the same sample. Summing the Jacobi recurrence backwards
cancels the initial collision. Two terminal stems and the subsequent forcing
bound the remaining terms.
[Truncation](../../roadmap/critical_intermediate_vertical.lean) ·
[Jacobi cancellation](../../roadmap/critical_intermediate_jacobi.lean) ·
[Transfer to the projected identity](../../roadmap/critical_intermediate_offdiag.lean)

The centered collision has quadratic-form radius $o(K^{-3})$ on both samples.
Three propagated responses have Frobenius norm $O(d^{-3/40})$. The single-coordinate
image, kernel endpoint and finite defect have operator norm $O(d^{-3/8})$.
The full newest-root response has radius $d^{-3/40}+K^{-4}$, including the
radial term. Replacing the finite derivative with its exact receiver costs
at most $2/d^9$ before trace subtraction.
[Propagated estimates](../../roadmap/critical_intermediate_propagated.lean) ·
[Single-coordinate estimates](../../roadmap/critical_intermediate_single_response.lean) ·
[Newest-root bound](../../roadmap/critical_intermediate_radial_root.lean) ·
[Centered collision](../../roadmap/critical_intermediate_receiver.lean)

The **full signed creation field** has quadratic-form radius $d^{-3/40}$
with probability tending to one. At the full stem horizon $L$ its operator
fourth moment is $O((L+1)^4 d^{-7/22})$. The worst contribution comes from
deficit two. Its four copies use at most thirty pinned row and column
incidences, so the coefficient sum costs at most fifteen powers of the
source volume $N\le d^{1/22}$. Summing over the actual activation
coefficients costs a constant because their nonlinear absolute mass is at
most four. These estimates include every retained tree and every arity.
[Pinned counts](../../roadmap/critical_intermediate_pinned_inventory.lean) ·
[Fourth-moment estimate and operator bound](../../roadmap/critical_intermediate_creation.lean)

Restoring the deleted column gives a uniform $O(d^{-5/72})$ bound on the
actual centered trial pin. After projection, the true inverse diagonal has
quadratic-form radius $O(d^{-67/1000})$. The full projected creation has
radius $O(d^{-3/40})$. Both beat the $d^{-1/15}$ budget.
[Full-column pin](../../roadmap/critical_intermediate_direct_pin.lean) ·
[Inverse diagonal](../../roadmap/critical_intermediate_inverse_diagonal.lean) ·
[Projected creation](../../roadmap/critical_intermediate_projected_creation.lean)

The remaining derivative reduces to two boundary roots. For their positive
stems, split the horizontal words at total cost $d^{1/40}$. Above this
cutoff, exponential tilting gives arbitrarily large inverse powers in the
fourth trace. Below it, the mixed fourth moment is $O(d^{-21/44})$. Keeping
both active columns in the off-diagonal mask leaves four powers of the
cutoff in the mean square. Thus each positive stem has mean square
$O(d^{4/40-21/88})=O(d^{-61/440})$. A union bound over logarithmically
many lengths gives simultaneous radius $d^{-3/44}$. Since $3/44>1/15$,
the logarithmic Jacobi inverse preserves the required strict saving.
[Cost split](../../roadmap/critical_intermediate_absolute_cost_tail.lean) ·
[Mask estimate](../../roadmap/critical_intermediate_masked_wrap.lean) ·
[Positive stems](../../roadmap/critical_intermediate_positive_stems.lean) ·
[Jacobi transfer](../../roadmap/critical_intermediate_leading_receiver.lean)

Two other sufficient tests keep the same-sample cancellations. One bounds the
trace-free part of $B-\operatorname{proj}_{\mathbb R Y}B$, where $B$ is
the vertical base and $Y=\Pi^\perp I$. The other uses a matrix polynomial
with stems through $\lceil(7/4)\log d\rceil$ and an inverse polynomial
through $\lceil3\log d\rceil$. For the latter, the clipped squared row overlaps
must be $O(d^{-4/3})$ on the diagonal and $O(d^{-7/3})$ off it.
[Transverse estimate](../../roadmap/critical_vertical_tasks.lean) ·
[Finite polynomial](../../roadmap/critical_intermediate_projection.lean) ·
[Row tests](../../roadmap/critical_intermediate_row_overlap.lean)

## The seven-fourths window

**The first-location count has been reduced to minimal positive-excess patterns.**
The full deficit-four contribution is $O(d^{-3})$. At deficit $5+j$, start
from a deficit-four pattern on the same sixteen trees, split its classes
to create $s$ additional row classes and $c$ additional column classes,
then make any identifications consistent with the final deficit. All
patterns obtainable with $5s+3c\le 21+9j$ contribute
$O(d^{-9977/4800})$ in total over every $j\ge0$, on either sample.
For the sharper test against a specific minimum, intersect its row and
column relations with those of the target. Write $a$ for the total number
of extra classes in the intersection relative to the minimum, and $u$ for
the target row count minus the minimum row count. The same estimate covers
the whole family with $\max\{a,3a+2u\}\le21+9j$. Thus at deficit five it
covers four row splits or seven column splits in general, and any seven
splits when the target has no more row classes than the base.
[Complete minimum](../../roadmap/critical_first_complete_minimum.lean) ·
[Split count](../../roadmap/critical_first_split_coarsenings.lean) ·
[Signed excess bound](../../roadmap/critical_first_split_coarsening_mass.lean)

At moment exponent $p=2.01$ the remaining first-location target is an
$O(d^{7547/4800})$ discounted count of distinct column relations. It
suffices to count positive-deficit patterns with no strictly finer live
pattern that occur below a remaining diagram. Fixing the Wick mates,
the trace seams and any one realized collision in each of the eight
copies reconstructs both relations of such a pattern. At deficit five
the remaining diagram is already its own generator. The column count,
later activation, transverse vertical estimate and unit-prefix scalar
estimate remain open.
[Reconstruction and geometric sum](../../roadmap/critical_first_excess_descendants.lean) ·
[Seven-fourths criterion on generated patterns](../../roadmap/critical_first_generated_excess_window.lean)

There is also a first-location test that counts only Wick quotients
generated by the mates and trace seams. For a fixed sixteen-tree word,
the eight contact choices cost at most $10^8$ times the product of the
tree costs. The calibrated tree-cost moment pays for that product on the
matching route. It suffices to bound the aggregate discounted unmarked
quotient count by $O(d^{1.99})$, or to prove a stronger wordwise bound
at that power times the word's full-tree and stem matching budget. A
finite encoding with $23+11j$ tree addresses in addition to a matching
suffices at deficit $5+j$, provided the remaining multiplicity is at most
$K D^j$ for fixed constants $K,D$.
[Unmarked count](../../roadmap/critical_first_unmarked_excess_count.lean) ·
[Aggregate and wordwise criteria](../../roadmap/critical_first_unmarked_excess_window.lean)

The unmarked deficit is the deficit after retaining only the Wick mates
and trace seams. For a fixed word, at most $2^{16}$ times the full-tree
matching budget counts all zero-deficit unmarked quotients. Restoring
the eight contacts and summing every coarsening gives an absolute signed
contribution of $O(d^{-4})$ for all positive generators admitting such a
witness and their descendants. The remaining unmarked count can therefore
be restricted to generators whose unmarked quotient has positive deficit
for every witness. Equivalently, no zero-deficit overlap refines that generator.
On the full positive sector, all patterns with any zero-deficit refinement
also have a direct bound of $O(d^{-4+10\kappa})$, where $\kappa=401/4800$.
The geometric factor still uses the generator's original deficit $5+j$. For a forced quotient of deficit $a$, at most $2a$ of the eight
copies already contain a collision beyond the trace seam. At $a=1$ at
least six copies still need a contact.
[Ideal refinement and direct estimate](../../roadmap/critical_first_ideal_refinements.lean) ·
[Forced contact bound](../../roadmap/critical_first_positive_unmarked_contacts.lean) ·
[Ideal quotient count](../../roadmap/critical_first_unmarked_ideal_count.lean) ·
[Signed descendant bound](../../roadmap/critical_first_unmarked_ideal_mass.lean) ·
[Positive unmarked criterion](../../roadmap/critical_first_positive_unmarked_window.lean)

The target here is half-width $d^{7/4}$ with prefactor one on both sides of
$d^2/4$. Set the internal slack to $\tau=6/25$ and take
$K=\lceil d^{13/150}\rceil$. Then $K^{-3}$ has order $d^{-13/50}$.
The calibrated half-width is at most $C d^{87/50}$, so the factor
$d^{1/100}$ absorbs $C$. The spectral edge holds on both calibrated
samples. All three empirical Gram inequalities on the upper sample now
hold as well. Each collision through twice the activation degree has
integrated squared Frobenius norm at most $d^{2/5}$ on one common event
of probability tending to one. This gives a relative Gram error
$o(K^{-3})$. [Fixed-schedule transfer](../../roadmap/critical_window_tasks.lean) ·
[Collision energies](../../roadmap/critical_quarter_collision_energy.lean) ·
[Seven-fourths theorem statements](../../roadmap/critical_seven_fourths.lean)

Three estimates on the two calibrated families remain open.

| Estimate | Sufficient bound at this schedule |
|---|---|
| Signed activation | Bound the operator norm of the one propagated long-tree sum by a deterministic $o(d^{-13/50})$ with probability tending to one. With the tree-cost cutoff $T=\lfloor\log(d)/3200\rfloor$, the short-tree and finite-backtrack terms together cost at most $12e^2 d^{-3/8}$ on the spectral-edge event, outside a set of vanishing probability. [Explicit tree sum](../../roadmap/critical_quarter_activation.lean) |
| Transverse vertical base | Bound the trace-free part of $B-\operatorname{proj}_{\mathbb R Y}B$ in operator norm by $o(d^{-13/50})$, with $B$ the vertical base and $Y=\Pi^\perp I$. [Transverse estimate](../../roadmap/critical_vertical_tasks.lean) |
| Signed vertical pairing | Bound the pairing of $Y$ with the collision convolution and the rescaled source by $M d^{1/5}$. Projection onto the identity line converts this to an $O(d^{-7/25})$ matrix error. For the source pairing, replacing each row-deletion increment by the source change paired against the deleted projector gives a total squared error at most $d^{-a}$ with probability tending to one, for each fixed $a<1$. [Pairing transfer](../../roadmap/critical_vertical_tasks.lean) · [Row-deletion estimate](../../roadmap/critical_frozen_projection_energy.lean) |

The signed activation estimate has a moment criterion. At the fixed
$\tau=6/25$, any eighth-moment exponent $p>52/25$ suffices. Allowing the
schedule to depend on $p$ lowers the sufficient threshold to **any fixed
$p>2$**. Take $\tau=1/4-\min\{1/100,(p-2)/16\}$. Then
$8(1/2-\tau)<p$, and $\tau<1/4$ still absorbs the prefactor when transferring
the certificates. The activation and both vertical estimates must hold on the
two families at that same $\tau$. Through location $12K+1$, the activation
test asks for a one-sided $C d^{-p}$ bound on the remaining signed eighth
sum. At locations after the first, one can instead bound the signed
deficit-two fourth sum by $C d^{-p/2}$. The harmonic estimate permits the
choice to vary by location and takes a common event across the horizon.
[Schedule and moment criterion](../../roadmap/critical_first_capped_window.lean) ·
[Later fourth moments](../../roadmap/critical_activation_minimum_words.lean) ·
[Harmonic estimate](../../roadmap/critical_activation_fourth.lean)

At the first location the eighth moment contains exactly sixteen trees in
eight pairs. The centered backtracking difference has eighth trace
$O(d^{-7})$. On an event of probability tending to one, restricting the
nonbacktracking calculation to trees with height and every stem at most
$\lceil720\log d\rceil$ changes the full marked operator by at most
$d^{-1/2}$. Each pair in the remaining moment must contain a tree of cost
above $\lfloor\log(d)/16\rfloor$. For total cost $R$ and deficit $z$, the
discarded terms include every diagram with $R\le21(z-4)$. A second class
has all tree costs at most $\lfloor d^{1/512}\rfloor$ and unpaired cost at
most $z\lfloor\log(d)/16\rfloor$ in its selected quotient. Removing the two
classes from the nonbacktracking sum costs at most $4d^{-3}+2d^{-9/4}$ in
absolute value. [Centered eighth moment](../../roadmap/critical_first_eighth_nonback.lean) ·
[Capped comparison and cutoff](../../roadmap/critical_first_capped_nonback.lean) ·
[Cost and deficit](../../roadmap/critical_activation_fixed_excess.lean) ·
[Filtered error bound](../../roadmap/critical_filtered_eighth_words.lean)

The remaining first sum splits exactly at $z=4$. At minimum deficit the
Wick multiplicity is $2^{L/2}$, where $L$ is the total leaf count. Divide the
eight copies cyclically into any three nonempty consecutive arcs. Exactly
one column class meets all three arcs, and no row class does. In particular
each row class meets at most two copies. Six specified column occurrences
cover every column class that meets three or more copies. Choosing those
six occurrences costs $O(d^{13/25})$. This gives a separate completion-count criterion at $p=2.01$.
[Three-arc identity and completion count](../../roadmap/critical_first_minimum_structure.lean) ·
[Minimum pattern weights](../../roadmap/critical_saturated_leaf_pairs.lean)

A second proof keeps the signs. For each sixteen-tree word with $N$
minimum patterns, let $I$ be the sum, over all orderings of the sixteen
positions, of the products of the eight rooted tree isomorphism counts
between paired positions. Removing up to $\lfloor d^{3-p}\rfloor I$
patterns per word costs $O(d^{-p})$ across the entire minimum sum on either
capped sample. The remaining multiplicity is exactly
$\max(0,N-\lfloor d^{3-p}\rfloor I)$. Any subset of the allowed size
satisfies the estimate. [All tree pairings](../../roadmap/critical_first_minimum_matchings.lean)

For each remaining minimum pattern with $a$ row classes, its critical
weight is the product of its sixteen signed coefficients times
$2^{L/2}4^{-a}$. Summing these weights times $\binom{a}{j}$ for
$j=0,\ldots,4$ gives a degree-four polynomial $P_4(x)$ with those five
sums as coefficients. Evaluate it at $x=4m/d^2-1$. In the minimum
contribution multiplied by $d^3$, the error on the remaining patterns is
at most $C d^{-62/75}$ times their absolute critical mass. Alternatively,
a uniform one-sided bound on signed critical sums over intervals of row
counts and prefixes of column counts transfers directly to the finite
sample. [Taylor estimate after pairing](../../roadmap/critical_first_matching_taylor.lean) ·
[Signed interval estimate](../../roadmap/critical_first_minimum_labels.lean)

For $z\ge5$, summing out physical labels and Wick multiplicities gives an
absolute bound $2^{330}e\,d^{-4}$ times a weighted count of bare patterns.
The count assigns a factor $(2^{66}/d)^{z-5}$ to a pattern of deficit $z$.
A separate total-cost estimate removes all surviving first words with
$R\le 4\lfloor\log(d)/4\rfloor$ at cost $2d^{-9/4}$.
[Positive-excess count](../../roadmap/critical_first_excess_bound.lean) ·
[Total-cost estimate](../../roadmap/critical_first_cost_per_deficit.lean)

The polynomial criterion gives the following alternative sufficient
estimates on the two samples selected by $p=2.01$. The four-pair proof
below directly sums the minimum sector.
[Combined seven-fourths theorem](../../roadmap/critical_first_pattern_window.lean)

| First-location quantity | Sufficient bound |
|---|---|
| Signed polynomial $P_4(4m/d^2-1)$ after the isomorphism removal | Upper bound $C d^{0.99}$ |
| Absolute critical mass after the same removal | $O(d^{109/60})$ |
| Discounted bare-pattern count at $z\ge5$ | $O(d^{1.99})$ |

There is also a criterion that counts column relations at the first location.
At minimum deficit, at least two of the eight copies have just one branching
column class. For each of these copies, either its two trees share a row or
all slots of both trees pair into a single external copy. If the source and
destination have costs $c$ and $c'$, exactly $4(c'-c)$ destination slots
pair outside the source. In particular, equal-cost copies pair onto each other.
Two distinct branching column classes share at most two copies. When they
share two, the other vertices lie on opposite sides of the shared chord.
[Copy partners and exact slot counts](../../roadmap/critical_first_regular_ears.lean) ·
[Shared chords](../../roadmap/critical_first_branch_faces.lean)

**Cost of filling in the rows.** For each prescribed column relation on the
sixteen original trees, there are at most $2^{256}16^{33}$ minimum row
extensions, independently of the tree sizes. A row represented in at least
three trees occurs at the roots of exactly four trees in two copies.
The relation on the sixteen known roots and at most 33 partner-tree choices
recover the rows. The sharper $16^{33}$ bound still applies when every
copy has disjoint rows.
[Exceptional roots and their partners](../../roadmap/critical_first_root_partners.lean) ·
[Uniform fixed-column count](../../roadmap/critical_first_root_circle_count.lean)

The six column choices can be paid from the calibrated second tree-cost
moment with a dimension-independent factor in the half-word row and column
sums. The removal budget also allows pairs with different root stem
lengths $a,b$. Strip the two root stems, count isomorphisms between the
remaining trees, and multiply by $2^{\min(a,b)}$. The unused factor
$2^{-|a-b|/2}$ is summable over stem lengths. This gives a positive budget
even for a word consisting of sixteen bare stems of different lengths.
Among affordable removals at minimum deficit, the proof minimizes the
largest surviving fixed-address fiber. At positive excess it minimizes the
discounted count. In particular it saves at least
$\min(N_5,\lfloor d^{4-p}\rfloor I')$ units per word, where $N_5$ is the
number of deficit-five patterns and $I'$ is the sum of the full-tree and
stripped-root matching budgets.
[Cost moment](../../roadmap/critical_first_branch_moments.lean) ·
[Root stems](../../roadmap/critical_first_stem_matchings.lean) ·
[Minimum selector](../../roadmap/critical_first_balanced_fibers.lean) ·
[Excess selector](../../roadmap/critical_first_excess_matchings.lean)

**The first minimum splits into four pairs.** For every native minimum pattern
and every Wick witness, each of the eight copies has a partner. Its slots
either stay within the copy or go to that partner. To find a pair, restrict
to the surviving copies. A shortest-arc argument finds a copy touching at
most one column represented in three or more survivors. It exchanges all
its external slots with one other survivor. Deleting these two preserves
the original mate involution on the remaining slots.
[Surviving arc](../../roadmap/critical_first_surviving_branch.lean) ·
[Reciprocity](../../roadmap/critical_first_sparse_copy_peeling.lean) ·
[Four-pair layout](../../roadmap/critical_first_minimum_pair_layout.lean)

Both copies of a pair have the same type. If their two constituent trees
are row-disjoint, every slot crosses to the partner. Otherwise their two
trees share both roots in a single row class, and no column represented
in both trees occurs outside the copy. In the dense case, only the two outer
boundary slots leave the copy. In the sparse case, only the two inner trace-seam
slots stay inside. The shared roots export two and six slots, respectively.
[Confined-row exclusion](../../roadmap/critical_first_confined_rows.lean) ·
[Interior dichotomy](../../roadmap/critical_first_root_interiors.lean)

For a fixed layout, the four local pair restrictions and the trace seams
determine the global row and column relations. A column that meets
multiple pair groups occurs in both copies of each group it meets. The
four local column counts sum to the global count plus exactly three. All
three cross-group identifications are already forced by the seams.
[Column gluing](../../roadmap/critical_first_mixed_pair_columns.lean) ·
[Global counting theorem](../../roadmap/critical_first_mixed_pair_count.lean)

Write $L$ for the following four-tree sum. For each ordered quartet, take
the largest number of distinct restrictions to that pair over the twelve
exterior trees, layouts and pair positions. Multiply by the quartet's four
original tree amplitudes and sum. For any selection of minimum patterns,
the absolute signed contribution is at most $4^8\,8!\,d^{-3}L^4$.
Thus $L=O(d^{99/400})$ suffices for the first minimum at $p=2.01$.
[Four-tree estimate and exponent](../../roadmap/critical_first_local_pair_mass.lean)

In fact $L$ is bounded uniformly. For a disjoint pair, the weighted
reconstruction count is at most $4\cdot468M_2^2$, where $M_2$ is the
calibrated second tree-cost moment. This estimate holds whatever the
other six copies do. For a dense pair the two trees match within each
copy. For a sparse pair the two source trees match the two partner trees
in one of the two possible orders. The shape isomorphisms determine all
rows and interior columns up to fixed root and boundary tables. The three
tree matchings together cost at most $3M_0^2$ before the table factor,
where $M_0$ is the ordered mass. Thus
$L\le 4\cdot468M_2^2+2^{1280}\cdot3M_0^2$. The calibrated estimates
give $M_0\le1$ and $M_2\le300000000$ on both samples. This proves the
$O(d^{-3})$ estimate for all first minima, including words that contain
all three pair types. A single dense copy can also be summed out for a
factor at most 16, leaving a fourteen-tree exterior sum.
[Disjoint pair](../../roadmap/critical_first_local_disjoint_capacity.lean) ·
[Dense pair](../../roadmap/critical_first_dense_pair_count.lean) ·
[Sparse pair](../../roadmap/critical_first_sparse_pair_count.lean) ·
[Three matching masses](../../roadmap/critical_first_aligned_quartet_mass.lean) ·
[Complete minimum](../../roadmap/critical_first_complete_minimum.lean) ·
[Fourteen-tree sum](../../roadmap/critical_first_dense_copy_extension.lean)

At $p=2.01$ the internal slack is $399/1600$ and the tree-cost cutoff is
$O(d^{401/4800})$. For a fixed positive base and total tree cost $R$,
the number of coarsenings with at most $j$ additional deficit is bounded by
$[64(1+R)]^{2j}$. The per-deficit dimensional discount sums this bound
geometrically. Coarsenings of genuine minima contribute
$O(d^{-9199/2400})$. At deficit five, each such coarsening keeps the row
relation and joins a single pair of column classes.
[One-column merge](../../roadmap/critical_first_minimum_coarsenings.lean) ·
[Physical summation](../../roadmap/critical_first_excess_coarsening_mass.lean)

For a fixed column relation and total tree cost $R$, every Wick-live
pattern at deficit $z$ needs at most $z$ free row addresses. The roots
are already known. Each further chosen row locates a pair of exceptional
rows through its Wick neighbor. At $z=5$ this reduces the row extension
bound from $K(1+R)^{10}$ to $K(1+R)^5$. At $p=2.01$ it raises the
allowable positive-excess column count from $O(d^{2771/2400})$ to
$O(d^{7547/4800})$. The discounted test retains a net factor at most
$C d^{-397/1600}$ per further unit of deficit.
[Root and neighbor count](../../roadmap/critical_first_excess_root_rows.lean) ·
[Calibration](../../roadmap/critical_first_root_rows_window.lean)

At deficit five, take the classes in each copy that occur in both of its
trees and also in an outside tree. Give each of these row classes weight two and each
column class weight one. A fixed column relation has
at most $K(1+R)^2$ row extensions if all eight weights equal two, and at
most $K(1+R)^3$ if at least seven equal two. A weight-four interface
forces the other seven to have weight two. Four powers suffice whenever
at most two copies have a nonroot shared row, or the pattern has at least
three nonroot middle rows. This gives the four-power part a column
allowance of $O(d^{7948/4800})$. To require the full five-power bound, a
pattern must have at most two nonroot middle rows and at least three
copies sharing a nonroot row. At each such copy the interface weight is
three and the unique externally shared column is either the seam or the
common label of both outer boundary columns. At every deficit above five,
the existing nine tree-cost powers per unit of excess absorb all row extensions,
so the higher-deficit column series by itself has the full
$O(d^{1.99})$ allowance.
[Column transfer by deficit](../../roadmap/critical_first_interface_column_transfer.lean) ·
[Interface weights](../../roadmap/critical_first_excess_copy_interface.lean) ·
[Row extension bounds](../../roadmap/critical_first_excess_interface_rows.lean)

On each word the product of the sixteen tree costs multiplies the
full-tree and stem matching budget. The calibrated second moment of tree
cost bounds the total contribution even after including every coarsening
of the matched bases. A finite maximizing selector spends this additional
budget on the remaining patterns with the largest total discounted orbit
weight. At every positive deficit the cost-weighted estimate also pays for
nineteen column addresses on every matched word, and thirty-four when the
sixteen costs are equal. On constant words of growing trees the improvement
factor in the matching budget tends to infinity.
[Cost-weighted matching removal](../../roadmap/critical_first_costed_excess_matchings.lean) ·
[Additional addresses](../../roadmap/critical_first_costed_column_tier.lean)

The matching budget grows with the deficit. At deficit $5+j$, define
$r_j=\lfloor(7546+4399j)/401\rfloor$. For each fixed $j$ and all sufficiently
large dimensions, a matching pays for up to $r_j$ ordered cuts or up to
$2r_j+1$ exceptional interior occurrences in the paired-column count.
At deficits five, six, and seven the cut allowances are 18, 29, and 40.
The actual selector computes the last affordable tier from the word and
retains that tier's allowance at all higher deficits. The last affordable
tier tends to infinity uniformly over supported words in both families.
[Paired interior count](../../roadmap/critical_first_paired_column_exceptions.lean) ·
[Adaptive removal](../../roadmap/critical_first_excess_column_tiers.lean)

For any fixed branching arity, branching height and location, the trees
whose individual stems have length at most $\lceil720\log d\rceil$ contribute
at most $d^{-p}$ in absolute mass to each eighth-moment sector, for every
$p<3$. The bound also applies to arbitrary subsets of those diagrams.
There is a uniform version for growing parameters. Write $k=8(n+2)$ for
the number of tree positions, $N$ for the maximum number of nodes at the
given arity and height, and $T=\lceil720\log d\rceil$. It suffices that
the arity and $kN$ are at most $T$ and that
$[1+(1+2N)k+2404]\log(1000(T+1))\le(3-p)\log d$.
[Absolute moment bound](../../roadmap/critical_activation_bounded_branching.lean)

For a fixed positive deficit $z$, the estimate has a stronger form. The
sum of the absolute coefficient-weighted overlaps is at most

$$
 B_z d^{1-z}\biggl(4\sum_t |f(t)|(15/16)^{\operatorname{cost}(t)}\biggr)^k .
$$

It applies to every proper finite support with aspect at most $3/4$ and
has no tree-cost cutoff. For the calibrated coefficients restricted to
branching arity $a$ and height $h$, the sum over one tree is at most
$[80(a+1)]^N$, uniformly in every stem length cutoff. This gives
$O(d^{-3})$ at minimum deficit for fixed branching and location.
[Fixed-deficit estimate](../../roadmap/critical_geometric_deficit.lean) ·
[Stem sum](../../roadmap/critical_geometric_stems.lean)

There is a uniform bound in terms of the actual vertex count $V$ summed over
the word, including leaves and ignoring vertical stem lengths. At fixed
positive deficit $z$ the absolute mass at $V\le N$ is
$O(400^N d^{1-z})$ without any restriction on word length, arity or
stem length. With logarithmically capped stems, summing all deficits in
the eighth moment costs $O(400^N d^{-3})$ for
$N\le\lceil720\log d\rceil$. Thus every capped signed eighth sum can
drop all words with
$V\le\lfloor(0.99/\log 400)\log d\rfloor$ at cost $O(d^{-2.01})$,
uniformly in the location and the selected subset of diagrams.
[Vertex count and signed remainder](../../roadmap/critical_collision_vertex_count.lean)

Long stems can also pay for unrestricted branching. If $R$ is the decorated
cost of the whole word, the fixed-deficit charge can instead be taken to be
$1024^V(30/31)^R$. In particular, the entire family with $R\ge220V$ has
absolute mass $O_z(d^{1-z})$ at fixed $z$, including $O(d^{-3})$ at
minimum deficit. The estimate has no upper cutoff on $V$ or $R$.
The same family contributes at most $2d^{1-q}$ summed over all deficits
from $q$ to any finite cutoff when the words additionally satisfy
$[2\,\mathrm{fixedWordCoreBase}(R)]^z\le(15/14)^R$ at their own deficit $z$.
[Stem density estimate](../../roadmap/critical_collision_stem_density.lean)

The absolute coefficient sum grows when branching height increases. In a
complete binary tree with $I$ forks, give each vertex a stem length between
zero and fifteen. At a cutoff containing these decorations, their combined
discounted absolute coefficient is at least $A|b_0|(A^2|b_0b_2|)^I$, with
$A>9$. On both calibrated families, eventually $|b_0|\ge1/6$ and
$|b_2|\ge1/9$, so the factor per fork exceeds $3/2$. Choosing the largest binary tree
fitting the retained size $S$ gives the eventual lower bound
$(3/2)^{\lfloor S/64\rfloor}$ on the full discounted absolute sum, on
both samples. Using this sum for unrestricted branching loses the required
dimension bound.
[Finite family and calibrated coefficient bounds](../../roadmap/critical_binary_decorations.lean)

The vertical scalar reduces to a polynomial pairing of the original Gaussian
sample with the native trees and their wrapped stems. Its required bound is
$O(d^{1/5})$ with probability tending to one. This scalar reduction holds
independently of the transverse estimate. A direct energy bound proves
$O(d^{1/2+\eta})$ for every $\eta>0$ on both calibrated samples.
[Unconditional scalar estimate](../../roadmap/critical_vertical_scalar_energy.lean) · [Native scalar test](../../roadmap/critical_vertical_native_score.lean)

For the signed vertical path, a source word of cost greater than $L+1$ has
zero mean against a centered inverse path of length $L$. A cross moment of
two such source scores is zero if their tree costs differ by more than
$L+L'+2$, where $L,L'$ are the path lengths. For the full native scalar this
gives an exact second moment equal to $d^{-2}$ times a signed sum over
pairs of effective row counts differing by at most $2L+2$. The cost of a
wrapped stem includes its added root and its depth. An upper bound
$O(d^{12/5-\eta})$ for that sum with any fixed $\eta>0$ suffices for the
vertical scalar estimate. Its size within that range remains open.
[Same-sample path moments](../../roadmap/critical_vertical_path_mean.lean) ·
[Full second moment and probability bound](../../roadmap/critical_vertical_native_band.lean)

The two physical incidence tables of a nonzero cross moment must agree
outside at most $2L+2$ sample rows after labeling. In particular, both
effective row counts and leaf counts differ by at most $2L+2$. Divide each
coordinate into intervals of width $2L+3$. The second moment is bounded
by four times the sum of the within-cell second moments of the signed
scores. All cells except the one containing the origin have zero mean.
[Table compatibility](../../roadmap/critical_vertical_table_match.lean) ·
[Cost and leaf cells](../../roadmap/critical_vertical_cost_leaf_blocks.lean)

For the vertical scalar the entire sum of wrapped source stems at depths
$\ell\ge\lceil4\log d\rceil$ has Frobenius second moment at most $512^2$.
Its scalar error is $O(d^\eta)$ with high probability for every fixed
$\eta>0$ on either calibrated sample. This holds in the inverse-free
polynomial test as well. The remaining cell estimate uses the source and
the shorter wrapped stems. It requires their unnormalized cell energies
to sum to $O(d^{12/5-\eta})$ for some $\eta>0$. Here $L$ is still the
inverse path length.
[Deep-stem estimate](../../roadmap/critical_vertical_deep_stems.lean) ·
[Short-stem criterion](../../roadmap/critical_first_root_rows_window.lean)


The scalar test also permits a unit terminal vector and an inverse
polynomial of degree $\lceil\log d\rceil$. This replacement changes the
normalized short-stem scalar by at most $2000d^{1/5}$ with probability
tending to one. In an entry tested against a polynomial on the old rows
$S$, summing over $k$ distinct fresh internal rows replaces their chain by
one Gram edge times $(m-|S|)_{\underline{k}}(2/d^2)^k$. This factor is at
most $0.5001^k$ on both calibrated families. The exact remaining sum
contains paths that revisit an internal row or enter $S$.
[Unit-terminal scalar](../../roadmap/critical_vertical_unit_path.lean) ·
[Fresh chains and signed returns](../../roadmap/critical_vertical_unit_terminal.lean)

The original marked fourth trace has lower bound $c/[d(1+T)^{12}]$. At
the logarithmic cutoff it exceeds every fixed multiple of $d^{-p/2}$
for $p>2$. [Fourth-trace lower bound](../../roadmap/critical_calibrated_marked_floor.lean)

## Distance to the goal and four assignable estimates

The certificate assembly is checked. The original endpoint still uses six
estimates. For activation, the random collision on trees of logarithmic cost is controlled at every
positive location below dimension. At full tree size, centered backtracking
is controlled at the first location. The open low-level estimate concerns
the first nonbacktracking term and a frequency-restricted signed sum at later
locations. For escape, only deficit two can require a signed estimate when
$1/11\le\kappa<1/7$. At $1/7\le\kappa<1/6$ deficits two and three can both require one.
The sums retain terms with a long tree and a bounded common suffix in each
of the four copies. Deficit four has summable absolute fourth roots on every
internal schedule. The window theorem also requires the simultaneous low-level
estimate and two vertical estimates. At the quarter schedule the explicit
signed deficit-two sum has summable fourth roots, which proves horizontal escape.
[Two-deficit window implication](../../roadmap/critical_escape_centered_head_payment.lean) ·
[Quarter-schedule word estimate](../../roadmap/critical_quarter_word_bound.lean)

The witness reaches levels of order $K$ for activation and $K\log d$ for escape.
[Residual operator theorem](../../roadmap/critical_nonback_geometry_deep.lean) ·
[Audit](../../scripts/check_critical_window.lean)

There is also a checked route through four explicit hypotheses.
`criticalWindow_of_four_tasks` takes the following four proofs on both
calibrated samples, for each $0<\tau\le 1/4$, and yields both limits for
every external $\varepsilon>0$. Here $D=12K+2$, $J$ is the terminal escape
level, and $E_s$ is the full horizontal collision at level $s$.
[Four-task theorem](../../roadmap/critical_window_tasks.lean)

| Independent task | What a proof must deliver |
|---|---|
| [LowLevelTail](../../roadmap/critical_mixed_leaf_fresh.lean) | For each $1\le s\le2D$, show $\Pr(\lVert E_s\rVert>d^{-1/2+\tau/8}/8)\le d^{-2}$, eventually and uniformly over $s$. This covers the activation sum and supplies all three Gram tests on the upper sample. |
| [EscapeLevelTail](../../roadmap/critical_mixed_leaf_fresh.lean) | For each $2D<s<J$, show $\Pr(\lVert E_s\rVert>1/(32J))\le d^{-2}$, eventually and uniformly over $s$. This block has the larger radius needed for escape. |
| [TransverseBaseTask](../../roadmap/critical_vertical_tasks.lean) | Put $Y=\Pi^\perp I$ and let $B$ be the vertical base matrix. Bound the trace-free part of $B-\operatorname{proj}_{\mathbb R Y}B$ in operator norm by a deterministic $o(K^{-3})$ with probability tending to one. |
| [ReferencePairingTask](../../roadmap/critical_vertical_tasks.lean) | For the raw signed convolution $R$, the source matrix $H$, and the aspect ratio $\gamma$, show $\lvert\langle Y,R+(1-\gamma)^{-1}H\rangle_F\rvert\le M d^{\tau/4}$ with probability tending to one for a fixed $M$. All three matrices use the same sample. The Schur correction has already been bounded. |

There is a weaker first-location hypothesis in `criticalWindow_of_residual_contact_tasks`.
Put $r=d^{-1/2+\tau/8}$. At the first location it suffices to bound the
operator norm of the signed sum of the following two fields by $r/16$ with
probability tending to one on each calibrated sample.

1. Tree pairs with disjoint occupied cells, no shared sample row, and exactly one extra shared column.
2. Tree pairs with an occupied cell in common and at least one extra shared column.

Both fields carry the original terminal amplitudes and the nonbacktracking
restriction. The norm of the difference between their sum and the full first
collision is at most $r/16$ with probability tending to one. At locations
$2\le s\le 2D$ the remaining frequency-restricted difference has budget
$r/256$ at failure probability $1/(16d^2)$. Escape and the two vertical
tasks use the bounds in the table. Thus the first-location estimate can
use any vanishing failure probability and retain cancellation between its
two signed fields.
[Two-field endpoint implication](../../roadmap/critical_window_first_contacts.lean) ·
[First and later probability budgets](../../roadmap/critical_mixed_leaf_fresh.lean) ·
[Collision-to-core coupling](../../roadmap/critical_glue_index.lean)

The horizontal tasks ask for a bound at each location before summing. This
can cost cancellation between locations. The original signed-sum path below
remains available if those individual bounds prove too strong. The two
vertical jobs preserve the signed scalar cancellation on the same sample.

### What is proved for the low-level collision

- On each calibrated sample, fix $0<\eta\le1/4$ and a failure exponent
  $A\in\mathbb N$. Keep the actual signed coefficients on trees of cost
  at most $\lfloor(\eta/100)\log d\rfloor$. With probability at least
  $1-d^{-A}$, their random collision has operator norm at most
  $d^{-1/2+\eta}/16$ simultaneously for **every** $1\le s<d$. The marked
  trace moment covers $s+2\le d^{\eta/100}$. At larger locations the short
  coefficient family has squared mass strictly below one. Its geometric
  decay in the word length controls the product, forward chain and exact
  finite backtrack. [Marked trace bound](../../roadmap/critical_horizontal_polynomial_levels.lean) ·
  [All-location theorem](../../roadmap/critical_remainder_first_mean.lean)
- At every $1\le s<d$ simultaneously, restricting each tree to height and
  individual stem length at most $\lceil720\log d\rceil$ changes the full
  collision by at most $5d^{-16}$ outside a single event of probability
  $22d^{-17}$ or less. Broad trees can still have large total cost inside
  this restriction. [Height and stem truncation](../../roadmap/critical_fluctuation_level_upper.lean)
- For the original low-level task, set $\eta=\tau/16$. The matrix
  `remainingLowCollision` is the capped recurrence with the controlled
  short-cost random collision subtracted at $s+2\le d^{\eta/100}$.
  A per-location bound of $d^{-1/2+\tau/8}/32$ with failure at most
  $1/(4d^2)$ for this explicit remainder suffices. At $s$ of order $K$,
  the $(s+2)^{23}$ factor in the current marked count already exceeds $d$,
  even when the tree cost is zero. Controlling this later block requires
  a sharper count or cancellation. [Remainder and counting obstruction](../../roadmap/critical_fluctuation_level_upper.lean)

- On either calibrated sample, write $R_s$ for `remainingLowCollision`.
  In the product at location $s$, keep tails with total cost at most
  $B_s=2Ms+3840(C+1)K$, where $M=300000000$ bounds the second cost
  moment and $C$ is the witness cutoff. Apply exactly the same selection
  to the outgoing chain. Fresh concatenations then cancel on every
  sample. The resulting matrix $T_s$ is the signed sum of nonfresh
  collisions, less the selected preceding chain and the original short
  random subtraction. Every word in its nonfresh sum has cost $O(K)$ for
  $1\le s\le2(12K+2)$. The discarded squared word mass is at most
  $d^{-80}$. On one event of probability at least $1-10d^{-15}$,
  $\lVert R_s-T_s\rVert\le5d^{-12}$ for every $1\le s<d$. For
  $1\le s\le3840$ the two matrices agree pointwise.
  [Squared word mass](../../roadmap/critical_remainder_word_mass.lean) ·
  [Samplewise cancellation](../../roadmap/critical_remainder.lean) ·
  [Simultaneous bound](../../roadmap/critical_remainder.lean) ·
  [Exact initial block](../../roadmap/critical_fluctuation_first_high_tail.lean)
- Every nonfresh term in $T_s$ has zero entrywise mean for $s\ge2$, and
  $\mathbb E T_s=0$ there. At $s=1$ the mean is scalar with operator norm
  at most $(1+7M)/d+20/d^{80}$. The outstanding low-level estimate is
  $\Pr(\lVert T_s-\mathbb E T_s\rVert>d^{-1/2+\tau/8}/128)\le1/(8d^2)$,
  uniformly per location up to $2(12K+2)$. Lean proves that this estimate
  implies the original `LowLevelTail`.
  [Nonfresh means](../../roadmap/critical_fluctuation_profile.lean) ·
  [First bias](../../roadmap/critical_remainder_first_mean.lean) ·
  [Centered remainder and transfer](../../roadmap/critical_fluctuation_profile.lean)

At the first location, the centered remainder is exactly the sum of the
nonbacktracking difference and the centered backtracking difference. For the
latter, both filters act on the same Gaussian sample and include trees up to
their actual cutoffs. For some fixed $B>0$ and all sufficiently large $d$,
its operator norm exceeds $B d^{-3/4}$ with probability at most $1/(16d^2)$.
In the twelfth moment, any replica with no sample row shared with another
replica cancels by centering. Covering all twelve replicas requires at least
six repeated row labels. Weighting each tree by its cost gives a diagonal
twelfth moment at most $C/m^6$ independently of the tree-size cutoff. The
operator estimate then follows by a union bound over the $d$ diagonal entries.
[Row repetitions](../../roadmap/critical_glue_block_sampling.lean) ·
[Centered twelfth moment](../../roadmap/critical_nonback_geometry_asymmetric_count.lean) ·
[Cost-weighted sum](../../roadmap/critical_nonback_geometry_asymmetric_count.lean) ·
[Operator bound](../../roadmap/critical_fluctuation_first_high_tail.lean)

**First-location nonbacktracking.** Let $N$ be the capped-minus-short
nonbacktracking difference, and fix the moment
$T_p=\mathbb E\operatorname{tr}((NN^\top)^p)$. Its Wick expansion has
$2p$ ordered pairs of trees. On every surviving diagram each pair contains
at least one tree above the logarithmic cutoff and both trees pass the cap.
Let $R$ be the total cost of the trees and $z$ the dimension deficit of the
diagram. Two parts of this signed sum have unconditional bounds on both
Gaussian samples for sufficiently large $d$.

- All diagrams with $R\le10(z-p)$ contribute at most $4d^{1-p}$ in
  absolute mass, up to the full witness cutoff. A word with $k$ trees admits
  at most $(z+1)2^{5R}(4k)^{4R}(4R+1)^{\lfloor R/2\rfloor+z}$ diagrams at
  deficit $z$. Given the sample-row partition, a Wick partner is specified by
  its destination tree and one of four slots. The partners force a quotient
  of the coordinate labels. The count charges only the further identifications
  to the excess over this quotient. The full-support mass bound holds
  uniformly for $1\le k\le d^{\tau/24}$.
  [Counting proof](../../roadmap/critical_nonback_deficit_mass.lean) ·
  [Full-witness mass](../../roadmap/critical_nonback_geometry_deep.lean)
- For $0<\eta\le1/4$, keep trees of individual cost at most
  $\lfloor d^{\eta/100}\rfloor$ whose marked quotient has total unmatched
  tree cost at most $z\lfloor(\eta/100)\log d\rfloor$. Their absolute
  contribution is at most $2d^{1+(\eta-1)p}$. Paired trees may exceed the
  logarithmic cutoff. [Marked count](../../roadmap/critical_remainder_first_mean.lean) ·
  [Calibrated trace estimate](../../roadmap/critical_nonback_cell_lift.lean)

Lean defines the signed sum outside the union of these two families as
`firstResidualTrace`. With $\eta=\tau/8$, take an even $p$ with $p\eta\ge5$.
The one-sided bound $\texttt{firstResidualTrace}\le d^{2+(\eta-1)p}$ suffices
for the original first-location operator tail. At every positive location,
there is also an absolute trace estimate for diagrams of total cost
$R\le A K$ and $9R\le10(z-p)$, for each fixed $A$. This latter estimate is
uniform in the number of trees. [Signed first-location task](../../roadmap/critical_glue_index.lean) ·
[All-location estimate](../../roadmap/critical_nonback_geometry_deep.lean)

At the matrix level, write $h$ for the number of sample rows shared by the
two trees and $k$ for their common column labels beyond the mandatory glue.
If the two trees use disjoint Gaussian cells, **every pair with
$5h+2k\ge10$ can be discarded**. For every fixed $\eta>0$ and all sufficiently large $d$, the operator norm of
the sum discarded from $N$ is at most $d^{-1/2+\eta}/1024$ outside an event
of probability $1/(64d^2)$, on either Gaussian sample and at the full tree cutoff.
For the more heavily repeated pairs ($h+k\ge64$, or $h=0$ and $k\ge48$),
the sharper error is $2d^{-3}$ with failure at most $2d^{-9}$.
[Matrix estimate](../../roadmap/critical_glue_index.lean) ·
[Large-repeat estimate](../../roadmap/critical_nonback_cost_contact.lean)

The count behind this bound is independent of the tree cutoff. At fixed
Hermite array and matrix entry, the sum of the orbit weights is at most
$32\cdot 2^{8h+4(k+3)}$. A shared sample row has total Hermite degree eight.
Marking its right-owned cells reconstructs the two trees on separate copies
of that row. The common glue lies within two incidence steps of the source
column, leaving at most 32 choices. Each extra row identification costs
$O(d^{-5/3})$ and each extra column identification costs $O(d^{-2/3})$.
The squared Frobenius energy in a fixed class is consequently
$O_{h,k}(d^{1-(5h+2k)/3})$. For $(h,k)=(1,3),(2,0),(0,5)$, keep the
actual costs of the two trees when counting identifications. Summing their
squared costs against the retained coefficients improves each of those
three energies to $O(d^{-3})$.
[Weighted fiber count](../../roadmap/critical_nonback_cost_contact.lean) ·
[Gaussian energy](../../roadmap/critical_nonback_cost_contact.lean) ·
[Witness prices](../../roadmap/critical_nonback.lean) ·
[Two-tree cost bound](../../roadmap/critical_nonback_cost_contact.lean)

The disjoint-cell part of the surviving matrix has seven possible repeat
counts. They are $h=0$ with $1\le k\le4$ and $h=1$ with $0\le k\le2$. Pairs sharing an occupied Gaussian cell also survive. When
$k=0$ this overlap is exactly one first-Hermite cell in the glue column.
The signed matrix splits into a second-Hermite field and a contracted field
with coefficient $1/d$, together with the remaining pairs. The squared norms
of those two terms for each labeled pair are respectively two times and one
times the product of the two tree norms, including the contraction coefficient.
The two fields are orthogonal in Gaussian expectation, entry by entry. Each contracted array
has a unique row of degree six and an empty glue column. Fix the two trees
of costs $s,t$ and all labels other than the glue. Exactly $d-2(s+t)$
placements of the erased glue give the same signed amplitude, matrix entry
and contracted array. Summing over a single representative of each such orbit
gives the original contracted field with coefficient $(d-2(s+t))/d$.
At full witness size this factor eventually lies between $1-d^{-3/4}$ and $1$.

[Branch orthogonality](../../roadmap/critical_nonback_geometry_contracted.lean) ·
[Exact glue multiplicity](../../roadmap/critical_glue_fiber_unit_tail.lean) ·
[Signed sum over representatives](../../roadmap/critical_glue_fiber_unit_tail.lean)

Write $h$ for the number of shared sample rows and $R$ for the sum of the two
tree costs. On both calibrated schedules the contracted glue terms with
$h\ge3$ have squared Frobenius energy $O(d^{-4})$ and the quadratic glue
terms with $h\ge2$ have energy $O(d^{-3})$. These bounds apply to the full
retained tree cutoff, including cross terms between different labels.
With $h\ge2$, replacing the contracted orbit fraction by one changes the
signed matrix by at most $O(d^{-3/4})$ outside probability $1/(256d^2)$.
[Calibrated energies](../../roadmap/critical_glue.lean) ·
[Full-cutoff tails](../../roadmap/critical_glue.lean) ·
[Unit-coefficient error](../../roadmap/critical_glue_fiber_unit_tail.lean)

For the contracted glue class with one shared row, an exact column average isolates the two endpoints. At fixed $R$,
choose $\ell=2+\lfloor(d-2)/(4R)\rfloor$ columns. Retain both endpoint
columns in this block and require every other occupied column to lie outside.
Each original summand occurs in exactly $\binom{d-2R}{\ell-2}$ such blocks.
The operator norm of the original signed matrix is consequently at most
$32R^2$ times their mean operator norm. Given the outside columns, each
block entry off the diagonal is $\sum_s v_{si}v_{sj}K_s$ with the same
weights $K_s$ for all pairs of distinct block columns. The diagonal vanishes.
Pinning both endpoints and their shared row gives
$\mathbb E\sum_s K_s^2=O(1)$ and $\mathbb E K_s^2=O(1/m)$.
The weights have Hermite degree $4R-4$. Their higher moments, a conditional
Gaussian operator estimate, and the exact block average give
an inverse-square failure bound on the original sample.
[Reconstruction](../../roadmap/critical_glue_block_projection.lean) ·
[Pinned kernel energy](../../roadmap/critical_glue_kernel_cost_energy.lean) ·
[Kernel moments](../../roadmap/critical_glue_root_cost_tail.lean) ·
[Conditional operator estimate](../../roadmap/critical_glue_kernel_cost_energy.lean) ·
[Transfer to the full matrix](../../roadmap/critical_glue_kernel_cost_energy.lean)

For every fixed $\eta>0$ and fixed $L,B>0$, the signed sum in each range
below has operator norm at most $d^{-1/2+\eta}/L$ outside probability
$1/(B d^2)$, eventually in $d$. These are estimates on the sum over costs.

| Glue branch | Shared rows | Total costs covered |
|---|---|---|
| Contracted | $h\ge3$ | All retained costs |
| Contracted | $h=2$ | $R\le d^{\min(\eta/100,1/100)}$ for $\eta>0$. The logarithmic range $256^{4R}\le d^{1/4}$ also holds at $\eta=0$. |
| Contracted | $h=1$ | $(64q)^{4R}\le d^{3\eta/4}$ for any integer $q>16/((3\eta/4)/8)$ |
| Quadratic | $h\ge2$ | All retained costs |
| Quadratic | $h=1$ | $(64q)^{4R}\le d^\eta$ with $q=1+\lceil3/\eta\rceil$ |

[One-row contracted tail](../../roadmap/critical_glue_full_operator.lean) ·
[Polynomial two-row tail](../../roadmap/critical_glue_two_full_decay.lean) ·
[Logarithmic two-row and quadratic tails](../../roadmap/critical_nonback_geometry_contracted.lean)

For $1/8\le\tau\le1/4$ and $\eta=\tau/8$, the one-row contracted
estimate covers every integer total cost through
$\lfloor\tau\log d/600\rfloor$. The earlier short-pair subtraction used
a per-tree threshold $\lfloor\tau\log d/1600\rfloor$. For large $d$ the
new range includes cost pairs with both tree costs above that threshold.
This comparison concerns the cost predicates. Whether a given tree pair
has a nonzero signed amplitude depends on its labels and coefficients.
[Cost comparison and explicit witness](../../roadmap/critical_nonback_geometry_contracted.lean)

For the stronger inverse-square marginal test, at $\eta=\tau/8$ the four residual first-location fields are the seven
disjoint-cell classes, the occupied-cell overlaps with an extra shared
column, the one-row quadratic glue above its cost limit, and the one- or
two-row contracted glue above the respective cost limits. A radius of
$d^{-1/2+\eta}/16384$ and failure probability $1/(1024d^2)$ for each of
these four fields, together with the later-location bound, suffice for
the low-level task. At this failure rate the two-row contracted field
also meets the critical radius through $R\le d^{\tau/800}$, and the
full two-row field has norm $O(d^{-\tau/1600})$.
[Polynomial-cost critical radius](../../roadmap/critical_glue_two_full_decay.lean) ·
[Full-cost inverse-square bound](../../roadmap/critical_glue_two_full_decay.lean) ·
[Residual masks and low-level implication](../../roadmap/critical_glue_two_full_decay.lean) ·
[Large-cost bound](../../roadmap/critical_nonback_geometry_contracted.lean)

### Full tree costs at the first location

On either witness, let $G$ be the signed contracted glue field with exactly
one shared row. For every fixed $\theta>0$, its squared operator norm has
expectation $O_{\theta}(d^{-1+\theta})$. This holds for every deterministic
mask invariant under row and column permutations within this class and
every signed tree-pair amplitude bounded in magnitude by the product of the
retained coefficients. Consequently $\lVert G\rVert\le d^{-1/2+\eta}/L$
with failure probability at most $d^{-\eta/2}$ for every fixed $\eta,L>0$,
eventually in $d$, over the entire retained tree range.
[Full operator estimate](../../roadmap/critical_glue_full_operator.lean) ·
[Signed dyadic summation](../../roadmap/critical_glue_full_sum.lean)

For a band of total costs between $R/2$ and $R$, reserve a block of about
$d/R$ columns. The conditional Gram estimate has a variance term and a
term for the largest squared root weight. The variance sum has expectation
$O(R^{-2})$. After removing the endpoint columns, each given root row enters
with Hermite degree four. Reconstructing the root weights from clean row
blocks gives $\mathbb E\max_s K_s^2=O_\delta(d^\delta/(mR))$ for every
$\delta>0$. Counting the clean column blocks with their actual multiplicities
reconstructs the original signed band at a factor $O(R^3)$ in the squared
norm. At the actual block width these bounds give a second moment
$O_\delta(d^{-1+3\delta})$ uniformly across bands. Summing the
$O(\log d)$ bands costs at most a squared logarithm.
[Root-row maximum](../../roadmap/critical_glue_row_structure_average.lean) ·
[Column reconstruction](../../roadmap/critical_glue_full_sum.lean) ·
[Band energy](../../roadmap/critical_glue_full_sum.lean)

The entire quadratic glue field and all contracted terms with at least two
shared rows already have Frobenius squared energy $O(d^{-1})$ or better.
Six of the seven remaining disjoint-cell contact classes also have this
bound. Markov's inequality at $d^{-1/2+\eta}/L$ pays for all of them at
the single first location.
[Glue probability estimate](../../roadmap/critical_glue.lean) ·
[Six disjoint-cell classes](../../roadmap/critical_occupied_leading_energy.lean) ·
[Full-cost coupling to the two fields](../../roadmap/critical_occupied_leading_energy.lean)

For the field with an occupied cell in common, fix the matrix endpoints, the
resulting Hermite array, $h$ shared rows and $k$ extra shared columns. The sum
of the orbit weights for terms with no Wick contractions is at most
$32\cdot 3^{8h}2^{4(k+3)}$. Their squared Frobenius energy is $O(d^{-2})$.
With one contracted pair the marked row has degree six and only its column
must be specified. The squared Frobenius energy of that field is $O(d^{-1})$.
[Orbit count](../../roadmap/critical_occupied_leading_energy.lean) ·
[Energy with zero or one contracted pair](../../roadmap/critical_occupied.lean)

Let $X$ be the signed field with exactly two contracted pairs on different
sample rows. The observed Hermite array identifies the two rows by their
degree six. Choosing their two columns determines the uncontracted array,
and the second shared row contributes a factor $O(d^{-5/3})$ in the label
count. On both calibrated samples, summing over all retained tree costs
and repeat counts gives $\mathbb E\lVert X\rVert_F^2=O(d^{-5/3})$.
Consequently $\Pr(\lVert X\rVert_{\rm op}>d^{-1/2}/L)=O(L^2d^{-2/3})$
for fixed $L>0$. The remaining signed first-location task combines the
off-diagonal one-extra-column field with occupied terms having either two
pairs on the same row or at least three pairs. The combined endpoint also
requires the later low locations, the unpaid signed escape terms at deficits
two and three at or above their respective degree cutoffs, and the two vertical
estimates. These hypotheses imply the two-sided window for every $\varepsilon>0$.
[Two-row energy and tail](../../roadmap/critical_occupied_two_rows.lean) ·
[Reduced first-location task and window implication](../../roadmap/poincare_reductions.lean)

At every contraction order $p$, a fully erased sample row consumes four Wick
pairs. If $r$ used rows and $c$ unpinned columns vanish from the Hermite array,
then $4r\le p$ and $2c\le p+1$, hence $2r+c\le p$. On samples with $m\le d^2$,
the label choices for these erased rows and columns cost at most $d^p$. The
remaining problem includes assigning contractions to labels still visible in
the array and bounding the signed sum over those assignments.
[Hidden-label bound](../../roadmap/critical_occupied_two_rows.lean)

For the remaining centered fluctuation, let $N_T(w)$ count the trees of
cost greater than $T$ in a tail word of length $j$. Let $B_T(w)$ count
trees whose root has more than $T$ children. Put
$\delta_T=1/[18432(T+1)^3]$. A multiscale estimate removes the signed
contribution of every word violating one or more of these restrictions:

- $N_T(w)<2Mj/(T+1)^2+82\log d$ for every integer $0\le T<d$.
- $B_T(w)<2050j/(T+1)^3+82\log d$ whenever $10000(T+1)\le K$.
- $B_T(w)>\delta_Tj/4$ whenever $10000(T+1)\le K$ and
  $\delta_Tj\ge328\log d$.

The corresponding operator error is at most $3d^{-12}$ simultaneously
at all $1\le s<d$, outside probability $6d^{-15}$. This includes the
nonfresh collision and the preceding-level subtraction with its own
length. At $j$ of order $K$, taking $T$ of order $(K/\log d)^{1/3}$
with a sufficiently small fixed prefactor forces order $\log d$ large
branching roots. The two root counts use matching inverse-cube estimates for squared
activation coefficients on high Chebyshev modes. The total-cost count uses
the bounded second tree-cost moment. [Activation band](../../roadmap/critical_fluctuation_level_roots.lean) ·
[Lower arity bound](../../roadmap/critical_fluctuation_level_upper.lean) ·
[Upper arity bound](../../roadmap/critical_fluctuation_level_upper.lean) ·
[Operator estimate](../../roadmap/critical_fluctuation_profile.lean)

The reduced low-level task is explicit. Take the nonbacktracking difference
at $s=1$. At $2\le s\le2(12K+2)$, sum the nonfresh joins on words obeying
the total-cost and frequency bounds, then subtract the preceding chain with
the same restrictions at its own length. A per-location
operator radius $d^{-1/2+\tau/8}/256$ and failure probability $1/(16d^2)$
for these matrices imply `LowLevelTail` on either witness. Centering vanishes
exactly at these later locations, and the short-cost correction is already
within the error budget. [Reduction](../../roadmap/critical_nonback_geometry_deep.lean)

For the finite backtrack on the retained input, one quadratic polynomial
in the total child cost captures all low levels $s\ge2$ to radius
$d^{-1/2+\eta}/128$ with per-location failure at most $1/(16d^2)$.
An affine polynomial reaches the same radius simultaneously with failure
at most $2(12K+2)/(16d)$. Its two coefficients are $O(1/d)$. The
cost-marked chain is exactly a sum of single-row deletions. Bounding its
signed forcing term would control its propagation. The ordinary chain
contributes $O(K/d)$ on the spectral and cumulative-collision conditions
used for escape. [Finite backtrack](../../roadmap/critical_remainder_backtrack.lean) ·
[Same-sample row-deletion identity](../../roadmap/critical_fluctuation_rows_entry.lean)

For a specified off-diagonal entry and a deterministic spectral parameter on
the enlarged edge, the difference between the full propagated collision and
its conditioned bilinear kernel has expected absolute value
$O(\sqrt{(1+\log K)/d})$. This covers both singly fluctuating endpoint rows
and their product. The kernel, random spectral evaluation and operator norm
still require control. [Propagated entry estimate](../../roadmap/critical_fluctuation_rows_entry.lean) ·
[Entry probability](../../roadmap/critical_vertical_polynomial.lean)

### Smaller starting points

- **One cost and one moment order (done).** `ShortCollision.PaidCostFiberBound` is proved
  ([`paidCostFiberBound`](../../roadmap/critical_nonback_deficit_mass.lean)) by grouping words at a fixed cost $R$. Lean already bounds each diagram's
  label factor and sums a successful fixed-cost bound over $R$. The
  [precise counting task](#a-bounded-counting-task) gives the normalization.
- **The first location.** The signed nonbacktracking trace task above handles
  the removed diagrams at full size. An earlier trace expansion treats both
  random terms together.
  After the paid diagrams, the surviving signed
  contribution at trace order $2p$ splits into diagrams of minimum deficit
  $z=p$ and diagrams of excess deficit $z>p$ whose excess is insufficient to
  pay the count. The two sums are `minimumDeficitSum` and `unpaidExcessSum`.
  A proof can start with the minimum-deficit diagrams at $s=1$. To obtain an
  inverse-square tail at radius $d^{-1/2+\eta}/16$, it suffices to bound each
  signed sum by $d^{2-2q}$ at one order $p=2q$ with $4q\eta\ge5$, together
  with the paid-fiber bound. This controls the random part at the first
  location. The finite-label bias there is already $O(d^{-1})$.
  [Signed sums and tail transfer](../../roadmap/critical_minimum_deficit.lean)

  At minimum deficit $p$, fixing the total tree cost $R$ and the number
  $r$ of blocks whose separator is a square fixes the numbers of row
  and column classes to $(R-r)/2$ and $R+r+1-p$. Their label factor can
  be taken outside the signed sum. One sufficient bound on the resulting
  coefficients $A_{R,r}$ is
  $\sum_{R,r}(m/d^2)^{(R-r)/2}\max(A_{R,r},0)\le d$.
  At the first location, only sectors with at most $\min(r,2q-r)$
  centered copies contribute. When $r=0$, each admissible word with $L$
  leaves has even $L$, and its signed contribution is its coefficient times
  the number of admissible overlap patterns times $2^{L/2}$.
  [Sector elimination and pattern count](../../roadmap/critical_remainder_first_centering.lean)
  For the excess part, an extra unit of deficit pays the absolute count
  through total replicated cost of order $\log d/\log\log d$.
  [Signed coefficient criterion](../../roadmap/critical_minimum_deficit.lean) ·
  [Unpaid cost estimate](../../roadmap/critical_unpaid_operator.lean)
- **The upper Gram alternative.** With the original horizontal estimates,
  one can work on two representative entries of the long random collision $L_s$.
  On column-permutation-invariant events of probability tending to one, prove
  $\mathbb E[\mathbf1_G |(L_s)_{00}|^2]\le d^{\tau/2}/(16d)$ and
  $\mathbb E[\mathbf1_G |(L_s)_{01}|^2]\le d^{\tau/2}/(16d(d-1))$ for
  $2\le s\le2D$. The events can be chosen separately. The exact multiplicities
  $d$ and $d(d-1)$ recover the Frobenius bound on their intersection.
  These two tasks are an alternative to paying the upper energies via the
  low-level operator bound. [Entry tasks and their implication](../../roadmap/critical_window_tasks.lean)

## Checked estimates at the critical scale

For every fixed $\eta>0$, the projected identity has operator norm
$O(d^{-1/2+\eta})$ with probability tending to one on every admissible sample schedule.
The clipped angular path has the full family of bounds
$\mathbb E\operatorname{tr}(X^{2p})\le d\,(d^{1/2+\eta})^{2p}$ for each fixed
positive integer $p$. Choosing $p$ after the desired failure exponent gives any
fixed inverse-polynomial failure rate on the spectral gate.
[Moment theorem](../../roadmap/angular.lean) ·
[Projection theorem](../../roadmap/angular_projection_gap.lean)

The proof uses Lagrange interpolation at finitely many positive ridge shifts.
On the Gram spectral gate, the error after $n$ shifts is $O_n(\lambda^n)$.
For the capped ridge residual, $Z=\lambda\sqrt d\,\widehat Y_\lambda$
satisfies $\mathbb E\operatorname{tr}(Z^{2p})\le C_p d$ uniformly for
$m\le d^2$ and $0<\lambda\le1$. Efron–Stein applied to $Z^p$ reduces the
variance to the effect of deleting one row. Each row costs $O_p(d^{-2})$
times one plus the preceding even trace moment. For the spread diagonal target,
sign symmetry and coordinate permutations within the two blocks give the mean
estimate for the same induction.
[Extrapolation](../../roadmap/ridge.lean) ·
[Identity moments](../../roadmap/critical_fresh_diagonal.lean) ·
[Diagonal moments](../../roadmap/critical_fresh_diagonal.lean)

| Part | What Lean proves |
|---|---|
| Seed | The logarithmic-depth collision response, identity lift, trace, and trace-free diagonal lift meet their allocated failure probabilities. The trace-free argument averages the squared projections of a permuted two-valued diagonal, then conditions on the independent radial variables. [Seed family](../../proof/seed/collision_bound.lean) · [Identity lift](../../roadmap/seed_pattern_moment.lean) · [Pattern moments](../../roadmap/seed_pattern_moment.lean) · [Trace-free lift](../../roadmap/seed_tracefree.lean) |
| Finite-label forcing | Its quadratic-form radius is $r=d^{-1/2+\tau/2}$ with probability tending to one. The required second moment of the tree cost is uniformly bounded for both calibrated coefficient families. [Forcing estimate](../../roadmap/finite_forcing_energy.lean) · [Tree cost](../../roadmap/retained_cost_moment.lean) |
| Vertical trial and feedback | The projected two-step trial costs at most $r$. The scalar feedback costs at most $d^{\tau/4}$ with high probability, so multiplication by the projected identity at slack $\tau/4$ gives the required radius up to a constant. The normalized raw trace uses the bound $\mathbb E\lVert H\rVert_F^2\le32d$. [Vertical assembly](../../roadmap/near_optimal_window.lean) |
| Horizontal first collision | Its deterministic finite-label bias is $O(1/d)$ on both calibrated samples. The random operator estimate also controls the upper linear score through $\lvert\operatorname{tr}E_1\rvert\le d\lVert E_1\rVert$. The first-collision multiplier stays below $e^2$ across the enlarged spectral interval. [Bias and linear score](../../roadmap/near_optimal_window.lean) · [Propagators](../../roadmap/critical_remainder_first_centering.lean) |
| Horizontal escape | If $B_s$ is the finite backtrack correction, then $\mathbb E\operatorname{tr}(B_s^2)\le C s^2/d$ uniformly for every positive location. The chance that $\sum_{s<J}\lVert B_s\rVert>1/4$ is at most $16CJ^4/d$, which tends to zero at the full escape depth $J=O(K\log d)$. A total collision budget of $1/2$ suffices to confine the spectrum. [Finite-label energy](../../roadmap/critical_backtrack_energy.lean) · [Probability bound](../../roadmap/critical.lean) · [Escape proof](../../roadmap/critical_horizontal_short_first.lean) |
| Signed horizontal tail | On the enlarged edge, the gain at location $s$ is at most $4e^2/(s+1)$. Thus a common bound on the collision norms costs only $O(\log K)$ in the activation sum. There is also a bound directly in terms of $\lVert\sum_s E_s^\top E_s\rVert^{1/2}$ with multiplier $e^2$ independent of $K$. [Weighted estimate](../../roadmap/critical_remainder_first_centering.lean) · [Matrix square bound](../../roadmap/critical.lean) |
| Upper empirical energies | Distinct chain lengths are orthogonal in expectation. The mixed score has mean zero, and the normalized finite-label loss at level $j$ is $O(j^2/d)$. Since $\sum_j j^2 b_j^2\le16$, the absolute mean of the nonlinear defect is bounded independently of $K$ and $d$. [Orthogonality](../../roadmap/critical_chain_orthogonality.lean) · [Finite energy and mean](../../roadmap/critical_horizontal_pair.lean) |

The normalized dual certificate trace is $o(K^{-3})$ with probability tending
to one. Both traces use the same projected horizontal source, and the calibrated
scalar relating the dual trace to the raw vertical trace has absolute value at
most four. The upper Gram assumptions can now be reserved for the empirical
energy inequalities. [Dual trace proof](../../roadmap/near_optimal_window.lean)

## Estimates still used by the endpoint

The dependency audit finds four open estimates for fitting. Refutation uses the same four and two further scalar estimates. The conditional implication from the two certificates to the threshold limits uses only the standard Lean axioms.

| Part | Remaining estimate |
|---|---|
| Horizontal spectral edge | `calibrated_escape_random_tail` asks that the random collision norms from $s=2$ to $J-1$ sum to at most $1/8$ with probability tending to one on both calibrated samples. The finite backtrack contribution to this test is proved. |
| Horizontal activation | `calibrated_first_long_pairs` controls the signed first-collision sum over pairs with at least one tree above $\lfloor\sqrt{\log d}/2\rfloor$, at radius $d^{-1/2+\tau/4}/4$. `calibrated_later_collisions` controls the signed sum over later locations at radius $r$. |
| Vertical correction | `calibrated_restored_collision` asks for one trace-free matrix to have a deterministic radius $o(K^{-3})$ with high probability on each calibrated sample. Its terms are the signed raw collision convolution, the lifted trial weights, the diagonal obtained from restoring each physical column, and the projected identity times the mean sample weight. The derivative receiver and the signed-created matrix cancel exactly in this sum. The independent deleted-column pin already meets the error budget. [Coupled estimate and exact identity](../../roadmap/near_optimal_window.lean) · [Column estimate](../../roadmap/restored_column_rate.lean) |
| Upper empirical energies | `mixed_collision_trace_moment` is the clipped second moment of $\langle W,H\rangle_F$. `nonlinear_gram_fluctuation` is the clipped second moment of the nonlinear energy defect **after subtracting its Gaussian mean**. Both targets have order $d^{1+\tau/2}$. A one-sided row-deletion bound also suffices for the upper nonlinear test. `nonlinear_gram_fluctuation_of_gradient` ([Poincaré reduction](../../roadmap/poincare_reductions.lean)) shows it also follows from the single gradient estimate `E ∑ᵢₐ (∂X/∂vᵢₐ)² ≤ d^(2+ε/2)/5`. [Gram tests](../../roadmap/near_optimal_window.lean) · [One-sided deletion inequality](../../roadmap/critical_mixed_leaf_covariance.lean) |

### How far the horizontal escape proof reaches

Write $K=\lceil d^\kappa\rceil$, $D=12K+2$, and $J=O(K\log d)$ for the escape
horizon. On **both calibrated samples**, the sum of all positive-location
random collision norms $\sum_{s=1}^{J-1}\lVert R_s\rVert$ converges to zero
in probability whenever $\kappa<1/11$. Four prescribed labels at the inner
tail boundaries and a count of nonfresh head contacts leave at most fourteen
effective incidences at deficit two. The placement estimate costs seven
powers of the volume. Summing its fourth roots costs four powers of the
horizon. The higher deficits and the first location also admit summable
bounds in this range. [Positive-location escape](../../roadmap/critical_escape_uncentered_edge.lean) ·
[Fourteen-incidence bound](../../roadmap/critical_quarter_head_payment.lean)

For $1/616<\kappa<1/11$, with probability tending to one every eigenvalue
of the retained matrix lies in $[-2-1/(2D^2),\,2+1/(2D^2)]$. The
degree-to-window relation $2-3\kappa$ approaches $19/11$ at the upper
limit of this edge estimate. The proved two-sided threshold theorem has
half-width of order $d^{2-1/67}$. A narrower two-sided window also
requires activation and the vertical estimates.
[Retained spectral edge](../../roadmap/critical_escape_uncentered_edge.lean) ·
[Production thresholds](../../main.lean)

The earlier absolute bound $C H^{15}/d$, with $H$ the larger of the tree
cutoff and $J+1$, gives failure probability at most
$C\rho^{-4}J^4 H^{15}/d$ at fixed cumulative radius $\rho>0$. This gives the
range $\kappa<1/19$ for that estimate. For $\kappa<1/36$, the stronger
per-location radius $K^{-5}/C$ holds simultaneously over $1\le s<J$ with
probability tending to one, for every fixed $C>0$.
[Fourth moment](../../roadmap/critical_recovered_fourth.lean) ·
[Cumulative probability bound](../../roadmap/critical_profile_escape_rate.lean) ·
[Shrinking per-location radius](../../roadmap/critical_recovered_level_rate.lean)

The all-$\varepsilon$ construction uses $\kappa=1/6-\tau/3\ge 1/12$. Fix
$0<\alpha<1/57$, for example $\alpha=1/60$, and keep the original coefficients
on trees of cost at most $T=\lfloor d^\alpha\rfloor$. Write $R_s$ for the
full random collision and $R_s^{\le T}$ for the collision computed with those
coefficients. On each calibrated sample,
$\sum_{s=2}^{J-1}\lVert R_s^{\le T}\rVert\le 1/16$ with probability tending to
one. The fourth-moment estimate handles the early locations, and the loss in
retained coefficient mass gives geometric decay at later locations. Thus the
random escape tail on these schedules follows from the bound
\[
  \Pr\!\left(\sum_{s=2}^{J-1}\lVert R_s-R_s^{\le T}\rVert>1/16\right)\longrightarrow 0.
\]
The difference keeps the original signs and all words containing a tree above
the cutoff. It is computed on the same sample as the truncated collision.
[Full-horizon truncation and remainder implication](../../roadmap/critical_profile_escape_cutoff.lean)

### Full trees at early locations

On both calibrated samples, keeping every retained tree gives
\[
  \sum_{2\le s<\lfloor d^\beta\rfloor}\lVert R_s\rVert \longrightarrow 0
  \quad\text{in probability whenever}\quad
  0\le\beta\le\kappa,\qquad 4\beta+7\kappa<1.
\]
The seven powers of the realized volume come from deficit two. Each of the
four horizon powers now costs $d^\beta$. This proves cumulative escape on a
polynomial number of locations even for $1/11\le\kappa<1/7$, where the
full-horizon bound is still open.
[Full-tree prefix estimate](../../roadmap/critical_escape_head_payment_prefix.lean)

An estimate that also includes the first location gives
\[
  \sum_{1\le s<\lfloor d^\beta\rfloor}\lVert R_s\rVert\ \longrightarrow\ 0
  \quad\text{in probability}
\]
whenever $\beta\ge0$, $11\kappa+19\beta<1$, and $23\kappa+27\beta<2$.
This includes a polynomial number of escape locations with **every retained
tree** for $11/46<\tau\le1/4$. A sharper estimate at $\tau=1/4$ proves
the same convergence for every $0\le\beta<1/28$. The full escape horizon on this schedule is of order
$d^{1/12}\log d$. [General early estimate](../../roadmap/critical_escape_early_rate.lean) ·
[Quarter-schedule convergence](../../roadmap/critical_escape_quarter_minimum.lean)

For a level $s$, tree cutoff $S$, and third tree-cost moment $M_3$, the two
terms in the fourth-trace bound are of order
$(1+M_3)^4 s^{15}(S+1)^{11}/d$ and $(2sS+1)^{23}/d^2$ when the dimension
pays a fixed multiple of $(2sS+1)^8$. In the minimum-deficit term, a group
has at most ten prescribed labels and the eight groups have at most thirty
label incidences in total. Paying three cost powers in each group leaves at
most twenty-one powers before taking the square root. The higher-deficit
terms have the extra inverse dimension. On the endpoint schedules,
$M_3$ has logarithmic order in $K$. The discarded squared coefficient mass
$\Delta_T$ is at most $C(1+\log K)/(T+1)^3$ on both witnesses.
[Full fourth moment](../../roadmap/critical_escape_early_fourth.lean) ·
[Label incidences](../../roadmap/critical_escape_pin_surplus.lean) ·
[Upper and lower cost moments](../../roadmap/critical_escape_discarded_mass.lean)

At the quarter schedule, take a word scale $W$ with $W\ge1$,
$s(1+M_3)\le W$ and $s(1+M_3)(S+1)^7\le W^{10}$. Each head has at least
one and at most ten prescribed labels. If $Q\ge1$ satisfies
$M_3 S^{(a-3)_+}\le QW^{(a-1)_+}$ for integer $0\le a\le10$, the full
absolute deficit-two sum is at most $C Q^2W^{13}/d$. The four compulsory
pins leave at most 26 incidences under the square root. With
$S=d^{1/12+o(1)}$ and $s\le d^\beta$, one can take $W=d^{w+o(1)}$ and
$Q=d^{w-\beta+o(1)}$ with $w=(\beta+7/12)/10$. The cumulative
fourth-moment test costs $d^{4\beta}$, so the required inequality is
$15w+2\beta<1$, equivalently $\beta<1/28$.
[Finite bound and calibrated exponents](../../roadmap/critical_escape_pinned_early.lean) ·
[Full early escape](../../roadmap/critical_escape_quarter_minimum.lean)

### The remaining signed escape estimate

At every endpoint schedule, the fourth trace of $R_s-R_s^{\le T}$ is exactly
a signed Wick sum in which **each of the four copies contains a tree above
$T$**. Splitting each copy according to whether its head is long gives
sixteen disjoint choices. For a marked group of length $j$, its squared
coefficient estimate, including prescribed row and column labels, gains
$\min(1,3j\Delta_T)$. All four square-root factors survive the sum over
physical label placements at fixed membership. The Markov bound permits
location-dependent estimates. If the signed fourth moment is at most
$b_s^4$, it suffices that $\sum_s b_s\to0$.
[Signed expansion and probability estimate](../../roadmap/critical_escape_marked_words.lean) ·
[Four-copy label cover](../../roadmap/critical_escape_marked_cover.lean) ·
[Marked label estimates](../../roadmap/critical_escape_marked_prices.lean)

For $\kappa<p<1/11$, the sum of the **absolute** Wick weights of all
deficits $z\ge3$ is at most $d^{-4p}$ per location, through the entire
escape horizon and at the original tree cutoff. Their fourth roots sum to
$o(1)$ since $J=O(d^\kappa\log d)$. At $\tau=1/4$, choose for example
$T=\lfloor d^{1/60}\rfloor$ and $j_0=\lfloor d^{1/29}\rfloor$.
For each of the eight groups, let $p_u$ count its prescribed row and column
labels. The cubic cost moment pays for up to three incidences in each of the
four single-tree heads. Set
$E=\sum_{\rm tails}p_u+\sum_{\rm heads}\max(p_u-3,0)$.
The absolute deficit-two sum with $E\le15$ is at most $d^{-4p}$ per
location for any $0\le p<3/32$. Choosing $p>1/12$ pays for the full horizon.
The signed deficit-two sum with $16\le E\le24$ and a tree above $T$ in
**each** copy at $j_0\le s<J$ is covered by the head-contact estimate below.
[Higher-deficit estimate](../../roadmap/critical_escape_minimum_stratum.lean) ·
[Late signed reduction with head moments](../../roadmap/critical_escape_sparse_quarter.lean)

### Escape for arbitrarily small positive endpoint parameters

For each $0<\tau\le1/4$, at most **two signed estimates** remain for escape.
Fix $T=\lfloor d^{1/60}\rfloor$.
At every location $2\le s<J$, keep a Wick term only if **each of its four
copies** contains a tree of cost greater than $T$ and has common suffix cost
at most $C_1(s+1)+C_2 K$. The suffix is the word after the two head trees.
The same cutoff applies to the original collision and the input restricted
to trees of cost at most $T$. On either input the cumulative localization
error is at most $3/d^2$ with probability tending to one. For the truncated
input the localized collision norms themselves sum to at most $1/32$ with
probability tending to one. Subtracting these two localized operators gives a
fourth trace equal to the signed Wick sum under the two copywise conditions.
[Short-input localization](../../roadmap/critical_escape_short_suffix.lean) ·
[Exact fourth trace of the difference](../../roadmap/critical_escape_marked_suffix.lean)

For a surviving term, write $p_u$ for the number of prescribed row and column
labels in group $u$. The cubic tree-cost moment pays for up to three incidences
in each of the four single-tree heads. Write
$E=\sum_{\rm tails}p_u+\sum_{\rm heads}(p_u-3)_+$. A column is exceptional
when at least three groups share it. Let $I$ count exceptional head–tail joins
and let $O$ count exceptional tail–tail joins. Each of the latter fixes one
column in each adjacent tail. Injectivity makes the two endpoints within a
tail distinct, so a tail can save two column choices in the word count.
The effective incidence count is $B=(E-I-2O)_+$. The physical quartic
estimate uses this count after summing over all endpoint choices.
[Endpoint word estimate](../../roadmap/critical_escape_endpoint_placements.lean) ·
[Sorted profile bound](../../roadmap/critical_escape_multi_anchor_placement.lean) ·
[Exact comparison with the inner-join count](../../roadmap/critical_escape_outer_seam_budget.lean)

A second count $k=(E-4)_+$ uses one prescribed label near the inner boundary
of each of the four tails. Every surviving Wick term satisfies $k\le6z+2$.
For an uncentered copy the nonfresh head contacts supply the required
incidences. In a centered copy, some row of the matched head and first tail
block also occurs in a third block. Row injectivity within each group forces
three distinct groups on that row, so the head and its own tail share a
prescribed row. The cubic head moment and these two row incidences supply
the same bound in every surviving centering sector.
[Boundary labels](../../roadmap/critical_escape_neighbor_geometry.lean) ·
[Uncentered head contacts](../../roadmap/critical_quarter_head_payment.lean) ·
[Centered row and all-sector incidence bound](../../roadmap/critical_escape_centered_head_payment.lean)

The signed remainder retains only terms satisfying **both**
$(4+B/2)\kappa\ge z-1$ and $(4+k/2)\kappa\ge z-1$.
The table gives necessary ranges across the internal schedules $\kappa<1/6$.
The upper bounds use $B\le6z+10$ and $k\le6z+2$. At a fixed schedule the
two power tests can narrow the ranges further.
[Endpoint count](../../roadmap/critical_escape_three_anchored.lean) ·
[Explicit signed sum with both tests](../../roadmap/critical_escape_centered_head_payment.lean)

| Deficit $z$ | Endpoint count $B$ | Boundary-neighbor count $k$ | Schedules that can require the signed sum |
| --- | --- | --- | --- |
| 2 | 5–22 | 5–14 | $\kappa\ge1/11$ |
| 3 | 17–28 | 17–20 | $\kappa\ge1/7$ |

At deficit four, $k\le26$, so $(4+k/2)\kappa\le17\kappa<3=z-1$
on every internal schedule. The complete localized deficit-four stratum has
summable fourth roots even when all Wick terms are taken in absolute value.
[Fourth-trace estimate](../../roadmap/critical_escape_centered_head_payment.lean)

There is a further restriction on the centering sectors. At trace order $2q$,
the number of centered copies in a surviving term is at most $2(z-q)$.
A centered pair identifies each active Fourier coordinate of the head with
one in the first tail block. Centering requires a Wick mate outside this pair.
The two blocks are adjacent, so one of them is between two other appearances
of this coordinate and has both a middle row and a middle column. It pays
one unit above its usual block bound. Distinct copies pay in distinct blocks.
Every copy already has a middle step in the original diagram. At fourth order
this leaves only the all-uncentered sector at deficit two and at most two
centered copies at deficit three. [Middle steps in original diagrams](../../roadmap/critical_survivor_middle_count.lean) ·
[Centered-copy bound](../../roadmap/critical_minimum_centered_vanishing.lean)

At the quarter schedule, $\kappa=1/12$. The endpoint count alone leaves
terms with $16\le B\le22$ at deficit two. The boundary-neighbor count is
at most fourteen, so $(4+k/2)\kappa\le11/12<1$. This pays for every
remaining word on that schedule.
[Quarter-schedule word estimate](../../roadmap/critical_quarter_word_bound.lean)

To see where the extra saving comes from, consider a head whose rows are
all paired with one group. Pairing with its own tail would force reversal
of the first tail tree, which the uncentered collision excludes. Its actual
partner is a third group. The head and its own tail must share a column
in addition to their mandatory join, since their rows cannot coincide.
At this second column the Wick matching forces at least four groups.
A column used by $q\ge4$ groups can receive this charge from at most
$\lfloor q/2\rfloor$ copies, because each charge uses a different head
and tail. The dimension count supplies $2(q-3)$ incidences there, enough
for all charges. Heads that need a charge already supply two incidences
of their own. The other heads supply three.
[Forbidden reversal](../../roadmap/critical_fixed_head_reversal.lean) ·
[Second contact](../../roadmap/critical_fixed_head_contact.lean) ·
[Four groups at the contact](../../roadmap/critical_fixed_head_saturation.lean) ·
[Counting the charges](../../roadmap/critical_escape_head_surplus.lean)

The exact signed sum can be taken over tree words $w$ and overlap patterns $p$.
At each occupied row-column coordinate exactly two groups have the same
positive Hermite degree. The degree is one or two, and all other groups have
degree zero there. Count the coordinates of degree two by $H(p)$. After
imposing the sector, degree and location tests, a pattern contributes
$$
\left(\prod_i f(w_i)\right)
(m)_{r(p)}(d)_{c(p)}\,d^{-2\sum_i \mathrm{cost}(w_i)}\,2^{H(p)}.
$$
Here $(x)_a$ is a falling factorial, and $r(p),c(p)$ are the numbers of
quotient rows and columns. The $2^{H(p)}$ counts all legal Wick pairings.
For the original signed sum $S_{d,s}$, the absolute estimate at count fourteen
gives $|S_{d,s}|\le d^{-\nu}$ for every fixed $\nu<5/12$, eventually and
uniformly in $2\le s<J$ on both calibrated families. The same bound holds
for the sum of the absolute word contributions. For instance
$\nu=3/8$ gives a fourth-root bound of $d^{-3/32}$, summable over the
$O(d^{1/12}\log d)$ locations.
The refined sum restricted to effective counts $16$ through $20$ vanishes
even before summation over words.
[Exact pattern expansion](../../roadmap/critical_escape_quarter_pattern_sum.lean) ·
[Uniform estimate, summed fourth roots and horizontal escape](../../roadmap/critical_quarter_word_bound.lean)

For each required deficit let $A_{z,d,s}$ be the sum of the **signed** weights
satisfying the two copywise conditions and both incidence tests above. It
suffices to find $b_{z,d,s}\ge0$ such that $A_{z,d,s}\le b_{z,d,s}^4$
eventually, uniformly for $2\le s<J$, and $\sum_{s=2}^{J-1}b_{z,d,s}\to0$.
The two rates can differ. Given these bounds, the simultaneous low-level
collision estimate and the two vertical estimates on both samples,
`criticalWindow_of_two_unpaid_anchored_deficits` yields the unit-prefactor
$d^{3/2+\varepsilon}$ window for every $\varepsilon>0$. The theorem permits
any $T=\lfloor d^\alpha\rfloor$ with $0\le\alpha<1/57$.
[Two-deficit window theorem](../../roadmap/critical_escape_centered_head_payment.lean)

**Why the fifth and sixth deficits are controlled.** In the physical Fourier table of a selected tail, the column
at that join has total degree one. Specifying that column as an endpoint
removes one power of the volume from the squared word estimate. There are
two possible ends, at most 54 prescribed pin choices per group for $z\le6$,
and sixteen possible subsets of the four tails. Summing these choices costs
a dimension-independent constant.
[Join geometry](../../roadmap/critical_escape_fifth_anchors.lean) ·
[Physical table at the join](../../roadmap/critical_escape_join_table.lean) ·
[Endpoint price](../../roadmap/critical_escape_anchor_price.lean) ·
[Sum over placements](../../roadmap/critical_escape_anchor_placement.lean)

In particular, the two high-incidence inventories at deficit five are exhaustive
when $E>40$. Both have no exceptional rows. With 15 exceptional columns,
$E=41$ and fourteen columns belong to three groups each. The other column
belongs to both heads and both tails of the trace-neighbor pair opposite the
unique head that uses two columns. At least one tail has an exceptional join.
With 16 columns, every column belongs to exactly three groups, $E$ is 41
or 42, and at least two tails have exceptional joins. Both inventories
therefore satisfy $E-I\le40$, which also gives $B\le40$. [Fifth-deficit inventories and quadruple column](../../roadmap/critical_escape_fifth_inventory.lean) ·
[Exceptional joins in both inventories](../../roadmap/critical_escape_fifth_anchors.lean)

Write $N=O(J+K)$ for the number of labels allowed in a retained copy.
For $2\le z\le6$, the resulting absolute bound for the entire
volume-restricted stratum at one location is
$C(1+M_3)^4 N^{3z+5}/d^{z-1}$. At $z=5$, the power of $N$ is 20.
Since $J,N\le d^{\kappa+o(1)}$, $M_3$ has logarithmic growth, and
$\kappa<1/6$, the whole fifth stratum has absolute mass at most $d^{-2/3}$
at every location, eventually. The sixth stratum satisfies the same bound.
For each of these two strata, the sum of fourth roots over locations is
at most $Jd^{-1/6}=o(1)$. The absolute mass for $z\ge7$ is at most $C N^{30}/d^6$ per location.
[Finite volume bound](../../roadmap/critical_escape_anchor_fourth.lean) ·
[Fifth-deficit rate](../../roadmap/critical_escape_three_deficits.lean) ·
[Sixth-deficit rate](../../roadmap/critical_escape_paid_strata.lean) ·
[Higher deficits](../../roadmap/critical_escape_localized_tail.lean)

For each bounded deficit $2\le z\le6$, the all-sector incidence estimate gives a
summable absolute bound when $(3z+5)\kappa<z-1$. In particular deficit four
is paid for every internal schedule, deficit three for $\kappa<1/7$ and deficit
two for $\kappa<1/11$. The resulting full retained-matrix edge estimate holds
for $1/616<\kappa<1/11$.
[All-sector power bound](../../roadmap/critical_escape_centered_head_payment.lean) ·
[Retained spectral edge](../../roadmap/critical_escape_uncentered_edge.lean)

### Frequency restriction on the original collision

There is also a direct reduction of the operator estimate. At each tail
length $j$, keep only words whose count of trees above $T$ lies in the
proved frequency range. Its upper bound is $2j M_3^{\rm bound}/(T+1)^3
+23\log d$. Once $10000(T+1)\le K$ and
$j/[18432(T+1)^3]\ge92\log d$, the count must also exceed
$j/[73728(T+1)^3]$. The head in the matrix product and the finite-label
backtrack weight are evaluated on the original sample. Writing $B_s$ for
this restricted collision, the cumulative approximation error
$\sum_{s=2}^{J-1}\lVert R_s-B_s\rVert$ is at most $3/d^2$ with high
probability. [Full-horizon frequency bounds](../../roadmap/critical_escape_frequency_band.lean)

For example, on the $\tau=1/4$ schedule take $T=\lfloor d^{1/60}\rfloor$
and $j_0=\lfloor d^{1/400}\rfloor$. To close its random escape estimate,
it now suffices to prove
\[
  \Pr\!\left(\sum_{s=\max(2,j_0)}^{J-1}\lVert B_s-R_s^{\le T}\rVert>1/16\right)
  \longrightarrow 0
\]
on each sample. Schedules with smaller positive $\tau$ also admit the
frequency restriction through their full horizon. The early full-tree
estimate applies under the two degree inequalities above.
[Late-remainder implication](../../roadmap/critical_escape_early_rate.lean)

### A common horizontal estimate for the upper energies

There is a second route through the upper certificate. Write $E_s$ for the
full collision and $D=12K+2$. On a common event $G$, the individual estimates
$\mathbb E[\mathbf 1_G\lVert E_s\rVert_F^2]\le d r^2$ for $1\le s\le 2D$
bound the three absolute Gram scores in expectation on $G$ by $3dr$,
$3Wdr$, and $3W^2dr$, where $W=540000+8(1+\log D)$. The proof integrates
the signed Gram recurrence against the same restricted measure at every level.
The horizontal chains have expected squared Frobenius norm at most $2d$.
[Finite-dimensional estimate](../../roadmap/critical_horizontal_pair.lean)

At the upper calibrated sample, let $L_s$ be the full random collision minus
the random collision obtained by retaining only trees of cost at most
$\lfloor\sqrt{\log d}/(s+1)\rfloor$. A sufficient additional hypothesis is one
event $G_d$ of probability tending to one such that
$\mathbb E[\mathbf 1_{G_d}\lVert L_s\rVert_F^2]\le d^{\tau/2}/8$ for each
$2\le s\le 2D$. The shared first-collision estimate supplies level one. The
finite backtracks and the short random collisions have adequate second moments
on the full Gaussian sample. Markov's inequality then supplies the three energy
tests. This route uses the four shared construction estimates and this open
hypothesis. [Calibrated transfer](../../roadmap/critical_window_tasks.lean) ·
[Long random collisions](../../roadmap/critical_window_tasks.lean)

For the first random collision, all pairs of trees with both costs at most
$\lfloor\sqrt{\log d}/2\rfloor$ satisfy the operator bound
$d^{-1/2+\eta}/4$ with failure probability at most $d^{-A}$, eventually, for
each fixed $\eta>0$ and integer $A$. This proves the bound on a growing family.
[All-moment count](../../roadmap/critical_horizontal_short_first.lean) ·
[First-collision split](../../roadmap/critical_horizontal_short_first.lean)

### Other reductions

The coupled vertical target also has a polynomial sufficient condition.
Multiply its full-column version by the scalar MP polynomial approximation to
the rank-one feedback denominator divided by $d$, and replace the projected
identity by the centered MP path. On the original sample the scalar is at least
$1/8192$ with high probability, and the replacement costs $O(d^{-2})$.
Every matrix entry of the resulting `polynomialResidual` is a polynomial in
the Gaussian coordinates. A quadratic-form bound of radius $o(K^{-3})$ for
this one observable implies the vertical estimate. At each fixed $p>2/\tau$,
`vertical_estimate_of_clipped_trace` gives a sufficient moment test with right-hand
side $d(d^{-1/2+\tau/4})^{2p}$. It clips the even trace at $r^{2p}$ and
uses symmetry on every sample once the deterministic row budget holds.
[Polynomial reduction](../../roadmap/critical_vertical_polynomial.lean)

A separate even-trace inequality splits this moment test into one bound for
each of the two summands. The centered angular path in the second summand
carries the random mean coefficient from the same sample. Its required
moment therefore includes their product. [Two-term test](../../roadmap/critical_vertical_tasks.lean)
`vertical_estimate_of_split_traces` splits that single moment hypothesis by Minkowski's inequality
for even trace powers ([`trace_pow_add_le`](../../roadmap/schatten_minkowski.lean)) into two: the clipped
trace of `verticalMain` (a scalar times the trace-free `baseMatrix`) and of `verticalCenter` (the
centered angular path), each with the target bound divided by `2^(2p)`.
[Split](../../roadmap/critical_vertical_tasks.lean)

A sufficient alternative for the vertical row is `vertical_near_optimal_of_separate`.
It takes three explicit hypotheses on the centered collision, the signed-created field
and the restored constraint. For the signed field, `CreatedTrace.signed_moment_eq`
identifies each trace moment with a finite signed sum over marked Wick pairings.
Each nonzero term has dimension deficit at least half the trace order.
The weighted count needed for the operator tail remains open.
[Exact moment and deficit](../../roadmap/critical_fluctuation_level_roots.lean)

For an off-diagonal horizontal collision at level $s$, expose its two endpoint
columns. Replacing each row factor by its conditional mean over the opposite
column leaves a bilinear Gaussian form plus two explicit remainders. At fixed
threshold multiplier $u>0$, the probability that any bilinear entry exceeds
$u\lVert P_{ij,s}\rVert_F/d$ over a set $S$ of levels is at most
$|S|d^2(2q/u)^{2q}$ for every positive integer $q$. Each specified row in a
remainder has mean-square fluctuation at most $(1+2sM_1)/(d-1)$, where
$M_1$ is the first retained child-cost moment. Bounding the full collision in
operator norm still requires control of the kernels and of the joint remainder.
[Two-column decomposition](../../roadmap/critical_horizontal_pair.lean) · [Tail](../../roadmap/critical_mixed_fresh_score.lean) · [Single-row energy](../../roadmap/critical_mixed_fresh_score.lean)

For the mixed upper score, freezing the two endpoint columns reveals a
cancellation. The retained cactus uses the same root row at its two endpoints.
An injective horizontal chain of arity at least two uses distinct rows.
Consequently the conditional trace is itself an explicit sum of centered
fresh-column forms. Summing those into the original score gives coefficient
matrices $J_i$. Column exchangeability reduces the remaining sufficient
condition to the following inequality on one designated column of the actual upper witness,
$\mathbb E\min\{2\lVert J_0\rVert_F^2/d,d^2\}\le d^{\tau/2}$.
[Cancellation](../../roadmap/critical_remainder_random_rows.lean) · [Clipped moment](../../roadmap/critical_remainder_random_rows.lean) · [Calibrated test](../../roadmap/critical_mixed_leaf_fresh.lean)

The terms in the mixed score whose head is the one-node cactus and whose
head row is absent from the chain have a dimension-independent second moment,
including their actual coefficient. The signed complement consists of the head
leaf sharing a row with the chain and all other heads. A clipped second moment
at most $d^{1+\tau/2}/4$ for this complement suffices for the full mixed bound.
[Leaf variance](../../roadmap/critical_remainder_backtrack.lean) ·
[Signed complement](../../roadmap/critical_remainder_backtrack.lean)

For the upper nonlinear energy test, let $A$ be the nonlinear matrix built
from all but one row and $\Delta$ the change on restoring that row. The alignment
$\langle A,\Delta\rangle_F$ has conditional mean zero. Its conditional second
moment is exactly the sum of squared one-row Hermite coefficients with their
Gaussian weights, after collecting the signed terms with the same index.
The squared change in the clipped score is at most
$8\langle A,\Delta\rangle_F^2+2\min(\lVert\Delta\rVert_F^2,32d)^2$.
Earlier estimates give $\mathbb E\lVert\Delta\rVert_F^2\le 4{,}800{,}000{,}000\,d/m$.
With the deleted sample fixed, every entry of $\Delta$ belongs to the fourth
Gaussian chaos, for every activation and tree cutoff. Write
$e=\mathbb E_x\lVert\Delta\rVert_F^2$ for its energy in the restored row $x$.
The conditional fourth moment is at most $9^4 e^2$. On rows with $e\le U$,
summing and integrating their fourth moments costs at most
$16\cdot9^4 U d$ times the retained cost moment. Setting $U=d^{\tau/4}$
puts this contribution below the $d^{1+\tau/2}$ variance budget. The
remaining test consists of the signed alignment variance on all rows and
the clipped fourth moment on rows with $e>d^{\tau/4}$.
[Conditional fourth moment](../../roadmap/critical_row_alignment.lean) ·
[Upper Gram deviation from the remaining row cost](../../roadmap/critical_gram_row_energy.lean) ·
[Deletion energy](../../roadmap/critical_mixed_leaf_covariance.lean)

In the vertical polynomial, the diagonal of the centered MP path has bounded
fixed-coordinate moments on the spectral gate. Capping the mean coefficient
at $U$ bounds the expected sum of the $2q$-th powers of the feedback diagonal
by $d(2400 q U/d)^{2q}$. The coefficient is $O(d^{1/2+\eta})$ with high
probability for every positive $\eta$. This puts the feedback diagonal at
the required scale and leaves the rest of the coupled matrix in
`vertical_estimate_of_offdiag_path`. [Vertical diagonal estimate](../../roadmap/critical_vertical.lean)

The vertical reference pairing uses $Y=\Pi^\perp I$ and the nonlinear source
$H$ on the same sample. Write $Y_w,H_w$ for their values after deleting one
row $x$, and $\Delta H=H-H_w$. Restoring the row changes the source pairing by
$\langle Y_w,\Delta H\rangle_F+\langle Y-Y_w,H_w\rangle_F+
\langle Y-Y_w,\Delta H\rangle_F$. The first term has zero conditional mean.
Its conditional variance is the weighted sum of squares of the collected
Hermite coefficients. Bounding this sum remains open. [Identity-line reduction](../../roadmap/critical_vertical.lean) ·
[Row-deletion formula](../../roadmap/critical_vertical_tasks.lean) ·
[Conditional variance](../../roadmap/critical_row_alignment.lean)

For each calibrated sample, the latter two terms have squared majorants whose
expectations sum to $O(1/d)$ over all deleted rows. The majorants control the
terms on the full Gram window. Each deleted sample must have invertible Gram
matrix and $\operatorname{tr}Y_w\le4096$. For the frozen source $H_w$, two
Gaussian quadratic forms give the estimate. For the mixed term, the exact
rank-one projection formula bounds its square by
$100(x^\top Y_w x)^2\lVert\Delta H\rVert_F^2$. Cauchy–Schwarz and the
conditional fourth moment of $\Delta H$ then pay for the entire fresh row.
These estimates concern the source part of the reference pairing. The
signed pairing with the raw collision convolution, the mean of the combined
pairing, and control of the exceptional Gram events in a variance argument
remain open. [Squared row costs](../../roadmap/critical_vertical_frozen_row.lean) ·
[Conditional fourth moment](../../roadmap/critical_row_alignment.lean)

Here $W$ is the retained matrix, $H$ is the nonlinear horizontal source and
$b_j$ are the activation coefficients. The upper certificate can also be
studied spectrally. For the activation $p$ and $q(x)=p(x)-p_0-x$, the mixed
spectral test $xq(x)$ is odd. The quadratic spectral test decomposes exactly
into the even product $p(x)p(-x)$, the first collision trace, and the trace of
$q(W)$. The signed horizon estimate bounds the last term because $H$ has
trace zero. [Spectral decomposition](../../roadmap/projection_gap_reduction.lean)

Of the three originally assigned proofs, the seed trace is proved, the fourth
angular moment now follows from the ridge argument, and the standalone
`first_collision_trace_moment` remains open. The assembled endpoint uses the
linear-score consequence of the first-collision operator estimate.

## A bounded counting task

`ShortCollision.PaidCostFiberBound` is proved (`paidCostFiberBound`, [proof](../../roadmap/critical_nonback_deficit_mass.lean)); the text below describes what it says.
For a word of cost $R$ and a diagram of deficit $z$ at trace order $2q$, keep
diagrams with $z\ge q$ and $2^R(240+4R)^{9R}\le d^{z-q}$. Prove that the sum
of their absolute weights at that cost is at most $2^{-R}d^{1-q}$.
`label_factor_at_order` proves the label estimate for each diagram, and
`paid_mass_of_cost_fibers` sums the desired bound over all costs to give
$2d^{1-q}$. The proof of `paidCollisionDeficitMass_le` already groups the
words by cost and counts their Wick diagrams. Long words whose
deficit fails the payment inequality still require a signed estimate or a sharper count.
[Task and checked reductions](../../roadmap/critical_minimum_deficit.lean) ·
[Fixed-cost counting argument](../../graph/polynomial/collision/large_deficit.lean)

## Reproduce the checks

```bash
lake build EllipsoidFittingRoadmap
lake env lean scripts/check_critical_window.lean
python3 scripts/build.py
```

The second command verifies the proved intermediate estimates and lists each open
declaration with the threshold direction that still depends on it. The production theorem and its separately audited
window exponent $2-1/67$ are recorded in the [exponent budget](exponent-budget.md).
