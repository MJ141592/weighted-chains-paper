# The equal-sided `d = 3` extension: investigation note

## Status

Let

\[
P_n=\{0,1,2,3\}^n,\qquad m=3k+1,
\]

and call \(B\subseteq P_n\) `k`-separated when no distinct comparable
\(x<y\) in \(B\) differ in at most \(k\) coordinates.  The conjectured
extremal families are

\[
A^- = \{x: |x|\equiv \lfloor 3n/2\rfloor\pmod m\},\qquad
A^+ = \{x: |x|\equiv \lceil 3n/2\rceil\pmod m\}.
\]

Write \(H(n,k)=|A^-|=|A^+|\) and let \(\alpha(n,k)\) be the maximum over all labelled separated families. The unrestricted finite conjecture remains open. Exact cardinality and all equality cases hold throughout \(k\le n\le\max(2k+10,121k/50)\) for **every** \(k\ge2\). The proof handles the ninth and tenth diagonals, then uses the deficit forced by a single endpoint to bound all remaining competitors. It gives the result through dimension 30 for separation seven. Earlier results cover every dimension at separations two through five, separation six through dimension 72, and the individual squares \((121,11)\) and \((144,12)\). The unrestricted asymptotic theorem gives \(\alpha(n,k)/H(n,k)\to1\) uniformly in \(2\le k\le n\). [Manuscript](../../output/pdf/d3-five-and-squares.pdf) · [Ninth and tenth diagonals](d3-ninth-tenth.tex) · [Uniform interval proof](d3-endpoint-entropy.tex)

**Unconditional polynomial threshold in Lean.** For all \(k\ge2\), the bound and equality classification hold when \(n\ge k+1+256k^2(k+3)\). In a block of \(64k^2\) coordinates the probability of exactly one failure bounds the change of the path polynomial. This gives contraction by \(7/16\) per block. [Proof](../../output/pdf/d3-cubic-and-cuts.pdf) · [Lean theorem](../../WeightedChains/DThree/PathPolynomial/Cubic.lean)

**The square case \(n=k^2\).** A [proposed proof](../../output/pdf/d3-square-cover.pdf) gives a bound of six consecutive phases for every largest family for sufficiently large \(k\), using two overlapping bands and the relative list inequality. Applying the central window theorem to these six phases gives one whole central residue. This would answer the boundedness question even without an explicit threshold. [Source](d3-square-cover.tex)

Lean verifies the [width deficit](../../WeightedChains/DThree/SquareFourier.lean), [relative list bound](../../WeightedChains/DThree/RelativeLimit.lean), [order-preserving unbiased rounding](../../WeightedChains/DThree/TailRounding.lean), [corrected marginal totals](../../WeightedChains/DThree/SquareMarginals.lean), [transport from cut inequalities](../../WeightedChains/DThree/RealTransport.lean) and [six-phase implication](../../WeightedChains/DThree/SixPhases.lean). The theorem `SquareCover.bounded_of_profiles` assumes eventual existence of a profile and two transports.

The [finite cut criterion](../../WeightedChains/DThree/SquareCuts.lean) constructs the transports from capacitated cuts and prescribed paths. The cardinality conclusion uses just these cuts and the profile. For equality, signed changes to one background reduce the argument to [three-coordinate rigidity](../../WeightedChains/DThree/ThreeLines.lean). One can check linear equations on tight cuts or supply [transports after small changes](../../WeightedChains/DThree/BackgroundChange.lean). For even \(k\), [the positive digit weights](../../WeightedChains/DThree/EvenSquare.lean) suffice for equality without the perturbation conditions. Constructing the Gaussian lists with the required errors and proving the cut and perturbation conditions for all sufficiently large squares remain open in Lean. [Explanation, pages 3–5](../../output/pdf/d3-cubic-and-cuts.pdf)

At square scale fix a compact interval \(I\subset(0,\infty)\) and require \(n/k^2\in I\). The following conclusions hold for sufficiently large \(k\).

- **A linear central window and arbitrary distant residues.** On \(D+1\) consecutive phases starting at \(s\), the largest separated families are precisely the widest individual phases whenever \(D+|s-3n/2|\le\eta k\). Put \(q=k+1/3\). For \(D\ge1\) we can also allow every phase at cyclic rank distance at least \(q\delta\) from the center if
  \[
   ((\log k)^6/k)^{1/7}\le\delta\le1,\qquad
   D+|s-3n/2|\le\eta\delta^3 k/(1+\log(1/\delta)).
  \]
  Each selected distant word costs at least \(1+c\delta^2\) words in the central window. Applying this at successive scales shows that a challenger of at least the central size, other than a whole central phase, must use at least \(\log\log k/\log 3-O_I(1)\) distinct residues. This gives the conjecture at square scale for every fixed bound on the number of occupied residues. [Proof](../../output/pdf/d3-linear-band.pdf) · [Source](d3-linear-band.tex)
- Lean checks the [finite counting argument](../../WeightedChains/DThree/BandTransport.lean), [local budgets](../../WeightedChains/DThree/SerialBudget.lean) and [classification from the transport data](../../WeightedChains/DThree/BandClassification.lean), including the recurrence for the occupied phases. Existence of the required transport data is proved in the manuscript.

Earlier results at this scale are recorded below.

- Fix \(\delta>0\). Take \(D+1\) consecutive residues starting at \(s\), with \(D^6\log k\le\eta k\) and \(D|s-3n/2|\le\eta k\), for a sufficiently small \(\eta=\eta(I,\delta)>0\). Include any residues at cyclic distance at least \(\delta(3k+1)/3\) from the center. The largest families on this union are exactly the individual residues of greatest width in the band. In fact the deficit within the band is at least \(1+\sigma\) times the number of selected distant words, for some \(\sigma>0\). [Serial construction](d3-exact-fixed-band.tex) · [Growing widths](d3-exact-growing-band.tex) · [Distant residues](d3-growing-band-distant.tex)
- On at most two residues anywhere on the circle, only whole central residues can attain \(H(n,k)\). Two central residues with gap at most \(\eta k/\log k\) can also be combined with all macroscopically distant residues. [Two-residue proof](d3-all-pairs-exact.tex) · [Two central residues with distant support](d3-paired-anchor.tex)
- For a peak-centered band the exclusion distance can shrink to \((k+1/3)k^{-b}\) for each fixed \(0<b<1/7\), with excess factor \(1+c k^{-2b}\) in the deficit inequality. Thus any challenger of size at least \(H(n,k)\) other than a whole central residue must occupy a phase at cyclic rank distance between \(c'(k/\log k)^{1/6}\) and \((k+1/3)k^{-b}\). The upper endpoint can be sharpened to \((k+1/3)((\log k)^6/k)^{1/7}\), uniformly on the compact interval. [Proof for a shrinking gap](d3-shrinking-gap.tex)

A simultaneous path law uniform on every rank residue is impossible along every sequence with \(n/k^2\to a\in(0,9/25]\) and \(k\to\infty\). Two equally wide off-center phases near the point opposite the central phase support a separated family larger than either phase by a fixed positive fraction. At \((30,10)\), Lean verifies such an example on adjacent phases, while the central residue is larger than the example. [Path-marginal obstruction](d3-antipodal-sheet-cut.tex) · [Lean verification](../../WeightedChains/DThree/AdjacentSheetCut.lean)

For every \(2\le k\le n\le7k\), among families containing a specified **entire middle layer**, the unique largest is its whole rank residue. At the eight squares \(n=k^2,\ 8\le k\le15\), exact integer flows also establish the maximizing families among those supported on the five peak-centered residues. [Full middle layer](d3-full-middle-seven.tex) · [Five-residue proof and verifier description](d3-exact-five-residues.tex)

Lean proves the unrestricted theorem at \((24,7)\), including its exact maximum \(20{,}364{,}331{,}694{,}596\) and its unique attaining phase, rank 14 modulo 22. It also proves the unrestricted result at \((121,11)\). Other Lean modules verify the serial and five-word cliques, integer transport gluing, the common-permutation estimate, and the numerical entropy comparisons. The full parameter-range arguments and the analytic square-scale couplings are manuscript proofs. [Exact Lean theorem for (24,7)](../../WeightedChains/DThree/TwentyFourSeven.lean) · [Eleventh square](../../WeightedChains/DThree/SquareEleven.lean) · [Serial paths](../../WeightedChains/DThree/SerialReset.lean) · [Gluing](../../WeightedChains/DThree/OrdinaryPathGluing.lean) · [Entropy inequalities](../../WeightedChains/DThree/EndpointEntropy.lean)

## Earlier bounds and constructions

The central residues are exactly the largest families for every `2 ≤ k ≤ n ≤ 2k+5`. A uniform extension proves the same for `2 ≤ k ≤ n ≤ 2.01k`, improving the earlier asymptotic range `n−2k ≤ n/10000` with no threshold beyond `k ≥ 2`. At separation five the exact fibre covers also give every dimension through 37. The proofs apply to arbitrary labelled families. The fifth diagonal combines an analytic argument with exact rational checks. Lean verifies the grid deficit and its average, the terminal witness counts, and the reduction of both extremal conclusions to short-strip inequalities. The end-to-end extremal proofs are in the manuscript. [Proof](../../output/pdf/d3-fifth-diagonal.pdf) · [Exact verifier](d3_fifth_diagonal.py) · [Lean grid bound](../../WeightedChains/DThree/FifthDiagonal.lean) · [Lean reduction](../../WeightedChains/DThree/DiagonalStrips.lean)

For `k ≥ 2` and `n ≥ 40000k`, any separated family distinct from a prescribed rank residue and at least as large must insert at least `2^(n/20000000000)` new words. This applies also on the critical squares for `k ≥ 40000`. The inequality leaves open the possibility of a larger family making a sufficiently large exchange. [Lean theorem](../../WeightedChains/DThree/ExponentialExchange.lean) · [Counting and entropy proof](d3-exchange-entropy.tex)

At `(n,k)=(100,10)` the unique largest family among all labelled subsets consists of rank 26 modulo 31. It has 59,674,581,538,814,447,048,803,727,709,832,394,526,452,423,406,637,343,269,544 members. The proof assigns positive weights to full ten-coordinate fibres, verifies every type, and uses a strict inequality away from the central residue. [Proof](../../output/pdf/d3-sections-and-covers.pdf) · [Lean extremal theorem](../../WeightedChains/DThree/SquareTen.lean) · [Exact integer verifier](d3_square_ten.py)

For arbitrary `k ≥ 2` and `n ≥ 2k`, if every parallel face in one fixed orientation of k-coordinate faces contains a complete ordinary rank layer, separation forces the whole family to be one global rank residue. At total dimension `2k−1` there is a separated counterexample to this rigidity statement. Even allowing `n−2k` exceptional faces in the fixed orientation forces a family into one global residue. For any rank residue and any nontrivial exchange of equal or greater size, the number of insertions exceeds `choose(n−k+1,2)` when `n>k`. On every square `n=k²` it is at least `(k+1)^floor(k/2)`. At `(121,11)` the disjoint-block estimate raises this to one million. The note also rules out strict gains supported on any single digit type and proves the conjectured cardinality bound for additive fibres in any prime cyclic group. [Lean rigidity](../../WeightedChains/DThree/SectionBlocks.lean) · [Exceptional faces](../../WeightedChains/DThree/SectionExceptions.lean) · [Quadratic bound](../../WeightedChains/DThree/ExchangeMajority.lean) · [Exponential bound](../../WeightedChains/DThree/ProjectionEntropy.lean)

For every `2 ≤ k ≤ n ≤ 2k+4` the sharp maximum is the lower central residue size, and equality gives exactly the lower or upper central residue. At `k=4` this holds in every dimension. At `(n,k)=(81,9)` the maximum over all labelled families is `240629961398366614520317821471060110065685248254`. Its only equality cases are the separate residues 9 and 10 modulo 28. The general conjecture remains open.
[Proofs](../../output/pdf/d3-four-and-overlaps.pdf) · [Separation-four certificates](d3_separation_four.py) · [Overlapping face certificates](d3_deep_faces.py) · [Unrestricted square certificate](d3_critical_square.py)

Even with arbitrary singleton corrections on the central family, weights depending only on exterior rank cannot certify the square `(16,4)`. Any successful choice of exterior type weights must vary by a factor of at least `71/70` relative to a nonnegative rank-only lower envelope. [Lean lower bound](../../WeightedChains/DThree/RankSlack.lean)

At every square `n = k²` with `k ≥ 3`, a normalized full-path cover with a weight depending only on the exterior rank cannot have optimal cost. At `(81,9)`, even arbitrary dependence on both the exterior rank and the number of odd exterior digits fails. A signed integer certificate gives a contradiction using the two central absolute layers and two further word types.
[Exact separating functional](d3_parity_obstruction.py)

The earlier Lean theorems prove both conclusions through `n=2k+2` and sharp cardinality on the third diagonal. Their finite upper bound for all `n,k` gives a limiting upper ratio below `1.0008` over all growing dimensions and below `1.00027` when `n/k² → 1`.
[Proof and square-scale estimate](../../output/pdf/d3-capped-paths.pdf) ·
[Lean equality theorem](../../WeightedChains/DThree/TwoDiagonals/Equality.lean) ·
[Lean third diagonal](../../WeightedChains/DThree/ThirdDiagonal/End.lean) ·
[Integer bound calculator](d3_capped_paths.py)

On the square scale the ratio of the finite path bound itself to the central size converges to a number strictly between 1.00020 and 1.00027. A rational lower sum proves the positive limiting excess. This identifies a loss that persists when each path term is optimized independently. [Integral verifier](d3_capped_limits.py)

For `k = 3` and every `n ≥ 3`, the two central residues are exactly the largest families. Eleven exact integer path distributions suffice for the two-block proof through dimension 69, with a separate certificate at dimension seven. The dimension-33 distribution yields every dimension from 70 onward. For arbitrary `k` the bound and equality cases also hold whenever membership depends on at most `k` specified coordinates and the sum of the others, or on the two sums in any partition into two coordinate blocks.

Along `n = k²`, the unrestricted maximum is asymptotically at most 1.0361 times the conjectured value. Over all sequences of parameters with growing dimension the corresponding upper limit is at most √(10/9). The ratio tends to one on both sides of the square-root scale when `k/√n` tends to zero or infinity. An explicit separated family at `(n,k) = (13,6)` violates normalization by individual residue sizes.
[Proofs and exact bounds](../../output/pdf/d3-phase-blocks.pdf) ·
[Integer verifier](d3_phase_blocks.py) ·
[Lean block results](../../WeightedChains/DThree/PhaseBlocks.lean) ·
[Lean counterexample to the normalized inequality](../../WeightedChains/DThree/HighDigits.lean)

The cardinality and equality assertions hold for `k = 2` in every dimension.
Positive integer weights on the five square-path traces cover dimensions 2
through 26. A fractional cover in dimension 12 and a product inequality
cover every dimension from 27 onward. The Lean theorem applies to arbitrary
labelled families.

For general `k ≥ 2`, the path-polynomial manuscript gives a cubic sufficient
bound `n ≥ k + 1 + 8192 k³` and proves uniqueness throughout the cardinality
range `k ≤ n ≤ 2k` of Appendix B. It also proves both assertions for all
sufficiently large `n` if `n ≥ C k² log(n+1)` for an absolute constant `C`,
or if `k² ≥ 10⁷ n log(n+1)`. These include every fixed positive ratio
`k/n`. On the square sequence, positive rational fibre covers prove both assertions for
separations 3 through 8. At dimension 36 and separation 6 the unique maximum
is the family of rank 16 modulo 19, with 289,371,377,505,251,128,004 members.
At dimension 49 and separation 7 the only maximizers are ranks 7 and 8 modulo 22, each taken as a separate residue family. At dimension 64 and separation 8, residue 21 modulo 25 is the unique maximizer, with 15,738,486,662,571,585,395,815,752,009,496,033,500 members.
The square sequence for arbitrary separation remains open here. The general
asymptotic arguments are given in the manuscript. Lean checks the
separation-two theorem, the polynomial identity, the block contraction,
the weighted reserve inequality and the arithmetic alternatives for the
three bit moves.

[Path-polynomial proof](../../output/pdf/d3-path-polynomials.pdf) ·
[Lean theorem](../../WeightedChains/DThree/PathPolynomial/Main.lean) ·
[Independent integer verifier](d3_two_paths.py)

Simultaneous one-rank shifts above and below a cut also admit an exact bipartite matching test. The shifted ranks on each side are mutually separated. The test allows arbitrary labelled subsets of them and arbitrary deletions from the central family, including deletions shared by both tails. Across 548 parameter pairs with `n ≤ 200`, 3,868 choices of cut and direction gave zero gain. A second search allowed shifts of every size up to half the modulus and found zero gain in 11,352 comparisons across 86 parameter pairs. For a single pair, `python3 d3_phase_exchange.py 64 --k 8 --tail-shifts` checks every central cut and both directions.
[Two-sided exchange verifier](d3_phase_exchange.py)

The earlier fixed-separation proof gives the fully formalized uniform bound
`n ≥ k + 1 + 3 k² 4ᵏ`.
[Earlier proof](../../output/pdf/d3-eventual-exactness.pdf) ·
[Lean declarations](../../WeightedChains/DThree/Eventual/Main.lean)

At `n = 2k + 1` a separate exact flow check covers `2 ≤ k ≤ 15`.
Take any two ranks outside the lower central residue whose difference is at
least `3k + 1`. Every nonempty labelled subset of their union conflicts with
strictly more members of the lower central family than it contains. Thus
even simultaneous additions from both ranks, with unrestricted deletions
from the central family, strictly decrease its size. The check covers 6,125
rank pairs. Its capacities are integers and use the biregularity of each
pair of adjacent digit-count types.
[Reproduce the two-rank calculation](d3_two_rank_exchanges.py)

The sections below record the earlier investigations chronologically. References to the first open diagonal refer to its status before the capped-path proof above.

## The first open diagonal

On `n = 2k + 1`, the maximum is the middle-layer size plus `n + 1` for
`2 ≤ k ≤ 12` and for every `k ≥ 10,000`. The two central residues are the
only maximizers in those ranges. The intermediate values on this diagonal
remain open in this investigation.
For growing dimensions the same argument proves cardinality and uniqueness
uniformly for all sufficiently large `n` with `0 < n − 2k ≤ n / 10,000`.
This includes every sequence with a positive sublinear offset above twice
the separation.

The finite cases have strictly positive rational fibre covers. The verifier
checks every digit-count type and positive support on every local cover edge.
For growing `k`, the proof bounds missing middle edges by the deficit of a
central antichain, then shows that words far outside it force many missing
edges. An atom and a coatom together force at least `binom(2k − 1, k)`.

Lean proves the full bound of 161 and its two equality cases at `(n,k) = (5,2)`.
It also proves the normalized matching inequality, the central-band loss
estimate, the atom–coatom obstruction, the logarithmic gain from balancing
digit counts, the Hamming-ball estimate for orbit sizes, and equality rigidity when all middle edges are hit. The other ten
finite cases use the rational verifier. The proof for growing dimensions
is given in the manuscript.

[Read the argument](../../output/pdf/d3-first-diagonal.pdf) ·
[Verify the finite certificates](d3_first_diagonal.py) ·
[Lean development](../../WeightedChains/DThree/Diagonal/)

## A regular-fibre LYM reduction

For \(0\le r\le 3k\), put

\[
a_r=[q^r](1+q+q^2+q^3)^k.
\]

Fix a `k`-set \(S\subseteq[n]\) and a word \(z\) on its complement.  The
corresponding fibre is a copy of \(C_4^k\).  The intersection of a
`k`-separated family \(B\) with this fibre is an antichain, so normality of
the product of chains gives

\[
  \sum_{x\in B,\ x_{-S}=z}\frac{1}{a_{|x_S|}}\le 1. \tag{1}
\]

It follows that the conjectured cardinality bound is proved if one can find
nonnegative fibre weights \(\lambda(S,z)\) such that

\[
  \sum_{|S|=k}\frac{\lambda(S,x_{-S})}{a_{|x_S|}}\ge1
  \quad\text{for every }x\in P_n, \tag{2}
\]

with equality on \(A^-\).  Indeed, multiplying (1) by the fibre weights and
summing bounds \(|B|\) by \(\sum_{S,z}\lambda(S,z)\).  Every `k`-fibre meets
\(A^-\) in one complete local rank, because the local ranks
\(0,\ldots,3k\) are a complete residue system modulo \(3k+1\).  Equality in
(2) on \(A^-\) therefore forces

\[
  \sum_{S,z}\lambda(S,z)=|A^-|.
\]

Coordinate averaging lets us take \(\lambda\) to depend only on the outside
type \(z=(z_0,z_1,z_2,z_3)\).  If
\(t=(t_0,t_1,t_2,t_3)\) is the type of \(x\), condition (2) becomes the
finite inequality

\[
 \sum_{\substack{u\le t\\u_0+u_1+u_2+u_3=k}}
 \left(\prod_{i=0}^3\binom{t_i}{u_i}\right)
 \frac{\lambda(t-u)}{a_{u_1+2u_2+3u_3}}\ge1. \tag{3}
\]

This is a much smaller certificate than the all-good-chain linear program,
but it still proves the bound for arbitrary labelled families, not merely
coordinate-symmetric ones.

There is also a compact exponential-generating-function form.  Define

\[
K_k(X)=\sum_{|u|=k}\frac{X^u}{u!\,a_{u_1+2u_2+3u_3}},\qquad
\Lambda(X)=\sum_{|z|=n-k}\lambda(z)\frac{X^z}{z!}.
\]

Then (3) says coefficientwise

\[
  K_k\Lambda\ \ge\ \frac{(X_0+X_1+X_2+X_3)^n}{n!}, \tag{4}
\]

with equality on the monomials in the candidate rank residue.

## A closed certificate at `n = 2k`

The fibre method gives an especially short proof at the boundary of
Appendix B.  Use

\[
  \lambda(S,z)=\frac{a_{|z|}}{\binom{2k}{k}}.
\]

For a word \(x\), pair each `k`-set \(S\) with its complement.  If the two
local ranks are \(r,s\), the paired coverage is

\[
 \frac1{\binom{2k}{k}}
 \left(\frac{a_s}{a_r}+\frac{a_r}{a_s}\right)
 \ge \frac2{\binom{2k}{k}}.
\]

Summing over the complementary pairs gives coverage at least one.  At the
middle rank \(3k\), symmetry gives \(a_s=a_{3k-s}=a_r\), so equality holds.
This proves cardinality optimality at \(n=2k\).  The argument in fact works
with the local rank numbers of \(\{0,\ldots,d\}^k\) for every `d`.

## Exact results beyond Appendix B

The type system (3) was solved and then rationalised.  Exact arithmetic
checks nonnegativity of every weight, every coverage inequality, equality on
the candidate types, and the total weight.  This gives computer-assisted but
fully exact proofs of the cardinality assertion in the following cases:

| \(n\) | \(k\) | \(|A^-|\) | outside types | positive weights | certificate SHA-256 |
|---:|---:|---:|---:|---:|:---|
| 5 | 2 | 161 | 20 | 20 | `bef321e3115e10f9bfb6dd870d5f45f48827827778c24ed35a9efab8a8c93bbd` |
| 7 | 3 | 2,136 | 35 | 35 | `d67e725323b8c68d6924783478f697103c1d406d41a9cbae7fecc92f01db532c` |
| 9 | 4 | 30,286 | 56 | 53 | `4291640777cb9a355655029102574b988ac4ec94314675d416102aaad3e253b7` |
| 11 | 5 | 440,496 | 84 | 76 | `37ded3143ad2a5a768bab6283eb148c79591bef200135f9a6a05a84b199016c1` |
| 14 | 2 | 38,371,818 | 455 | 453 | `480581e02917f49d2a677919e48b6c7c65a1b74bc3af130b40062533faa1cced` |

All five cases are outside the range \(n\le2k\) of Appendix B.  The first
four entries are the first open dimension \(n=2k+1\) for their respective
values of `k`.
Stable floating-point certificates exist in every first-open case through
\(k=10\), and nominally through \(k=12\), although the last two quadratic
fits are less well-conditioned.  Broader numerical sweeps also found
certificates for `k = 2` through `n = 20` and again at `n = 25`, and for
`k = 3` through at least `n = 17`.  These floating-point sweeps are evidence
only.

Exact labelled maximum-independent-set calculations give optimum 161 for
\((n,k)=(5,2)\) and 622 for \((6,2)\).  If both prescribed families are
forbidden in the \((5,2)\) calculation, the optimum drops to 160.  Extensive
type-orbit, block-orbit, local-augmentation, and modular-code searches found
no larger family.

## Structure at the first open dimension

Let \(n=2k+1\), so that the lower candidate residue is zero.  In this case

\[
 A^-=L_0\cup L_{3k+1}\cup L_{6k+2};
\]

that is, the middle layer together with the bottom word and all \(2k+1\)
coatoms.  There is a natural candidate-tight starting weight

\[
  \lambda_0(z)=
  \frac{a_{-\operatorname{rk}(z)\bmod(3k+1)}}{\binom{2k+1}{k}}.
\]

Write \(\lambda=\lambda_0\mu\).  If \(x\) is a candidate word and \(Z\)
is the type of a uniformly random \((k+1)\)-subset of its coordinates, then
candidate tightness reduces exactly to

\[
  \mathbb E_x\mu(Z)=1. \tag{5}
\]

This exposes the candidate equations as multivariate-hypergeometric
averages.  Reliable numerical solutions through \(k=10\) can be chosen so
that, on each outside-rank residue, \(\mu\) is quadratic in the digit counts;
one convenient six-term form is

\[
 \mu(z)=\alpha_r+\beta_rz_1+\gamma_rz_2+\delta_rz_3
       +\varepsilon_r(z_1)_2+\phi_r(z_2)_2,
 \qquad r=\operatorname{rk}(z)\bmod(3k+1). \tag{6}
\]

The basis has a U-statistic explanation.  With \(N=2k+1\), population rank
\(R\), and population digit counts \(T_j\),

\[
 H_j(z)=\frac{2k+1}{k+1}(2\operatorname{rk}(z)-(3k+1)-j)z_j
\]

is an unbiased estimator of \((R-(3k+1))T_j\), after the harmless endpoint
convention for the two sample ranks just above \(3k+1\).  Analogous
quadratic statistics estimate \((R-(3k+1))(T_j)_2\).  Their expectations
therefore vanish on the central candidate slice.  The missing step is a
uniform choice of the residue-dependent coefficients in (6) for which every
outsider coverage is visibly at least one.

Several forced boundary values do have closed forms:

\[
\begin{aligned}
 \mu(k+1,0,0,0)&=1,\\
 \mu(k,1,0,0)=\mu(0,0,1,k)&=\frac{2k}{k+1},\\
 \mu(0,0,0,k+1)&=\frac1k,\\
 \mu(0,0,2,k-1)&=
 \frac{2(2k^3+k^2-2k+1)}{k(k+1)^2}.
\end{aligned} \tag{7}
\]

They force the observed optimal maximum deviation

\[
  \max_z\mu(z)-1=\frac{3k^3-5k+2}{k(k+1)^2}, \tag{8}
\]

which the quadratic linear program attains for every reliably checked
\(k\le10\).  This is a rational-in-`k` spine for a possible uniform proof,
but not yet the whole certificate.

## What failed, and why

- **Natural rank-only fibre weights.**  The weights \(\lambda_0\) are exact
  on the candidate but under-cover some outsider types (already by a factor
  `0.6` for \((n,k)=(5,2)\)).  Allowing arbitrary weights but requiring the
  final coverage to depend only on global rank is also infeasible.

- **Scalar degree elevation.**  Multiplying a certificate polynomial by
  \((X_0+X_1+X_2+X_3)/(n+1)\) preserves coverage, but multiplies its cost by
  four and over-covers the new candidate.  Coefficientwise thinning cannot
  repair this even in the first `4 -> 5` test for `k = 2`.

- **A product factor.**  A sharp certificate at \(2k+1\) cannot simply be
  multiplied by a positive exponential-generating-function factor to give
  the next dimensions; this fails already for \((k,n)=(2,6)\).

- **Disjoint `k`-blocks.**  Pairing complementary blocks gives the clean
  \(n=2k\) proof, but the corresponding noncentral phase inequalities fail.
  Coarser Latin/transversal relaxations can actually exceed the modular
  construction; the omitted constraints between coordinates in distinct
  blocks are essential.

- **Independent chain-product lifting.**  Suppose a short symmetric chain
  \(C\) has width `k` and take \(C\times C_4\).  A symmetric product chain
  through a corner uses `k + 1` coordinates, while a full good chain would
  have to discard all occurrences of an old active coordinate in a very
  short end segment.  A deficit count shows that, for every \(k\ge2\), at
  least one corner lies on no good chain contained in this product block.
  The smallest example is the width-two chain with transition word `01` and
  rank span two in \(C_4^2\).  Hence a valid induction would have to move
  weight between distinct old-chain blocks.

- **In fact, an exact good-chain cover need not exist at all.**  The first
  counterexample is already \((n,k,d)=(4,3,3)\), inside the easy cardinality
  range of Appendix B.  Here is a short dual certificate.  Give potential
  `+1` to the four types

  \[
    (4,0,0,0),\quad(3,0,1,0),\quad(0,1,0,3),\quad(0,0,0,4),
  \]

  potential `-1` to \((2,2,0,0)\) and \((0,0,2,2)\), and zero to every
  other type.  The total potential of the vertices is

  \[
    1+4+4+1-6-6=-2. \tag{9}
  \]

  Every good chain has nonnegative potential.  It contains at most one of
  the two negative types, since representatives of those types differ in all
  four coordinates.  Consider a chain through a lower negative vertex
  `0011`.  A symmetric good chain containing rank two must start there; to
  gain eight in at most three coordinates it must end at a vertex of type
  \((0,1,0,3)\), of potential `+1`.  A full chain has rank span nine.  If
  its bottom rank is zero, it contains `0000`; if its bottom rank is one,
  capacity forces its top to have type \((0,1,0,3)\); it cannot start at
  rank two because the three largest remaining coordinate capacities of
  `0011` sum to only eight.  Reflection handles the upper negative type.
  Hence a nonnegative exact weighted cover would express the negative total
  (9) as a nonnegative sum of chain potentials, a contradiction.

  This does not affect the extremal statement, which is true here by
  Appendix B.  It shows that the paper's exact weighted-decomposition
  sufficient condition cannot be the general `d = 3` proof.  The fibre
  certificates above are deliberately *over*covers away from the candidate,
  and so escape this obstruction.

- **The endpoint condition from the paper.**  At \(n=6k+2\), the candidate
  point \(1^n\) starts no good chain: `k` active coordinates have only `2k`
  upward capacity, less than the full span `3k`, while a symmetric chain from
  that point would be too long.  For the first case \((n,k)=(14,2)\), however,
  an exact punctured cover of cost \(|A^-|-1\) avoids \(1^{14}\).  It proves
  that every maximum family must contain this point (and, by reflection,
  \(2^{14}\)).  Thus the obstruction is to the paper's particular uniqueness
  propagation, not a counterexample to cardinality.

## Remaining lemma

A stronger sufficient statement suggested by the original fibre search is:

> For every \(n\ge2k\), there are nonnegative type weights
> \(\lambda(z_0,z_1,z_2,z_3)\), with \(z_0+z_1+z_2+z_3=n-k\), satisfying
> (3), with equality on all types in the lower central residue.

Appendix B handles \(n\le2k\), so this lemma would prove the cardinality
part of the equal-sided `d = 3` conjecture.  It is true in every exact and
numerical instance checked.  The first target should be \(n=2k+1\), using
(5)--(8).  Even after that, one needs either a genuinely multi-state lifting
argument or a direct all-`n` construction.  Finally, equality/uniqueness will
need a replacement for the positive-start condition, which genuinely fails
for `d = 3`.

## Reproducibility pointers

The main scratch programs and logs are under `.context/d3_countersearch/`:

- `exact_fiber_cover.py` constructs and checks the rational certificates;
- `scaled_fiber_feasibility.py` performs the stable general feasibility test;
- `first_open_poly_scaled.py` tests the first-open polynomial ansatz;
- `exact_fiber_n7_k3.log`, `exact_fiber_n9_k4.log`,
  `exact_fiber_n11_k5.log`, and `exact_fiber_n14_k2.log` record exact runs;
- `exact_punctured_n14_k2.py` records the punctured good-chain certificate.

All of these are research scratch files rather than changes to the paper.
