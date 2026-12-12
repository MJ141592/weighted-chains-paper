# Weighted chains

This repository contains the paper source and Lean 4 formalisation of *A
generalisation of Sperner's theorem using weighted chain decomposition*. The
formalisation is a standalone project built on mathlib; it is not intended for
direct inclusion in mathlib.

The publication has three complementary views:

- `main.tex` is the authoritative journal manuscript;
- `blueprint/` builds an interactive, theorem-level paper-to-Lean companion;
- `FORMALIZATION.md` records the detailed declaration map and the places where
  the Lean encoding is phrased differently from the paper.

The Lean kernel verifies the declarations linked by the Blueprint; where the
Lean encoding of a statement differs in form from the paper, the Blueprint
entry and `FORMALIZATION.md` say how.

## Counterexample to the general conjecture

In the equal-sided cube `{0,…,56}^5`, a 2-separated family exceeds the
proposed central residue family by at least 145 points. The same construction
disproves the bound for every fixed `k ≥ 2` at `n = 2k + 1` for all
sufficiently large `d`. [Proof and construction](notes/extension-research/equal-sided-counterexample.md)
· [Lean formalisation](WeightedChains/Counterexample.lean)

For `d = 3`, the conjecture holds for **every dimension at separation four** and
for **every separation `k ≥ 2` through `n = 2k+4`** (with `k ≤ n`).
In both ranges the individual lower and upper central residues are the only
maximizers. Positive path weights prove the first result. A deficit bound on
overlapping faces proves the second. At the square `(n,k) = (81,9)`, a
weighted cover by paths and pairs proves that ranks 9 and 10 modulo 28 are
the only maximizers, taken separately. The proofs combine exact integer and
rational certificates with Lean-checked lemmas. The unrestricted conjecture
remains open.
[Proofs (PDF)](output/pdf/d3-four-and-overlaps.pdf) ·
[Separation-four verifier](notes/extension-research/d3_separation_four.py) ·
[Face verifier](notes/extension-research/d3_deep_faces.py) ·
[Square verifier](notes/extension-research/d3_critical_square.py)

For **every `k ≥ 2` and `n ≥ k + 1 + 256 k² (k + 3)`**, Lean proves the
sharp bound and both equality cases. A path through the four constant words
gives coverage between `9/16` and `1` on a block of `64 k²` coordinates.
Independent blocks then give the result for arbitrary labelled families.
[Proof and square criterion](output/pdf/d3-cubic-and-cuts.pdf) ·
[Lean theorem](WeightedChains/DThree/PathPolynomial/Cubic.lean)

For `n = k²` and `k ≥ 100`, a separate Lean theorem gives a conditional
reduction to the proposed weighted lists, two systems of finite cut inequalities
and equations on tight cuts. For even `k`, the positive digit weights in the
proposed construction suffice in place of the tight-cut equations.
Constructing the profiles and verifying the cuts uniformly in `k`
remains open in Lean.
[Square criterion](WeightedChains/DThree/SquareCuts.lean) ·
[Proposed construction](notes/extension-research/d3-square-cover.tex)

The earlier capped-path proof gives a finite upper bound for arbitrary labelled
families. Its asymptotic ratio to the central residue size is below `1.0008` over
sequences with growing dimension and below `1.00027` when `n/k² → 1`.
[Capped-path proof](output/pdf/d3-capped-paths.pdf) ·
[Lean equality theorem](WeightedChains/DThree/TwoDiagonals/Equality.lean) ·
[Lean third diagonal](WeightedChains/DThree/ThirdDiagonal/End.lean) ·
[Exact bound calculator](notes/extension-research/d3_capped_paths.py)

For `d = 3` and `k = 2`, the lower and upper central residues are exactly
the largest separated families in every dimension `n ≥ 2`. The Lean proof
combines positive square-path certificates with a contraction on disjoint
12-coordinate blocks. For general `k`, the companion manuscript proves
uniqueness for `k ≤ n ≤ 2k`, an explicit sufficient bound
`n ≥ k + 1 + 8192 k³`, and two asymptotic ranges on opposite sides of
`k = √n`. The conjecture for all parameter pairs remains open here.
[Path-polynomial proof](output/pdf/d3-path-polynomials.pdf) ·
[All-dimensions Lean theorem for separation two](WeightedChains/DThree/PathPolynomial/Main.lean)

For `d = 3` and `k = 3`, the same cardinality and equality conclusions hold for every `n ≥ 3`. A two-block argument and exact integer certificates prove the finite cases. A single block covers all larger dimensions. For arbitrary `k`, the conjecture holds for families determined by any `k` coordinates and the remaining rank, or by the two sums in any coordinate partition into two blocks. On `n = k²`, the unrestricted maximum is asymptotically at most 1.0361 times the central size.
[Separation-three proof and bounds](output/pdf/d3-phase-blocks.pdf) ·
[Exact verifier](notes/extension-research/d3_phase_blocks.py)

The earlier Lean development proves the uniform bound
`n ≥ k + 1 + 3 k² 4ᵏ` and identifies the equality cases for arbitrary
labelled families.
[Eventual exactness](output/pdf/d3-eventual-exactness.pdf) ·
[Lean theorem and effective criterion](WeightedChains/DThree/Eventual/Main.lean)

Moving any part of
an outer layer one rank toward the centre costs more points than it gains,
even when both neighbouring layers can be edited. In the range
`2k < n` and `3n ≤ 8k+2`, keeping a whole middle layer uniquely
determines the largest family containing it. At `n = 2k+1`, a separate
binomial bound also excludes edits to both outer tails even if points are
deleted from the middle.
[Proofs (PDF)](output/pdf/d3-layer-exchanges.pdf) ·
[Middle-layer rigidity](WeightedChains/DThree/MiddleRigidity.lean) ·
[Two-tail bound](WeightedChains/DThree/OuterEdits.lean)

## Lean formalisation

Install Lean through `elan`, then run:

```sh
lake exe cache get
lake build
./scripts/audit.sh
```

The project pins Lean 4.33.1 and the matching mathlib release, including the
exact transitive dependency graph in `lake-manifest.json`. Compiler warnings
are errors. The audit rejects incomplete or trust-expanding project
declarations, compiles every source module so an unimported draft cannot bypass
CI, requires every source module to belong to the root import closure, and
checks every theorem originating in a project module for nonstandard kernel
dependencies.

The source is arranged in the order of the paper:

- `Preliminaries`, `GoodChainResidues`, and `ResidueSymmetry`: the cube,
  separation, good chains, their unique distinguished residues, and reflection;
- `WeightedStrategy`, `WeightedUniqueness`, `UniquenessPropagation`, and
  `MainBound`: weighted double-counting and the equality/uniqueness machinery
  from Lemma 3.2;
- `DOne/` (umbrella import `WeightedChains.DOne`): the Section 4 recurrence and
  positivity proof, finite Boolean-chain model, layer incidence, reflection,
  the concrete positive weighted cover, and the resulting `d = 1` extremal
  cardinality and equality-classification theorems;
- `DTwo/` (umbrella import `WeightedChains.DTwo`): ternary types, trinomial
  coefficients and Pascal recurrence,
  type-orbit cardinalities, concrete/reflected basic chains, metachain
  uniformity, the corrected basic-chain sufficiency geometry, and the
  auxiliary, inner, and pointwise starting-weight recurrences with their
  positivity proofs, the concrete fractional cover, and the complete `d = 2`
  cardinality and uniqueness theorem;
- `MainTheorem`: the paper's unified extremal cardinality and equality
  classification theorem for `d = 1` or `d = 2`;
- `Asymptotics`: the conclusion's arbitrary-`d` limit theorem for the maximum
  density of a `k`-separated family;
- `Appendices/` (umbrella import `WeightedChains.Appendices`): the independent
  weighted proof of Sperner's theorem and the arbitrary-`d`, `n/2 ≤ k ≤ n`
  result, including the internally proved symmetric-chain decomposition and
  cuboid extension.

See `FORMALIZATION.md` for the full theorem map and design decisions.

## Interactive paper companion

Build the Blueprint and its stable per-result links with:

```sh
./blueprint/scripts/build-site.sh
```

The generated multi-page site is under `blueprint/_out/site/html-multi/`.
Publication links use `/theorems/<slug>/`, a stable redirect layer generated
from Verso's manifest rather than its internal page layout. The PDF link macro
`\leanblueprint` is defined in the preamble of `main.tex`, and the blueprint
finds each linked statement by its `\label` or `% blueprint-begin/end` markers
rather than by line number, so the manuscript can be edited freely (see
`blueprint/README.md`).

GitHub Pages deployment is intentionally gated by the repository variable
`ENABLE_PAGES=true`; the site can therefore be checked in CI before a canonical
public repository and Pages deployment are approved.

## LaTeX build

With a current TeX Live installation and `latexmk` on `PATH`, run:

```sh
latexmk -pdf main.tex
```

The Blueprint does not rewrite or preprocess the manuscript. `main.tex` is
self-contained: the `[Lean formalisation]` badges are produced by the
`\leanblueprint` macro in its preamble, and a journal build without them only
needs `\leanlinksfalse` after that macro's definition.
