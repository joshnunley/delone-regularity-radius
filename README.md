# The regularity radius of Delone sets grows linearly with dimension

Lean 4 companion to Joshua Nunley’s paper. The main question is when every match of two pointed patches must extend, by the very same Euclidean motion, to a symmetry of the entire set.

**Scope.** Every numbered statement of the paper is stated in Lean and proved from **one cited theorem**. This is Green’s theorem on large primitive groups of unitary matrices (*On the width of transitive sets*, Proposition 4.2 in arXiv:1802.01904v3), whose published proof uses the classification of finite simple groups. It appears as the visible hypothesis [`GreenAlternating`](Delone/Green.lean) and is not proved here. The upper bounds that are linear in the dimension depend on it. The lower bounds, the separation of local groups, the propagation lemma, a recognition radius quadratic in the dimension and the prescribed window are proved without any hypothesis of this kind.

[`main_results`](Delone/Main.lean) collects the linear statements with one absolute integer B.

| Paper | Where to start | Cited input |
|---|---|---|
| Theorem 1.1, linear recognition radius | [`radius`](Delone/Radius.lean) with [`linear_bound`](Delone/Blocks.lean) | `GreenAlternating` |
| Display (1.1), upper bound for the optimal multiplier | [`order`](Delone/Sharp.lean) | `GreenAlternating` |
| Display (1.1), lower bound 2d | [`radius_lower`](Delone/Sharp.lean), [`lower_examples`](Delone/Sharp.lean) | none |
| Graph and span, propagation | [`Data.joined`](Delone/Geometry.lean), [`Data.span`](Delone/Frame.lean), [`Plateau.propagate`](Delone/Propagation.lean) | none |
| Separation of the local groups | [`separation`](Delone/Separation.lean) | none |
| Chain length in separated groups | [`linear_bound`](Delone/Blocks.lean) | `GreenAlternating` |
| Drops of regular sets, upper bound | [`maxDrops_le`](Delone/Main.lean) | `GreenAlternating` for the linear form |
| Drops of regular sets, lower bound d − 2 | [`maxDrops_lower`](Delone/Main.lean) | none |
| Commutation on a finite patch | [`Data.local_commute`](Delone/Commute.lean) | none |
| Primitive quotient | [`primitive_linear`](Delone/Green.lean) | `GreenAlternating` |
| One expanding window | [`window`](Delone/Window.lean) | `GreenAlternating` for the linear reach |
| The same recovery as a program over any ordered field | [`Exec.reconstruct`](Delone/Algorithm.lean), [`Exec.reconstruct_correct`](Delone/Correct.lean) | none for correctness |
| Prescribed window | [`prescribed_window`](Delone/Prescribed.lean) | none |
| Recognition at a radius of order m d² R | [`quadratic_radius`](Delone/Packing.lean) | none |

[Proof guide](PROOFS.md) · [Reproduction and trust boundary](VERIFY.md) · [Printed definitions and statements](evidence/statements.txt) · [Axiom and dependency checks](evidence/dependencies.txt)

Version 1 assumed three inputs from group theory and representation theory and the published lower examples. The bound on subgroup chains of symmetric groups and the bound of Jordan type are now proved by elementary arguments, with worse constants than the cited theorems. The block decomposition, the scalar and centralizer arguments, the automorphisms of alternating groups, the spectral step and the lower examples are proved as well.

## Reproduce

Use Python 3.10 or newer and Lean via elan. With access to the pinned dependencies, run from this directory.

```sh
lake exe cache get
lake env python3 verify.py
```

The second command is the complete replay after setup. It checks the inventory, compiles the source into an empty temporary directory with warnings fatal, checks both reports and runs the Lean distribution’s kernel replay tool. See [VERIFY.md](VERIFY.md) for offline use. This is a mathematical formalization. It does not measure runtime complexity or certify an unknown set from unpromised observations.

## The program

[Algorithm.lean](Delone/Algorithm.lean) contains the reconstruction from one expanding window as a function. It is written for an arbitrary field with a linear order and has no other access to the coordinates, so it uses only field operations, equality and order tests. Its input is a function that lists the sites within a given distance of the starting site. [Correct.lean](Delone/Correct.lean) proves that it returns one site per orbit and generators of the symmetry group for every Delone set with coordinates in an ordered subfield of ℝ under the promises of the theorem, including ℝ itself. [Run.lean](Delone/Run.lean) runs it over ℚ on three periodic sets on the line and on the square lattice. The search over all tuples of sites is slow in higher dimensions.

## Worked example

On the integer line, closed balls of radius 1/2 cover and distinct sites are at least 1 apart. Integer translations act transitively. With one promised orbit, the representative search starts with the origin alone. The prescribed radius is
`2·1·(1/2) + 16·(1+1)·(1/2) + 2·(5+1)·(1/2) = 23`.
[Example.lean](Delone/Example.lean) proves this instance of the prescribed-window theorem. The bound is sufficient and need not be the first successful radius.

[Controls.lean](Delone/Controls.lean) exhibits the risk of skipping the final comparison. On two representatives a split and two separate group drops can consume the first three transitions. The fourth is the first simultaneous equality. This is a test of the counting argument. It makes no realizability claim for such a schedule in a Delone set.

## Authorship

OpenAI Codex (GPT-6) developed the mathematics and the written proofs under the author’s direction. Claude (Anthropic) formalized the finite group theory, the lower examples and the program in Lean (23 of 64 modules and changes to seven others), working from the written proofs by Codex, which also wrote the remaining modules. The elementary replacements for two of the cited group theorems follow published arguments named in the [proof guide](PROOFS.md) and were put together by Claude. No independent person has reviewed the proofs.
