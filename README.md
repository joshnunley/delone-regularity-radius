# The regularity radius of Delone sets grows linearly with dimension

Lean 4 companion to Joshua Nunley’s paper. The main question is when every match of two pointed patches must extend, by the very same Euclidean motion, to a symmetry of the entire set.

**Scope.** The linear radius theorem is conditional in this development. The geometric proof is checked from the actual covering, spacing and type hypotheses. The group reduction is checked from explicit inputs about finite groups and complex representations. The paper supplies these inputs in writing. The larger prescribed window is proved directly by a volume argument and needs none of those group inputs.

| Result | Where to start | Additional inputs |
|---|---|---|
| Exact orbit count, extension of each match and one-way determination | [`radius`](Delone/Radius.lean) | One uniform bound on subgroup chains in separated finite orthogonal groups |
| Group reduction, linear recognition, transitivity and regular-set drops with a common constant | [`criterion`](Delone/Blocks.lean) | `PermutationBound` and `RepresentationInput` |
| Dimension order for the one-type infimum | [`order`](Delone/Order.lean) | The two preceding structural inputs and published lower examples |
| First successful test and recovery of representatives and generators | [`window`](Delone/Window.lean) | Uniform chain bound, supplied orbit and covering promises |
| Exact finite match enumeration | [`finite_search`](Delone/Enumeration.lean) | Closed covering and spacing, valid radii |
| One prescribed observation | [`prescribed_window`](Delone/Prescribed.lean) | Supplied promises, no classification or chain estimate |

[Proof guide](PROOFS.md) · [Reproduction and trust boundary](VERIFY.md) · [Printed definitions and statements](evidence/statements.txt) · [Axiom and dependency checks](evidence/dependencies.txt)

## Reproduce

Use Python 3.10 or newer and Lean via elan. With access to the pinned dependencies, run from this directory.

```sh
lake exe cache get
lake env python3 verify.py
```

The second command is the complete replay after setup. It checks the inventory, compiles the source into an empty temporary directory with warnings fatal, checks both reports and runs the Lean distribution’s kernel replay tool. See [VERIFY.md](VERIFY.md) for offline use. This is a mathematical formalization. It does not implement a coordinate oracle, measure runtime complexity or certify an unknown set from unpromised observations.

## Worked example

On the integer line, closed balls of radius 1/2 cover and distinct sites are at least 1 apart. Integer translations act transitively. With one promised orbit, the representative search starts with the origin alone. The prescribed radius is
`2·1·(1/2) + 16·(1+1)·(1/2) + 2·(5+1)·(1/2) = 23`.
[Example.lean](Delone/Example.lean) proves this instance of the prescribed-window theorem. The bound is sufficient and need not be the first successful radius.

[Controls.lean](Delone/Controls.lean) exhibits the risk of skipping the final comparison. On two representatives a split and two separate group drops can consume the first three transitions. The fourth is the first simultaneous equality. This is a test of the counting argument. It makes no realizability claim for such a schedule in a Delone set.
