# Reproduction and trust boundary

The development uses Lean 4.34.1, toolchain commit `5045d0056413266e57c625dcd7c365b10e377c52`, and Mathlib v4.34.1 at `d13f23b723b8a846827a245b89c10fc7d3f11612`. See [lean-toolchain](lean-toolchain), [lakefile.toml](lakefile.toml) and [the full dependency lock](lake-manifest.json). Python 3.10 or newer is sufficient. Its standard library handles the checks.

## Procedure

From a clean checkout with elan, provision the dependencies once with `lake exe cache get`. Keep the lock file. Run the complete check with

```sh
lake env python3 verify.py
```

An offline host with the same compiler and compiled packages can instead put the toolchain's bin directory on PATH and the compiled dependency library directories on LEAN_PATH, then run `python3 verify.py`. Use only the pinned Mathlib and transitive dependencies. The recorded development runs used this offline method on Linux. The project does not ship compiled objects. To check only the released files without Lean, use `python3 inventory.py`. For a changed development copy, edit and test its Lean sources separately. This release checker deliberately rejects changed files.

## Checks performed

1. [inventory.py](inventory.py) checks [SHA256SUMS](SHA256SUMS) against every file other than that list and the root .git, .lake and `__pycache__` directories. It checks the release pins, matches [modules.txt](modules.txt) to the Lean sources, conservatively scans for forbidden tokens and checks the set of audit roots. It rejects nine in-memory changes covering a missing proof, an extra assumption, a binary, added source, duplicate module, two pin changes and two altered audit records. This stage tests content consistency.
2. [verify.py](verify.py) builds 64 modules in dependency order in a new temporary directory with warnings fatal and no prior project objects. [Statements.lean](Statements.lean) displays selected hypotheses, definitions and endpoints. [Audit.lean](Audit.lean) collects the axioms used by each of 36 named declarations. Only `propext`, `Classical.choice` and `Quot.sound` are allowed. The audit walks the transitive project dependencies and requires named intermediate results. It rejects any use of `GreenAlternating` outside the five results that state it, and any use of the linear chain bound in the prescribed window, the program, the quadratic radius and the lower bounds. The fresh reports must agree up to whitespace with the [definitions and statements](evidence/statements.txt) and [audit output](evidence/dependencies.txt).
3. The toolchain's `leanchecker -v` replays every project module. Its arguments are module prefixes. The runner compares the full replayed name list, including the two reporting modules, with the expected inventory. A successful run ends with `PASS compiled and replayed 64 modules`.

The negative mathematical controls in [Controls.lean](Delone/Controls.lean) and [Example.lean](Delone/Example.lean) are kernel-checked proofs, separate from the file mutations. They cover a tangent neighbor, repeated groups, a split without a group change, temporally disjoint drops, a missing final comparison, unrelated subgroups of the same order, joint labels, one-sided membership and the one-dimensional endpoints.

## Interpretation

The Lean release, its libraries, the pinned dependency build and the host environment remain trusted. The lock records the intended sources. The driver checks the lock and the compiler version, but cannot authenticate a preinstalled Mathlib tree. File hashes detect changes relative to the accompanying manifest. They do not authenticate authorship. The kernel replay checks the Lean terms. Mathematical assumptions that appear as ordinary arguments to those terms remain visible in the [proof guide](PROOFS.md). This is particularly important for `GreenAlternating`, the one cited theorem behind the linear upper bounds.
