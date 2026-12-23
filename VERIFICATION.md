# Checking the equivalence

The [toolchain](lean-toolchain) pins Lean 4.36.0. The [manifest](lake-manifest.json)
fixes [Mathlib at fc4f59e](https://github.com/leanprover-community/mathlib4/tree/fc4f59e577feb1a4956671bc04ac18aaaf8cd842)
and the transitive dependencies. The [Comparator configuration](comparator.json)
is at the repository root.

## Reproduce the comparison

Run the following on Linux with the Lean Comparator sandbox available.
The first command fetches the Mathlib cache.

```sh
lake exe cache get
lake build Solution Challenge
lake comparator --config comparator.json
lake comparator --config comparator.json --paranoid
```

[Challenge.lean](Challenge.lean) imports only
`Mathlib.ModelTheory.Satisfiability`. It contains one intentional `sorry`
for comparison. [Solution.lean](Solution.lean) uses the proof library
and has no dependency on `Challenge`.

## Use the theorems

The examples below use the two directions separately. Save the following as
`Check.lean` outside the project and run `lake env lean /path/to/Check.lean`
from the repository root.

```lean
module
import Solution

open FirstOrder FirstOrder.Language NTP2Resilience

#print axioms NTP2Resilience.ntp2_iff_resilient

example {L : Language.{0,0}} (T : L.Theory) (h : ¬ TP₂ T) :
    Resilient T :=
  (ntp2_iff_resilient T).mp h

example {L : Language.{0,0}} (T : L.Theory) (h : Resilient T) :
    ¬ TP₂ T :=
  (ntp2_iff_resilient T).mpr h
```

## Local verification

| Check | Outcome |
| --- | --- |
| Independent compilation | The challenge compiled with just Lean and the pinned dependencies. Its export was identical to the Lake build's challenge export. |
| Compiled declarations | The type of the theorem and the types and bodies of all six definitions match. |
| Axiom audit | Only `propext`, `Classical.choice` and `Quot.sound` occur, including in the dependency closure of the private declarations. |
| Comparator | The default and paranoid modes accepted all configured targets. |
| Kernel replay | con-ron, con-leche, NanoDa, leanchecker-paranoid and Lean4Lean accepted the solution export. Both con-ron and con-leche also compared the solution with the independent challenge. |
| Registry preparation | The v0.4 metadata, Lean source requirements, challenge imports and local Verso rendering were checked. |

The local checks ran on macOS with precomputed exports and without
the Linux sandbox. Palomar performs its own verification and review
of the submitted commit.
