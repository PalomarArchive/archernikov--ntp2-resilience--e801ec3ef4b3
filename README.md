# NTP₂ and resilience

**Theorem 7.2.** A first-order theory is NTP₂ if and only if it is resilient.

This repository proves the equivalence in Lean 4. The source is Section 7
of *Simplicity and cuts in indiscernible sequences*, draft of December 18,
2026. The formulation follows [Ben Yaacov and Chernikov, Definition 4.8,
Remark 4.9(i) and Question 4.14(i)](https://arxiv.org/abs/1207.0289).

[Statement](Challenge.lean#L65) · [Proof](Solution.lean#L19) ·
[Verification](VERIFICATION.md) · [Metadata](formalization.yaml)

```lean
theorem ntp2_iff_resilient (T : L.Theory) : ¬ TP₂ T ↔ Resilient T
```

The declaration is `NTP2Resilience.ntp2_iff_resilient`. Import `Solution`
to use it. The [challenge](Challenge.lean) contains the six definitions
and the statement, with no imports from the proof library.

## What the two conditions say

A formula $\varphi(x;y)$ witnesses $\mathrm{TP}_2$ if there are a fixed
$k\ge 2$ and an array $(a_{ij})_{i,j<\omega}$ such that each row is
$k$-inconsistent and every choice of one instance per row is consistent.
The theory is $\mathrm{NTP}_2$ if there is no such formula.

For resilience, let $(e_i)_{i\in\mathbb Z}$ be indiscernible. Suppose
$f_0=e_0$ and $(f_j)_{j<\omega}$ is indiscernible over all $e_i$ with
$i\ne 0$. For each formula $\varphi(x;y)$, consistency of
$\{\varphi(x;e_i):i\in\mathbb Z\}$ must imply consistency of
$\{\varphi(x;f_j):j<\omega\}$.

Both definitions test consistency on finite parts. The language is
single-sorted. Symbols, model domains and tuple index types lie in
`Type 0`. The language may be uncountable, and the proof applies to
arbitrary theories.

## Reading the proof

[Equivalence](NTP2Resilience/Equivalence.lean) proves the two directions.

* **Resilience implies NTP₂.** Starting with a TP₂ array,
  [Column](NTP2Resilience/Column.lean) extracts a column and a row
  through their common entry. The column is consistent and the row is
  inconsistent. The indiscernibility conditions give a failure of
  resilience.
* **NTP₂ implies resilience.** Suppose resilience fails. The lemma
  [`uniformFailure`](NTP2Resilience/Equivalence.lean#L24) gives a uniform
  bound on inconsistency along the second sequence. If the original
  formula yields arbitrarily large finite grids, it has TP₂. Otherwise,
  [Extract](NTP2Resilience/Extract.lean) gives the configuration indexed
  by two orders in Lemma 7.4. [Prefix](NTP2Resilience/Prefix.lean) fixes
  the first failed consistency test. [Partitions](NTP2Resilience/Partitions.lean)
  and [Schedule](NTP2Resilience/Schedule.lean) prove and iterate the
  replacement step. [Tests](NTP2Resilience/Tests.lean) and
  [Grids](NTP2Resilience/Grids.lean) convert the resulting instances
  into finite grids for a single first-order formula, again giving TP₂.

[Step](NTP2Resilience/Step.lean), [Chain](NTP2Resilience/Chain.lean)
and [Moves](NTP2Resilience/Moves.lean) construct the elementary
extensions and automorphisms used in the extraction.

## Build and compare

With the pinned toolchain, run the following from the repository root.
The first command downloads the Mathlib cache.

```sh
lake exe cache get
lake build Solution Challenge
lake comparator --config comparator.json
```

The last command uses Comparator's Linux sandbox. The single `sorry` in
`Challenge.lean` marks the statement to be compared. The solution has
no proof holes. See [VERIFICATION.md](VERIFICATION.md) for a Lean client
example and local checks, and [NOTICE](NOTICE) for the origins of the code.
