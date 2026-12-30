# Degree Lower Bound for Triangle-Free Diameter-2 Graphs (Erdos 133)

Unconditional pure-Mathlib Lean 4 formalization of `Erdos133.erdos_133.variants.lower_bound` from `google-deepmind/formal-conjectures` (`FormalConjectures/ErdosProblems/133.lean`).

## Proof Overview

Self-contained proof via the Moore bound n <= d^2 + 1 for diameter-2 graphs of maximum degree d, paired with the star graph K_{1,n-1} witnessing nonemptiness for n >= 3.

## Structure

- `Challenge.lean`: Exact problem definitions and statement.
- `Erdos133LowerBound.lean`: Self-contained pure-Mathlib proof.
- `Solution.lean`: Interface module matching `Challenge.lean` without `sorry`.
- `comparator.json` & `scripts/verify-comparator.sh`: Palomar Registry Comparator verification setup (Lean 4.35.0, NanoDa, `con-ron`).

## Verification

```bash
lake build
./scripts/verify-comparator.sh
```
