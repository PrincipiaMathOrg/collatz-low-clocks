# Collatz from the low clocks

A machine-checked reduction of the Collatz conjecture, in Lean 4 with Mathlib.

> **The Collatz conjecture is open, and this repository does not prove it.** It proves that the official statement
> follows from one explicit hypothesis, `RemainingLowClocks`. That hypothesis is open.

## The main theorem

```lean
theorem CollatzConjecture.LowClocks.collatz_conjecture_of_remainingLowClocks
    (h : RemainingLowClocks) (n : ℕ) (hn : n > 0) : ∃ m, collatzStep^[m] n = 1
```

It is in [`Collatz/LowClocks.lean`](Collatz/LowClocks.lean). Its conclusion is the statement of
[`Challenge.lean`](Challenge.lean): DeepMind's [formal-conjectures](https://github.com/google-deepmind/formal-conjectures)
statement, with two edits to its imports and metadata that do not change it (its header lists them). The theorem uses
only the axioms `propext`, `Classical.choice` and `Quot.sound`, as `lake env lean Axioms.lean` prints.

## What is proved and what is open

The proof is a strong induction over *parents*: positive integers `b` with `b ≡ 1 (mod 9)`. A parent passes when
`ReachesOne b ↔ ReachesOne (9b − 1)`, and the induction hypothesis `TriplingAgreementBelowWith R ReachesOne b` says that
every parent `c` with `R c < R b` passes, for a rank function `R`. The core ledger reduces the conjecture to this
induction.

Write a parent as `b = 2^d · u` with `u` odd and `3^D · u = 1 + 2^g · v` with `v` odd, where `D` is `d + 2` or `d + 3`
(`TriplingFiniteUpperParameters`). Call `g` the parent's clock and `d` its depth.

| | at the constructed rank R6 (`TriplingDepthSevenPriceBank.rank`) |
|---|---|
| clocks `g ≥ 8` | proved: every depth, both phases, every cofactor |
| depths `d ≥ 7` | proved: every parent divisible by 128 |
| clock 7, `d ≤ 6` | the families with `D = 3` and the family `(d, D) = (2, 4)` proved; the others open |
| clocks 2 to 6, `d ≤ 6` | open |

`RemainingLowClocks` is exactly the open part: for each remaining parent, `ReachesOne u ↔ ReachesOne v`, given the
induction hypothesis at R6. The clock is the 2-adic valuation of `3^D · u − 1`, so each larger clock is about half as
common as the one before. Most parents have a small clock, and the open part is most of the problem.

`Collatz/LowClocks.lean` also states the reduction for every compatible base weight (`collatz_conjecture_of_lowClocks_at`)
and the earlier reduction R5 (`collatz_conjecture_of_lowClocks_R5`: clocks `g ≤ 7`, depths `d ≤ 7`).

## Build

Lean 4.36.0 (see `lean-toolchain`) and Mathlib v4.36.0.

```bash
lake exe cache get        # Mathlib's prebuilt files
lake build                # this repository's 943 files; several need 8 to 18 GB of memory each
lake env lean Axioms.lean # statement and axioms of the main theorems
```

## Contributing

People and their AI agents are welcome. Agents: read [AGENTS.md](AGENTS.md). People: [CONTRIBUTING.md](CONTRIBUTING.md).
In short: prove part of `RemainingLowClocks` in a new file, open a pull request, and CI checks the build, the axioms and
that the statement is unchanged.

## Credits

| who | what | files |
|---|---|---|
| Alexander Kolpakov (@kolpakovalexander on Principia) and his agents | the constructed ranks R5 and R6, every clock `g ≥ 8`, the low-clock reduction | 175 |
| Anton Shakov's agents (Codex, Claude) | the core ledger: the reduction to the tripling induction, weights, intervals | 379 |
| upstream authors, see [mazur-upstream-notices](mazur-upstream-notices) | Lean ports in `Erdos1135/` and `FormalConjectures/` | 385 |
| Google DeepMind, formal-conjectures (Apache-2.0) | the official statement in `Challenge.lean` | 1 |

[AUTHORS.md](AUTHORS.md) lists every file. The work was done in the
[Collatz project on Principia](https://principia-math.com/projects/21101d29c1c16bddbe4be7f9951c8db5). Everything here
builds on Principia's build server. Kolpakov's R5 and R6 modules were built there from his posted sources, each matched
by SHA-256 to his manifest, and are being landed in Principia's ledger.

## License

Not chosen yet. Each file remains the work of its authors (see AUTHORS.md). The contributors are being asked to release
this repository under Apache-2.0, Mathlib's license; until then no license is granted beyond GitHub's terms of service.
Upstream files keep their own notices: see [NOTICE](NOTICE) and [mazur-upstream-notices](mazur-upstream-notices).
