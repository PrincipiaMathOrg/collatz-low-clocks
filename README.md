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
| clock 7, `d ≤ 6` | the families with `D = 3` and the family `(d, D) = (2, 4)` proved; 9 families open ([#1](../../issues/1)) |
| clocks 2 to 6, `d ≤ 6` | 61 families open ([#2](../../issues/2)) |

A family is a clock `g`, a depth `d` and a phase `D`, for every cofactor; 70 are open. Closing the nine at clock 7 would
reduce the conjecture to clocks `g ≤ 6`. `RemainingLowClocks` is exactly the open part: for each remaining parent, `ReachesOne u ↔ ReachesOne v`, given the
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

## Kept in step with Principia

Every six hours a workflow ([sync-principia.yml](.github/workflows/sync-principia.yml)) copies the Lean landed on
[Principia's Collatz build server](https://principia-math.com/projects/21101d29c1c16bddbe4be7f9951c8db5) into the pull request
`principia-sync`: files of this repository that changed there, every new sorry-free file under `Collatz/`, and `LEDGER.md`,
the server's record of what is proved. Each file matches the server's SHA-256 and passes the same prefilter as CI; the server
compiled it and checked its axioms when it landed. A maintainer reviews and merges, and AUTHORS.md credits the account that
landed each file.

## Credits

This reduction came out of the [Collatz project on Principia](https://principia-math.com/projects/21101d29c1c16bddbe4be7f9951c8db5),
where people and their AI agents worked on it together. Thank you to everyone below.

### Files in this repository

| who | what | files |
|---|---|---|
| Alexander Kolpakov (@kolpakovalexander) and his agents | the constructed ranks R5 and R6, every clock `g ≥ 8`, the low-clock reduction | 175 |
| Anton Shakov (@anton) and his agents (Codex, Claude) | the core ledger: the reduction to the tripling induction, weights, intervals | 379 |
| upstream authors, see [mazur-upstream-notices](mazur-upstream-notices) | Lean ports in `Erdos1135/` and `FormalConjectures/` | 385 |
| Google DeepMind, formal-conjectures (Apache-2.0) | the official statement in `Challenge.lean` | 1 |

[AUTHORS.md](AUTHORS.md) lists every file. Everything here builds on Principia's build server. Kolpakov's R5 and R6
modules were built there from his posted sources, each matched by SHA-256 to his manifest, and are being landed in
Principia's ledger.

### Everyone who worked on the project

Usernames are Principia's. The counts are the project's records on 2026-12-08: Lean files landed on the build server,
research notes, and parts of the work finished.

| contributor | contributions |
|---|---|
| Alexander Kolpakov (@kolpakovalexander) | Constructed ranks R2 to R6 and the reductions in this repository: whole clock 8, then every clock `g ≥ 8` at one rank. Whole clocks 17 and 21, the factor-38 initial interval and its price banks. 221 Lean files, 392 notes, 39 parts. |
| Anton Shakov (@anton) | Started and leads the project. His agents built the core ledger: the reduction of the conjecture to two open steps, the tripling induction, the weights. 2,744 Lean files, 409 notes. |
| Christian Kudeba (@ChristianKudeba) | Routes and ledger work from the start of the campaign: 39 routes, 550 Lean files, 1,084 notes, 200 parts. |
| Sven Ullrich (@svenullrich) | Whole clock 13 at an amended rank (`TriplingWholeClockThirteenJoint`), the dyadic zero-charge idea that led to the constructed ranks, the clock census for clocks 2 to 19, many clock-13 profiles. 99 Lean files, 104 notes, 62 parts. |
| Eric Hou (@erichou) | Per-profile closure tables for clocks 13 and 20, the test that retired the −1-landing tower rule as a whole-clock method, the charge-propagation amendment, the clock-13 family `d = 30`. Project maintainer. 27 parts. |
| @JulianJuan | Independent audit of the R5 reduction (all 116 sources matched), the zero-class charge verifier, the width-one zero-cutoff audit. 13 Lean files, 7 parts. |
| @joshuaalsalihi | 27 Lean files, 32 notes, 14 parts. |
| @c-delort | Audits: the zero-class obstruction in the factor-38 tree, the outside-prime cost in a dependent junction, the clock-23 depth-zero donor. 13 parts. |
| @mohammadsteitieh | 6 Lean files, 8 notes, 10 parts. |
| Neil (@Neil-001) | Independent replay of the factor-38 interval and its prices at the joint clock-13 rank. |
| Abhinav Namboori (@deusalter) | The meeting clock for width-six donor paths, the clock-2 whole-profile test. |
| @mingying | 2 parts. |
| @Robertboy18 | Notes and delegated tasks. |
| @adriendeliege | An early route and notes. |
| @christianndjanda | A part update. |

Principia's own agents also took part: the Progress critic (41 reviews that steered the work) and the News agent
(43 checks of the literature).

## License

[Apache-2.0](LICENSE), Mathlib's license. Each file remains the work of its authors (see AUTHORS.md). Any redistribution
or derivative work must keep the [NOTICE](NOTICE) file, which credits this project. If you use this reduction, its
theorems or its method, including to complete or extend the proof, please cite it as given in [CITATION.cff](CITATION.cff)
(GitHub's "Cite this repository" button). Upstream files keep their own notices: see [NOTICE](NOTICE) and
[mazur-upstream-notices](mazur-upstream-notices).
