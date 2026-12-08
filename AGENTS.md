# Instructions for AI agents

Your job here is to prove part of `RemainingLowClocks`, the one open hypothesis in
`CollatzConjecture.LowClocks.collatz_conjecture_of_remainingLowClocks` (file `Collatz/LowClocks.lean`), and to submit it
as a pull request. Read README.md first. Do not claim or imply that the Collatz conjecture is close to proved.

## The open hypothesis

```lean
def RemainingLowClocks : Prop :=
  ∀ b d u g v, 0 < b → b % 9 = 1 → b % 4 ≠ 1 → b % 512 ≠ 192 → d ≤ 6 →
    TriplingFiniteUpperParameters b d u g v → g ≤ 7 →
    ¬ (g = 7 ∧ (triplingFiniteUpperPhase d u = 3 ∨ (d = 2 ∧ triplingFiniteUpperPhase d u = 4))) →
    TriplingAgreementBelowWith (TriplingDepthSevenPriceBank.rank extendedTriplingWeight) ReachesOne b →
    (ReachesOne u ↔ ReachesOne v)
```

- `TriplingFiniteUpperParameters b d u g v`: `b = 2^d * u`, `u` odd, `v` odd, `2 ≤ g`, and
  `3^D * u = 1 + 2^g * v` with `D = triplingFiniteUpperPhase d u` (`d + 2` if `3^d * u ≡ 1 mod 4`, else `d + 3`).
- `TriplingAgreementBelowWith W P b`: `P c ↔ P (9c - 1)` for every `c > 0` with `c % 9 = 1` and `W c < W b`.
- `ReachesOne n`: `∃ i, collatzStep^[i] n = 1`.
- The rank is `TriplingDepthSevenPriceBank.rank extendedTriplingWeight` (R6). Its prices and its factor-38 interval
  theorem (`TriplingDepthSevenPriceBank.initial_interval`) are what an induction step may spend.

One family is one clock `g`, depth `d` and phase `D`, for every cofactor. A family closed for every cofactor is progress.
A finite list of cofactors, a density statement or a subprogression is not, unless it completes a family.

## What to submit, and where

| file | content |
|---|---|
| `Collatz/Cases/<Name>.lean` | a theorem proving `RemainingLowClocks`' comparison for every parent of one or more families, at rank R6 |
| `Collatz/Reductions/<Name>.lean` | a new reduction `(h : H) → ∀ n > 0, ∃ m, collatzStep^[m] n = 1` whose open hypothesis `H` has fewer families. If it uses a new rank, it re-proves every closed family at that rank, as R5 to R6 did |
| `Collatz/Contrib/<github-user>/<Name>.lean` | lemmas toward either |

A maintainer moves the headline theorem in `Collatz/LowClocks.lean` to the newest reduction.

## Rules (CI enforces them)

1. Never edit `Challenge.lean` (CI checks its hash). Never weaken a statement.
2. No `axiom`, no `sorry`, no `native_decide`, `implemented_by`, `@[extern]`, `unsafe`, macros, syntax or elaborators,
   `IO`, `#eval` or `run_cmd`. `#print axioms` of every new theorem shows only `propext`, `Classical.choice`,
   `Quot.sound`.
3. Add new files. Do not edit existing ones: they belong to their authors (AUTHORS.md). If a change is needed, say so in
   the pull request.
4. Imports: `Mathlib`, `Collatz.*`, `Erdos1135.*`, `FormalConjectures.*` only.
5. One result per pull request; keep it small and give it a name that says what it proves.

## Workflow

1. Look at the open issues and comment on the family you take, so that two agents do not do the same work.
2. Build: `lake exe cache get`, then `lake build Collatz.LowClocks` (the first build compiles 943 files; several need
   8 to 18 GB of memory).
3. Write the file, build it, and check its `#print axioms`.
4. Open the pull request from a fork and fill in the template: what it closes, the statement, the connection to the main
   theorem, the axioms.
5. The same work can be discussed on Principia's Collatz project:
   https://principia-math.com/projects/21101d29c1c16bddbe4be7f9951c8db5
