import Collatz.Community.Ledger.MergeExtension

/-!
# Merging witness for `τ = 64` (length 527)

Witness at length 527 with `o = o' = 333`: the lift by `2^519` (`s = 1`) of
the length-519 witness of n-e565d0e293 (landed at length 519 in
`MergeWitness6064`). The lifted pair merges at step 519 and then follows the
common orbit to step 527; replayed in exact arithmetic (common endpoint at
527 steps, equal odd counts 333, prefix heights `3^(o_j) > 2^j` throughout),
checked by `decide +kernel`, fed into `MergeExtension.J_ge_W`:

* `J64_ge`: `W_{H-527} ≤ J_H(64)` for `H ≥ 527`.

The word-constant identity at length 527 is not stated separately (no
`c_b` definition in this framework); it is equivalent to the merge with
equal odd counts through the affine identity, as in
`MergeWitness6064` / `MergeWitness140`.
-/

namespace CollatzConjecture.MergeWitness64

open ShadowClockFArithmetic (odd)
open SurvivorModFour (A W J)
open MergeExtension (J_ge_W mem_A_of_check)

/-- Seed of the `τ = 64` merging pair at length 527. -/
def a64 : ℕ :=
  1992018012254080085231801524464023979212125438063376976520990756807792764773430764155339397150076529480782705100850009606719586645838656251006890527608668095

/-- Common value `T^527(a64) = T^527(a64 + 64)`. -/
def X64 : ℕ :=
  3450351717012238321029026529385973505807492160859765690637354737592291694570520568165675457659962422065577751919786847156772708621874956018020715883546814889

theorem merge64 :
    shortcutStep^[527] a64 = X64 ∧ shortcutStep^[527] (a64 + 64) = X64 ∧
      odd 527 a64 = 333 ∧ odd 527 (a64 + 64) = 333 := by
  decide +kernel

theorem a64_mem : a64 ∈ A 527 :=
  mem_A_of_check (by decide +kernel) (by decide +kernel)

theorem a64_add_mem : a64 + 64 ∈ A 527 :=
  mem_A_of_check (by decide +kernel) (by decide +kernel)

theorem J64_ge {H : ℕ} (hH : 527 ≤ H) : W (H - 527) ≤ J H 64 := by
  obtain ⟨m1, m2, o1, o2⟩ := merge64
  exact J_ge_W hH a64_mem a64_add_mem (m1.trans m2.symm) (o1.trans o2.symm)
    (by rw [o1]; decide +kernel)

end CollatzConjecture.MergeWitness64
