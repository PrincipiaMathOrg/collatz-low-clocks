import Collatz.Community.Ledger.MergeExtension

/-!
# Merging witness for `τ = 32` (length 256)

Witness from n-6a4367d18b (replayed from `a` locally before formalization:
both endpoint trajectories, parity words `b`, `b'`, odd counts and prefix
heights all match the note), checked by `decide +kernel`, fed into
`MergeExtension.J_ge_W`:

* `J32_ge`: `W_{H-256} ≤ J_H(32)` for `H ≥ 256` (`o = o' = 162`).

The prefix heights `3^(o_j) > 2^j` are the `SurvivorModFour.A 256` membership
statements. The word-constant identity `c_b - c_b' = 32 * 3^162` is not stated
separately (no `c_b` definition in this framework); it is equivalent to the
merge with equal odd counts through the affine identity, as in
`MergeWitness16` / `MergeWitness156`. The alpha lower bound `256 ≥ 207`
is not formalized here.
-/

namespace CollatzConjecture.MergeWitness32

open ShadowClockFArithmetic (odd)
open SurvivorModFour (A W J)
open MergeExtension (J_ge_W mem_A_of_check)

/-- Seed of the `τ = 32` merging pair. -/
def a32 : ℕ :=
  8526599124855893136343221331478579618124660453601472800454054144859882986463

/-- Common value `T^256(a32) = T^256(a32 + 32)`. -/
def X32 : ℕ :=
  14479055068017045080884520823840686000724838447488681958723147482662322041471

theorem merge32 :
    shortcutStep^[256] a32 = X32 ∧ shortcutStep^[256] (a32 + 32) = X32 ∧
      odd 256 a32 = 162 ∧ odd 256 (a32 + 32) = 162 := by
  decide +kernel

theorem a32_mem : a32 ∈ A 256 :=
  mem_A_of_check (by decide +kernel) (by decide +kernel)

theorem a32_add_mem : a32 + 32 ∈ A 256 :=
  mem_A_of_check (by decide +kernel) (by decide +kernel)

theorem J32_ge {H : ℕ} (hH : 256 ≤ H) : W (H - 256) ≤ J H 32 := by
  obtain ⟨m1, m2, o1, o2⟩ := merge32
  exact J_ge_W hH a32_mem a32_add_mem (m1.trans m2.symm) (o1.trans o2.symm)
    (by rw [o1]; decide +kernel)

end CollatzConjecture.MergeWitness32
