import Collatz.Community.Ledger.MergeExtension

/-!
# Merging witness for `τ = 16` (length 126)

Witness from n-e42eee293d (replayed from `a` locally before formalization:
both endpoint trajectories, parity words `b`, `b'`, odd counts and prefix
heights all match the note), checked by `decide +kernel`, fed into
`MergeExtension.J_ge_W`:

* `J16_ge`: `W_{H-126} ≤ J_H(16)` for `H ≥ 126` (`o = o' = 80`).

The prefix heights `3^(o_j) > 2^j` are the `SurvivorModFour.A 126` membership
statements. The word-constant identity `c_b - c_b' = 16 * 3^80` is not stated
separately (no `c_b` definition in this framework); it is equivalent to the
merge with equal odd counts through the affine identity, as in
`MergeWitness156` / `MergeWitness72`. The maxdiff lower bound `126 ≥ 110`
is not formalized here.
-/

namespace CollatzConjecture.MergeWitness16

open ShadowClockFArithmetic (odd)
open SurvivorModFour (A W J)
open MergeExtension (J_ge_W mem_A_of_check)

/-- Seed of the `τ = 16` merging pair. -/
def a16 : ℕ :=
  64384810913693568369525851060827369071

/-- Common value `T^126(a16) = T^126(a16 + 16)`. -/
def X16 : ℕ :=
  111867607120860970830258144098232122417

theorem merge16 :
    shortcutStep^[126] a16 = X16 ∧ shortcutStep^[126] (a16 + 16) = X16 ∧
      odd 126 a16 = 80 ∧ odd 126 (a16 + 16) = 80 := by
  decide +kernel

theorem a16_mem : a16 ∈ A 126 :=
  mem_A_of_check (by decide +kernel) (by decide +kernel)

theorem a16_add_mem : a16 + 16 ∈ A 126 :=
  mem_A_of_check (by decide +kernel) (by decide +kernel)

theorem J16_ge {H : ℕ} (hH : 126 ≤ H) : W (H - 126) ≤ J H 16 := by
  obtain ⟨m1, m2, o1, o2⟩ := merge16
  exact J_ge_W hH a16_mem a16_add_mem (m1.trans m2.symm) (o1.trans o2.symm)
    (by rw [o1]; decide +kernel)

end CollatzConjecture.MergeWitness16
