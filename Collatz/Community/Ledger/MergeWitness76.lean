import Collatz.Community.Ledger.MergeExtension

/-!
# Merging witness for `τ = 76` (length 592)

Witness from n-73e70cb62f (replayed from `a` locally before formalization:
both endpoint trajectories, parity words `b`, `b'`, odd counts and prefix
heights all match the goal; constants agree with the prior proved dry-run
source preserved in n-19e9674790), checked by `decide +kernel`, fed into
`MergeExtension.J_ge_W`:

* `J76_ge`: `W_{H-592} ≤ J_H(76)` for `H ≥ 592` (`o = o' = 374`).

The prefix heights `3^(o_j) > 2^j` are the `SurvivorModFour.A 592` membership
statements. The word-constant identity `c_b - c_b' = 76 * 3^374` is not stated
separately (no `c_b` definition in this framework); it is equivalent to the
merge with equal odd counts through the affine identity, as in
`MergeWitness48` / `MergeWitness5256`. The maxdiff lower bound (`≤ 505`)
is not formalized here.
-/

namespace CollatzConjecture.MergeWitness76

open ShadowClockFArithmetic (odd)
open SurvivorModFour (A W J)
open MergeExtension (J_ge_W mem_A_of_check)

/-- Seed of the `τ = 76` merging pair. -/
def a76 : ℕ :=
  11158775245818328197398702783584773086229805032855229819283340517647412155735120594727321266705183932045830488308800321708404433447291430767935999998983485692534060285089902432027

/-- Common value `T^592(a76) = T^592(a76 + 76)`. -/
def X76 : ℕ :=
  19107697728927513014399722963241171861559356104858316015326226982410553992442364599087372961498189722632516186925233577716161388332108106678886840215044582516516119651412998361109

theorem merge76 :
    shortcutStep^[592] a76 = X76 ∧ shortcutStep^[592] (a76 + 76) = X76 ∧
      odd 592 a76 = 374 ∧ odd 592 (a76 + 76) = 374 := by
  decide +kernel

theorem a76_mem : a76 ∈ A 592 :=
  mem_A_of_check (by decide +kernel) (by decide +kernel)

theorem a76_add_mem : a76 + 76 ∈ A 592 :=
  mem_A_of_check (by decide +kernel) (by decide +kernel)

theorem J76_ge {H : ℕ} (hH : 592 ≤ H) : W (H - 592) ≤ J H 76 := by
  obtain ⟨m1, m2, o1, o2⟩ := merge76
  exact J_ge_W hH a76_mem a76_add_mem (m1.trans m2.symm) (o1.trans o2.symm)
    (by rw [o1]; decide +kernel)

end CollatzConjecture.MergeWitness76
