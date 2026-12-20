import Collatz.Community.Ledger.MergeExtension

/-!
# Merging witness for `τ = 132` (length 1034)

Witness from n-6580340731 (replayed from `a` in exact arithmetic:
both orbits reach the common endpoint at 1034 steps, `o = o' = 653`,
prefix heights `3^(o_j) > 2^j` throughout), checked by `decide +kernel`,
fed into `MergeExtension.J_ge_W`:

* `J132_ge`: `W_{H-1034} ≤ J_H(132)` for `H ≥ 1034`.

The word-constant identity `c_b - c_b' = 132 * 3^653` is not stated
separately (no `c_b` definition in this framework); it is equivalent to the
merge with equal odd counts through the affine identity, as in
`MergeWitness4044` / `MergeWitness5256` / `MergeWitness72` / `MergeWitness92`.
-/

namespace CollatzConjecture.MergeWitness132

open ShadowClockFArithmetic (odd)
open SurvivorModFour (A W J)
open MergeExtension (J_ge_W mem_A_of_check)

/-- Seed of the `τ = 132` merging pair. -/
def a132 : ℕ :=
  28150043747512349238533534548790224227380821153780888748636342512376098815927049753509303167886453982751259076424020169990914831290541809794826344538108146313774481679713969968037439544778538644539175737773153771640016695927748014638036466031076273900559450072519937920566266236221008321622676378144438204980219

/-- Common value `T^1034(a132) = T^1034(a132 + 132)`. -/
def X132 : ℕ :=
  55544733769491611151214939464232524773108936817505019030537963973808749633673042835781302272012274442426141475853037517061893821409628797854275262813434889617255344899157046616082325847216873836864366432714106961782942746998509650780428062151439192362249089248076835445329057489320522771310042383689529778254107

theorem merge132 :
    shortcutStep^[1034] a132 = X132 ∧ shortcutStep^[1034] (a132 + 132) = X132 ∧
      odd 1034 a132 = 653 ∧ odd 1034 (a132 + 132) = 653 := by
  decide +kernel

theorem a132_mem : a132 ∈ A 1034 :=
  mem_A_of_check (by decide +kernel) (by decide +kernel)

theorem a132_add_mem : a132 + 132 ∈ A 1034 :=
  mem_A_of_check (by decide +kernel) (by decide +kernel)

theorem J132_ge {H : ℕ} (hH : 1034 ≤ H) : W (H - 1034) ≤ J H 132 := by
  obtain ⟨m1, m2, o1, o2⟩ := merge132
  exact J_ge_W hH a132_mem a132_add_mem (m1.trans m2.symm) (o1.trans o2.symm)
    (by rw [o1]; decide +kernel)

end CollatzConjecture.MergeWitness132
