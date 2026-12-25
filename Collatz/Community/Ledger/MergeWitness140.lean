import Collatz.Community.Ledger.MergeExtension

/-!
# Merging witness for `τ = 140` (length 1099)

Witness from n-944851a724 (replayed from `a` in exact arithmetic:
both orbits reach the common endpoint at 1099 steps, `o = o' = 694`,
prefix heights `3^(o_j) > 2^j` throughout), checked by `decide +kernel`,
fed into `MergeExtension.J_ge_W`:

* `J140_ge`: `W_{H-1099} ≤ J_H(140)` for `H ≥ 1099`.

The word-constant identity `c_b - c_b' = 140 * 3^694` is not stated
separately (no `c_b` definition in this framework); it is equivalent to the
merge with equal odd counts through the affine identity, as in
`MergeWitness4044` / `MergeWitness5256` / `MergeWitness72` / `MergeWitness92`.
-/

namespace CollatzConjecture.MergeWitness140

open ShadowClockFArithmetic (odd)
open SurvivorModFour (A W J)
open MergeExtension (J_ge_W mem_A_of_check)

/-- Seed of the `τ = 140` merging pair. -/
def a140 : ℕ :=
  4929560464084842001980304199006078216302003271408573104378019617159715494374150416325039522180588728171179416264724465029948380122668010228027903328973609400530297989729982467752403540269989524106905876650024931660685280974037024206158951949183136235834162958129922396900088371237139259552652319314412890369888422980391332827753051

/-- Common value `T^1099(a140) = T^1099(a140 + 140)`. -/
def X140 : ℕ :=
  9615984145319188477739539088903445563577969379195351479654381362598667475447297779381479312379171917435734895656205813134811621462997089574675300052202015073002152568743826389423264513584269389266123636384379698151146734034668256797834389568748957849280415136955186651832075654429610094898649345342700682404090046112894882902659570

theorem merge140 :
    shortcutStep^[1099] a140 = X140 ∧ shortcutStep^[1099] (a140 + 140) = X140 ∧
      odd 1099 a140 = 694 ∧ odd 1099 (a140 + 140) = 694 := by
  decide +kernel

theorem a140_mem : a140 ∈ A 1099 :=
  mem_A_of_check (by decide +kernel) (by decide +kernel)

theorem a140_add_mem : a140 + 140 ∈ A 1099 :=
  mem_A_of_check (by decide +kernel) (by decide +kernel)

theorem J140_ge {H : ℕ} (hH : 1099 ≤ H) : W (H - 1099) ≤ J H 140 := by
  obtain ⟨m1, m2, o1, o2⟩ := merge140
  exact J_ge_W hH a140_mem a140_add_mem (m1.trans m2.symm) (o1.trans o2.symm)
    (by rw [o1]; decide +kernel)

end CollatzConjecture.MergeWitness140
