import Collatz.Community.Ledger.MergeExtension

/-!
# Merging witness for `τ = 104` (length 817)

Witness from n-97ecd802bc (replayed from `a` in exact arithmetic:
both orbits reach the common endpoint at 817 steps, `o = o' = 516`,
prefix heights `3^(o_j) > 2^j` throughout), checked by `decide +kernel`,
fed into `MergeExtension.J_ge_W`:

* `J104_ge`: `W_{H-817} ≤ J_H(104)` for `H ≥ 817`.

The word-constant identity `c_b - c_b' = 104 * 3^516` is not stated
separately (no `c_b` definition in this framework); it is equivalent to the
merge with equal odd counts through the affine identity, as in
`MergeWitness4044` / `MergeWitness5256` / `MergeWitness72` / `MergeWitness92`.
-/

namespace CollatzConjecture.MergeWitness104

open ShadowClockFArithmetic (odd)
open SurvivorModFour (A W J)
open MergeExtension (J_ge_W mem_A_of_check)

/-- Seed of the `τ = 104` merging pair. -/
def a104 : ℕ :=
  60232838542139148766372986489941733382353424809872915871441680864349928637736385867723084920284069885305680501058715822830192357812207187789879050800929967690274169132384257418300446880090452817174458375650915540717908395322961337471635729178215

/-- Common value `T^817(a104) = T^817(a104 + 104)`. -/
def X104 : ℕ :=
  107868417688574594999411069219063344147800645476008698345514636150973187307094807803531999211066944756047621201947338876179167182710747641608275309806810922424513346755768619158391736140296261604991370664642612298544663238385777389819861878976267

theorem merge104 :
    shortcutStep^[817] a104 = X104 ∧ shortcutStep^[817] (a104 + 104) = X104 ∧
      odd 817 a104 = 516 ∧ odd 817 (a104 + 104) = 516 := by
  decide +kernel

theorem a104_mem : a104 ∈ A 817 :=
  mem_A_of_check (by decide +kernel) (by decide +kernel)

theorem a104_add_mem : a104 + 104 ∈ A 817 :=
  mem_A_of_check (by decide +kernel) (by decide +kernel)

theorem J104_ge {H : ℕ} (hH : 817 ≤ H) : W (H - 817) ≤ J H 104 := by
  obtain ⟨m1, m2, o1, o2⟩ := merge104
  exact J_ge_W hH a104_mem a104_add_mem (m1.trans m2.symm) (o1.trans o2.symm)
    (by rw [o1]; decide +kernel)

end CollatzConjecture.MergeWitness104
