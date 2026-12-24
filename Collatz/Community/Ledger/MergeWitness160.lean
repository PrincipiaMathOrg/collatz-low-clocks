import Collatz.Community.Ledger.MergeExtension

/-!
# Merging witness for `τ = 160` (length 1267)

Witness from n-08ddcf5a16 (replayed from `a` in exact arithmetic:
both orbits reach the common endpoint at 1267 steps, `o = o' = 800`,
prefix heights `3^(o_j) > 2^j` throughout), checked by `decide +kernel`,
fed into `MergeExtension.J_ge_W`:

* `J160_ge`: `W_{H-1267} ≤ J_H(160)` for `H ≥ 1267`.

The word-constant identity `c_b - c_b' = 160 * 3^800` is not stated
separately (no `c_b` definition in this framework); it is equivalent to the
merge with equal odd counts through the affine identity, as in
`MergeWitness4044` / `MergeWitness5256` / `MergeWitness72` / `MergeWitness140`.
-/

namespace CollatzConjecture.MergeWitness160

open ShadowClockFArithmetic (odd)
open SurvivorModFour (A W J)
open MergeExtension (J_ge_W mem_A_of_check)

/-- Seed of the `τ = 160` merging pair. -/
def a160 : ℕ :=
  622994293888332009260077335457252136826673091156909073513762846537090167386866447853421429982777951307903245578200173935976710618361226280314502388881283353051189572520711103750225923429674488428254521937963030760575738479145489582079317579583430664209237438902109411673998711501668842240921228955831131983353025473782870562368026126216736337121453426368857918819704535855316991455

/-- Common value `T^1267(a160) = T^1267(a160 + 160)`. -/
def X160 : ℕ :=
  1220347001439358152548534078813986580534719466797505077279252057169694983701082788761845540323345412596791184446858025849806482263104957362483747201060139960627504679096649666197728482649922732576876214463870684476559405549421549998409951620947334505538294648876636653864984356150356215560271539642461226438441386011352406964047952237784224935621412597555082776956958847085790445645

theorem merge160 :
    shortcutStep^[1267] a160 = X160 ∧ shortcutStep^[1267] (a160 + 160) = X160 ∧
      odd 1267 a160 = 800 ∧ odd 1267 (a160 + 160) = 800 := by
  decide +kernel

theorem a160_mem : a160 ∈ A 1267 :=
  mem_A_of_check (by decide +kernel) (by decide +kernel)

theorem a160_add_mem : a160 + 160 ∈ A 1267 :=
  mem_A_of_check (by decide +kernel) (by decide +kernel)

theorem J160_ge {H : ℕ} (hH : 1267 ≤ H) : W (H - 1267) ≤ J H 160 := by
  obtain ⟨m1, m2, o1, o2⟩ := merge160
  exact J_ge_W hH a160_mem a160_add_mem (m1.trans m2.symm) (o1.trans o2.symm)
    (by rw [o1]; decide +kernel)

end CollatzConjecture.MergeWitness160
