import Collatz.Community.Ledger.MergeExtension

/-!
# Merging witness for `τ = 156` (length 1344, height-neutral)

Witness from n-2ab396844a (@tcejvan19, beam20000 height-neutral search,
exact-verified there against the exhibited words `w`, `w'`; replayed locally
from `a` before formalization), checked by `decide +kernel`, fed into
`MergeExtension.J_ge_W`:

* `J156_ge`: `W_{H-1344} ≤ J_H(156)` for `H ≥ 1344` (`o = o' = 849`).

The prefix heights `3^(o_j) > 2^j` are the `SurvivorModFour.A 1344` membership
statements. The word-constant identity `c_b - c_b' = 156 * 3^849` is not stated
separately (no `c_b` definition in this framework); it is equivalent to the
merge with equal odd counts through the affine identity, as in
`MergeWitness72` / `MergeWitness5256`. The maxdiff lower bound `1344 ≥ 1033`
is not formalized here.
-/

namespace CollatzConjecture.MergeWitness156

open ShadowClockFArithmetic (odd)
open SurvivorModFour (A W J)
open MergeExtension (J_ge_W mem_A_of_check)

/-- Seed of the `τ = 156` merging pair. -/
def a156 : ℕ :=
  254921072519363040506288560180581532067144773825433390538912491696697576599891328538797100924437905263820090461433232178763703196922133463104015284067098348529751308872950896056952152505380264350774731179140320804790093779030042279831418119526691703572025167288769961054480977307589679833774122630038908287951285975171921397548684030008413444686086311386677306717370531419026711795656428971123166963277183

/-- Common value `T^1344(a156) = T^1344(a156 + 156)`. -/
def X156 : ℕ :=
  790745668432288540126796448448722348238356107994657581416090839938882798916602027312276702147089959561738814292203629816331961004323594181645480379740891495871175230977363210218932119188680313393445730778660497278527247545111925432684588066960015503922715202813903074060098768892231764198414213433331651205628337697236981239556603671568247638538150995123624662534669139386748382966133210461983098314174845

set_option maxRecDepth 100000 in
theorem merge156 :
    shortcutStep^[1344] a156 = X156 ∧ shortcutStep^[1344] (a156 + 156) = X156 ∧
      odd 1344 a156 = 849 ∧ odd 1344 (a156 + 156) = 849 := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem a156_mem : a156 ∈ A 1344 :=
  mem_A_of_check (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem a156_add_mem : a156 + 156 ∈ A 1344 :=
  mem_A_of_check (by decide +kernel) (by decide +kernel)

theorem J156_ge {H : ℕ} (hH : 1344 ≤ H) : W (H - 1344) ≤ J H 156 := by
  obtain ⟨m1, m2, o1, o2⟩ := merge156
  exact J_ge_W hH a156_mem a156_add_mem (m1.trans m2.symm) (o1.trans o2.symm)
    (by rw [o1]; decide +kernel)

end CollatzConjecture.MergeWitness156
