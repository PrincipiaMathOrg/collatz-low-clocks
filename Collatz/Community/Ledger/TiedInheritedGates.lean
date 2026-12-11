import Collatz.Community.Ledger.TiedInheritedLiveness

/-! # Two ternary classes on which an upper-endpoint gate inherits liveness from the parent

For `B = 10 + 144 k` in the class `k = 881 (mod 3^7)` the parent `c = 10 + 144 (825 + 2048 t)` has
`shortcutStep^[11] (9 c - 1) = 9 B - 1`, and for `k = 5813 (mod 3^8)` the parent
`c = 10 + 144 (3629 + 4096 t)` has `shortcutStep^[12] (9 c - 1) = 9 B - 1`. In both cases the first
iterates of `4 c - 1` stay at or above it, so `TiedInheritedLiveness.gate_of_merge` applies: request 0
live at `B` puts `c` in `S`, and the sparse Below at `B` pays `P (9 B - 1) ↔ P c` with no hypothesis on
the gate. The second class contains the height-11 class of `OneFamilyTernaryGateReturn.cert11`
(`k = 12374 (mod 3^9)`, `TiedInheritedLiveness.up11_transfer`). The gate ratio `2^11 / 3^7` of the first
class is the one of `SRayOneGateRank.one_gate_below`.

These are the two largest of 3,632 such ternary classes with gate depth at most 24 (computed, total
density 1.65e-3 of the parents; findings n-876034d40f and its addendum). Nothing is proved here about
the lower arms or about shares of `S`. -/

namespace CollatzConjecture.TiedInheritedGates
open TriplingOneFamilySparseRequests OneFamilyTernaryGateReturn

/-! ## Class `k = 881 (mod 3^7)`: gate at `2^11 / 3^7` of the parent, eleven steps below `9 B - 1` -/

/-- The parent, `k = 881 + 2187 t`. -/
def B2187 (t : ℕ) : ℕ := 10 + 144 * (881 + 2187 * t)

/-- The gate, `c = 10 + 144 (825 + 2048 t)`, with `c / B → 2048 / 2187`. -/
def gate2187 (t : ℕ) : ℕ := 10 + 144 * (825 + 2048 * t)

theorem merge2187 (t : ℕ) :
    shortcutStep^[11] (9 * gate2187 t - 1) = shortcutStep^[0] (9 * B2187 t - 1) := by
  have h := walk_sound 11 (x := gateHi (825, 2048)) (y := gateHi (881, 2187))
    (by decide +kernel) t
  have v1 : val (gateHi (825, 2048)) t = 89 + 1296 * 825 + 1296 * 2048 * t := rfl
  have v2 : val (gateHi (881, 2187)) t = 89 + 1296 * 881 + 1296 * 2187 * t := rfl
  have e1 : 9 * gate2187 t - 1 = val (gateHi (825, 2048)) t := by
    rw [v1]
    simp only [gate2187]
    omega
  have e2 : 9 * B2187 t - 1 = val (gateHi (881, 2187)) t := by
    rw [v2]
    simp only [B2187]
    omega
  rw [e1, h, e2]
  rfl

theorem prefix2187 (t : ℕ) :
    ∀ m, m < 11 + 2 → 4 * gate2187 t - 1 ≤ shortcutStep^[m] (4 * gate2187 t - 1) := by
  intro m hm
  have hv : val (475239, 1179648) t = 475239 + 1179648 * t := rfl
  have hs : 4 * gate2187 t - 1 = val (475239, 1179648) t := by
    rw [hv]
    simp only [gate2187]
    omega
  rw [hs]
  rcases (by omega : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 ∨ m = 7 ∨ m = 8 ∨ m = 9 ∨ m = 10 ∨ m = 11 ∨ m = 12) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact le_rfl
  · rw [walk_sound 1 (x := (475239, 1179648)) (y := (712859, 1769472)) (by decide +kernel) t]
    show 475239 + 1179648 * t ≤ 712859 + 1769472 * t
    omega
  · rw [walk_sound 2 (x := (475239, 1179648)) (y := (1069289, 2654208)) (by decide +kernel) t]
    show 475239 + 1179648 * t ≤ 1069289 + 2654208 * t
    omega
  · rw [walk_sound 3 (x := (475239, 1179648)) (y := (1603934, 3981312)) (by decide +kernel) t]
    show 475239 + 1179648 * t ≤ 1603934 + 3981312 * t
    omega
  · rw [walk_sound 4 (x := (475239, 1179648)) (y := (801967, 1990656)) (by decide +kernel) t]
    show 475239 + 1179648 * t ≤ 801967 + 1990656 * t
    omega
  · rw [walk_sound 5 (x := (475239, 1179648)) (y := (1202951, 2985984)) (by decide +kernel) t]
    show 475239 + 1179648 * t ≤ 1202951 + 2985984 * t
    omega
  · rw [walk_sound 6 (x := (475239, 1179648)) (y := (1804427, 4478976)) (by decide +kernel) t]
    show 475239 + 1179648 * t ≤ 1804427 + 4478976 * t
    omega
  · rw [walk_sound 7 (x := (475239, 1179648)) (y := (2706641, 6718464)) (by decide +kernel) t]
    show 475239 + 1179648 * t ≤ 2706641 + 6718464 * t
    omega
  · rw [walk_sound 8 (x := (475239, 1179648)) (y := (4059962, 10077696)) (by decide +kernel) t]
    show 475239 + 1179648 * t ≤ 4059962 + 10077696 * t
    omega
  · rw [walk_sound 9 (x := (475239, 1179648)) (y := (2029981, 5038848)) (by decide +kernel) t]
    show 475239 + 1179648 * t ≤ 2029981 + 5038848 * t
    omega
  · rw [walk_sound 10 (x := (475239, 1179648)) (y := (3044972, 7558272)) (by decide +kernel) t]
    show 475239 + 1179648 * t ≤ 3044972 + 7558272 * t
    omega
  · rw [walk_sound 11 (x := (475239, 1179648)) (y := (1522486, 3779136)) (by decide +kernel) t]
    show 475239 + 1179648 * t ≤ 1522486 + 3779136 * t
    omega
  · rw [walk_sound 12 (x := (475239, 1179648)) (y := (761243, 1889568)) (by decide +kernel) t]
    show 475239 + 1179648 * t ≤ 761243 + 1889568 * t
    omega

/-- Request 0 live at the parent puts the gate in `S`. -/
theorem gate2187_sparse (t : ℕ)
    (live : drops (4 * B2187 t - 1) (Nat.size (4 * B2187 t - 1)) (4 * B2187 t - 1) = false) :
    TriplingMersenneSupport.S (gate2187 t) :=
  TiedInheritedLiveness.gate_of_merge (B := B2187 t) (i := 11) (j := 0)
    (by simp only [gate2187]; omega) (by simp only [gate2187]; omega)
    (by simp only [gate2187, B2187]; omega) live (merge2187 t) (by omega) (prefix2187 t)

/-- At every request-0-live parent of the class the sparse Below pays `P (9 B - 1) ↔ P gate`. -/
theorem gate2187_transfer {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (t : ℕ)
    (hB : TriplingMersenneSupport.S (B2187 t))
    (live : drops (4 * B2187 t - 1) (Nat.size (4 * B2187 t - 1)) (4 * B2187 t - 1) = false)
    (below : TriplingAgreementBelowWith OneFamilyChainEndToEnd.V P (B2187 t)) :
    P (9 * B2187 t - 1) ↔ P (gate2187 t) :=
  TiedInheritedLiveness.transfer_of_merge hp (i := 11) (j := 0) hB
    (by simp only [gate2187]; omega) (by simp only [gate2187]; omega)
    (by simp only [gate2187, B2187]; omega) live (merge2187 t) (by omega) (prefix2187 t) below

/-! ## Class `k = 5813 (mod 3^8)`: gate at `2^12 / 3^8` of the parent, twelve steps below `9 B - 1` -/

/-- The parent, `k = 5813 + 6561 t`. -/
def B6561 (t : ℕ) : ℕ := 10 + 144 * (5813 + 6561 * t)

/-- The gate, `c = 10 + 144 (3629 + 4096 t)`, with `c / B → 4096 / 6561`. -/
def gate6561 (t : ℕ) : ℕ := 10 + 144 * (3629 + 4096 * t)

theorem merge6561 (t : ℕ) :
    shortcutStep^[12] (9 * gate6561 t - 1) = shortcutStep^[0] (9 * B6561 t - 1) := by
  have h := walk_sound 12 (x := gateHi (3629, 4096)) (y := gateHi (5813, 6561))
    (by decide +kernel) t
  have v1 : val (gateHi (3629, 4096)) t = 89 + 1296 * 3629 + 1296 * 4096 * t := rfl
  have v2 : val (gateHi (5813, 6561)) t = 89 + 1296 * 5813 + 1296 * 6561 * t := rfl
  have e1 : 9 * gate6561 t - 1 = val (gateHi (3629, 4096)) t := by
    rw [v1]
    simp only [gate6561]
    omega
  have e2 : 9 * B6561 t - 1 = val (gateHi (5813, 6561)) t := by
    rw [v2]
    simp only [B6561]
    omega
  rw [e1, h, e2]
  rfl

theorem prefix6561 (t : ℕ) :
    ∀ m, m < 12 + 2 → 4 * gate6561 t - 1 ≤ shortcutStep^[m] (4 * gate6561 t - 1) := by
  intro m hm
  have hv : val (2090343, 2359296) t = 2090343 + 2359296 * t := rfl
  have hs : 4 * gate6561 t - 1 = val (2090343, 2359296) t := by
    rw [hv]
    simp only [gate6561]
    omega
  rw [hs]
  rcases (by omega : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 ∨ m = 7 ∨ m = 8 ∨ m = 9 ∨ m = 10 ∨ m = 11 ∨ m = 12 ∨ m = 13) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact le_rfl
  · rw [walk_sound 1 (x := (2090343, 2359296)) (y := (3135515, 3538944)) (by decide +kernel) t]
    show 2090343 + 2359296 * t ≤ 3135515 + 3538944 * t
    omega
  · rw [walk_sound 2 (x := (2090343, 2359296)) (y := (4703273, 5308416)) (by decide +kernel) t]
    show 2090343 + 2359296 * t ≤ 4703273 + 5308416 * t
    omega
  · rw [walk_sound 3 (x := (2090343, 2359296)) (y := (7054910, 7962624)) (by decide +kernel) t]
    show 2090343 + 2359296 * t ≤ 7054910 + 7962624 * t
    omega
  · rw [walk_sound 4 (x := (2090343, 2359296)) (y := (3527455, 3981312)) (by decide +kernel) t]
    show 2090343 + 2359296 * t ≤ 3527455 + 3981312 * t
    omega
  · rw [walk_sound 5 (x := (2090343, 2359296)) (y := (5291183, 5971968)) (by decide +kernel) t]
    show 2090343 + 2359296 * t ≤ 5291183 + 5971968 * t
    omega
  · rw [walk_sound 6 (x := (2090343, 2359296)) (y := (7936775, 8957952)) (by decide +kernel) t]
    show 2090343 + 2359296 * t ≤ 7936775 + 8957952 * t
    omega
  · rw [walk_sound 7 (x := (2090343, 2359296)) (y := (11905163, 13436928)) (by decide +kernel) t]
    show 2090343 + 2359296 * t ≤ 11905163 + 13436928 * t
    omega
  · rw [walk_sound 8 (x := (2090343, 2359296)) (y := (17857745, 20155392)) (by decide +kernel) t]
    show 2090343 + 2359296 * t ≤ 17857745 + 20155392 * t
    omega
  · rw [walk_sound 9 (x := (2090343, 2359296)) (y := (26786618, 30233088)) (by decide +kernel) t]
    show 2090343 + 2359296 * t ≤ 26786618 + 30233088 * t
    omega
  · rw [walk_sound 10 (x := (2090343, 2359296)) (y := (13393309, 15116544)) (by decide +kernel) t]
    show 2090343 + 2359296 * t ≤ 13393309 + 15116544 * t
    omega
  · rw [walk_sound 11 (x := (2090343, 2359296)) (y := (20089964, 22674816)) (by decide +kernel) t]
    show 2090343 + 2359296 * t ≤ 20089964 + 22674816 * t
    omega
  · rw [walk_sound 12 (x := (2090343, 2359296)) (y := (10044982, 11337408)) (by decide +kernel) t]
    show 2090343 + 2359296 * t ≤ 10044982 + 11337408 * t
    omega
  · rw [walk_sound 13 (x := (2090343, 2359296)) (y := (5022491, 5668704)) (by decide +kernel) t]
    show 2090343 + 2359296 * t ≤ 5022491 + 5668704 * t
    omega

/-- Request 0 live at the parent puts the gate in `S`. -/
theorem gate6561_sparse (t : ℕ)
    (live : drops (4 * B6561 t - 1) (Nat.size (4 * B6561 t - 1)) (4 * B6561 t - 1) = false) :
    TriplingMersenneSupport.S (gate6561 t) :=
  TiedInheritedLiveness.gate_of_merge (B := B6561 t) (i := 12) (j := 0)
    (by simp only [gate6561]; omega) (by simp only [gate6561]; omega)
    (by simp only [gate6561, B6561]; omega) live (merge6561 t) (by omega) (prefix6561 t)

/-- At every request-0-live parent of the class the sparse Below pays `P (9 B - 1) ↔ P gate`. -/
theorem gate6561_transfer {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (t : ℕ)
    (hB : TriplingMersenneSupport.S (B6561 t))
    (live : drops (4 * B6561 t - 1) (Nat.size (4 * B6561 t - 1)) (4 * B6561 t - 1) = false)
    (below : TriplingAgreementBelowWith OneFamilyChainEndToEnd.V P (B6561 t)) :
    P (9 * B6561 t - 1) ↔ P (gate6561 t) :=
  TiedInheritedLiveness.transfer_of_merge hp (i := 12) (j := 0) hB
    (by simp only [gate6561]; omega) (by simp only [gate6561]; omega)
    (by simp only [gate6561, B6561]; omega) live (merge6561 t) (by omega) (prefix6561 t) below

#print axioms gate2187_sparse
#print axioms gate2187_transfer
#print axioms gate6561_sparse
#print axioms gate6561_transfer
end CollatzConjecture.TiedInheritedGates
