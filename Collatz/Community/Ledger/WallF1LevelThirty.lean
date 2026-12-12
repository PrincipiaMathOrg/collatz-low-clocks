import Collatz.Community.Ledger.F1TowerAdjacent
import Collatz.Community.Ledger.TowerJumpLevelFour
import Collatz.Community.Ledger.TriplingFixedNegativeJumpGrid

/-! # Wall family F1: reduction to level thirty

If the wall family `WallF1` (`b % 1458 = 897 → (P b ↔ P (2b+1))`) holds, then the adjacent tower jump holds from grade 30 and `DeepTowerJumpTwo.LevelAt 30 P` follows.

Connection to Collatz: this is a conditional reduction, not a proof of the conjecture. It shows that one wall family (`WallF1`) implies the level-thirty tower-jump statement, a step toward `noDivergentOrbit` / `noNontrivialCycle` under Below; `WallF1` itself is not proved here. -/

namespace WallBReduction
open CollatzConjecture

/-- The wall family F1 of n-d746192f53 (row 224, j = 6, half z = 1): one of the 219 wall classes. -/
def WallF1 (P : ℕ → Prop) : Prop := ∀ b, b % 1458 = 897 → (P b ↔ P (2 * b + 1))

theorem tm_eq (n : ℕ) : F1TowerAdjacent.Tm n = shortcutStep n := by
  rcases Nat.mod_two_eq_zero_or_one n with h | h
  · rw [F1TowerAdjacent.Tm_even h, TowerJumpIsCollatz.ss_even n h]
  · rw [F1TowerAdjacent.Tm_odd h, TowerJumpIsCollatz.ss_odd n h]

theorem adjacent_of_wallF1 {P : ℕ → Prop} (hp : ∀ n, 0 < n → (P n ↔ P (shortcutStep n)))
    (hW : WallF1 P) (g M : ℕ) (hg : 30 ≤ g) (hM : 1 ≤ M) :
    P (3 ^ g * M - 1) ↔ P (3 ^ (g + 1) * M - 1) :=
  F1TowerAdjacent.f1_adjacent_tower P (fun n hn => by rw [tm_eq]; exact hp n hn) hW g M hg hM

theorem levelAt30_of_wallF1 {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    (hW : WallF1 P) : DeepTowerJumpTwo.LevelAt 30 P := by
  intro c hc hd _ hPc
  obtain ⟨M, rfl⟩ := hd
  have hM : 1 ≤ M := by
    rcases Nat.eq_zero_or_pos M with h | h
    · subst h; simp at hc
    · exact h
  have e : 3 * (3 ^ 30 * M) = 3 ^ (30 + 1) * M := by ring
  rw [e]
  exact (adjacent_of_wallF1 (fun n _ => hp n) hW 30 M le_rfl hM).mp hPc

/-- Under F1, every positive 3-unit shares its label with its whole tower from grade 30 up. -/
theorem floor_of_wallF1 {P : ℕ → Prop} (hp : ∀ n, 0 < n → (P n ↔ P (shortcutStep n)))
    (hW : WallF1 P) (s u : ℕ) (hu : 0 < u) (h3 : ¬ 3 ∣ u) :
    P (3 ^ (30 + s) * u - 1) ↔ P u :=
  (TriplingFixedNegativeJumpGrid.deep_jump_iff_negative_floor hp 30 (by norm_num)).mp
    (fun w hw _ _ => adjacent_of_wallF1 hp hW 30 w le_rfl hw) s u hu h3

theorem wallF1_of_collatz (H : ∀ n, 0 < n → ReachesOne n) : WallF1 ReachesOne :=
  fun b hb => ⟨fun _ => H _ (by omega), fun _ => H b (by omega)⟩

/-- (B), rank-free reading: any wall family containing F1 is the conjecture as soon as the
forward level-30 tower jump is. -/
theorem wallF1_iff_collatz_of_level30
    (h30 : DeepTowerJumpTwo.LevelAt 30 ReachesOne → ∀ n, 0 < n → ReachesOne n) :
    WallF1 ReachesOne ↔ ∀ n, 0 < n → ReachesOne n :=
  ⟨fun hW => h30 (levelAt30_of_wallF1 TowerJumpLevelFour.reaches_invariant hW), wallF1_of_collatz⟩

#print axioms levelAt30_of_wallF1
#print axioms floor_of_wallF1
#print axioms wallF1_iff_collatz_of_level30

end WallBReduction
