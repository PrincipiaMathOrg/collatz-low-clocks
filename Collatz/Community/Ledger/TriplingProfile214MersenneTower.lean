import Collatz.Community.Ledger.OneFamilyReduction
import Collatz.Community.Ledger.TriplingProfile214TowerSlice

/-!
# The w = 1 residual tower of profile (2;1,4)

Parents `Bt t = (2^(37+162t) - 2)/27`, the complete list of parents
`B = 10 + 144 k` with `243 k + 17` a power of two.
* `Bt_spec`, `Bt_mod`, `Bt_index`: the arithmetic of the family;
* `parent_exit`: `T^[7+2(15+81t)] (Bt t) = 1 + 3^(15+81t)`;
* `child_exit`: `T^[37+162t] (9 Bt t - 1) = 3^(35+162t) - 1`;
* `paid`: for `t ≥ 1`, `9 * 196609 * (1 + 3^(15+81t)) ≤ Bt t`;
* `comparison_iff_of_rank`: for `t ≥ 1`, given the comparisons at all smaller
  parents of the profile, the comparison at `Bt t` is equivalent to
  `P (3^(35+162t) - 1) ↔ P 1`.
No comparison is proved here.
-/
namespace CollatzConjecture.TriplingProfile214MersenneTower
open Function

/-- The w = 1 parents. -/
def Bt (t : ℕ) : ℕ := (2 ^ (37 + 162 * t) - 2) / 27

/-- Their index in the family 10 + 144 k. -/
def kt (t : ℕ) : ℕ := (2 ^ (33 + 162 * t) - 17) / 243

theorem pow_mod (t : ℕ) : 2 ^ (33 + 162 * t) % 243 = 17 := by
  have a : 2 ^ 33 % 243 = 17 := by norm_num
  have b : (2 ^ 162) ^ t % 243 = 1 := by
    rw [Nat.pow_mod]; norm_num
  have h : 2 ^ (33 + 162 * t) % 243 = (2 ^ 33 % 243) * ((2 ^ 162) ^ t % 243) % 243 := by
    rw [pow_add, pow_mul, Nat.mul_mod]
  rw [h, a, b]

theorem kt_spec (t : ℕ) : 243 * kt t + 17 = 2 ^ (33 + 162 * t) := by
  have h := pow_mod t
  have hge : 17 ≤ 2 ^ (33 + 162 * t) :=
    calc 17 ≤ 2 ^ 33 := by norm_num
      _ ≤ 2 ^ (33 + 162 * t) := Nat.pow_le_pow_right (by norm_num) (by omega)
  unfold kt
  omega

theorem pow_shift (t : ℕ) : 2 ^ (37 + 162 * t) = 16 * 2 ^ (33 + 162 * t) := by ring

theorem Bt_eq (t : ℕ) : Bt t = 10 + 144 * kt t := by
  have h := kt_spec t
  have h16 := pow_shift t
  unfold Bt
  omega

theorem Bt_spec (t : ℕ) : 27 * Bt t + 2 = 2 ^ (37 + 162 * t) := by
  have h := kt_spec t
  have h16 := pow_shift t
  have hb := Bt_eq t
  omega

theorem Bt_mod (t : ℕ) : Bt t % 144 = 10 := by
  rw [Bt_eq]; omega

theorem Bt_index (t : ℕ) : 243 * ((Bt t - 10) / 144) + 17 = 2 ^ (33 + 162 * t) := by
  have h : (Bt t - 10) / 144 = kt t := by rw [Bt_eq]; omega
  rw [h]; exact kt_spec t

theorem tower (t : ℕ) : 243 * kt t + 17 = 2 ^ (3 + 2 * (15 + 81 * t) + 0) * 1 := by
  rw [kt_spec]; ring

theorem parent_exit (t : ℕ) :
    shortcutStep^[7 + 2 * (15 + 81 * t)] (Bt t) = 1 + 3 ^ (15 + 81 * t) := by
  have key := TriplingProfile214TowerSlice.parent_exit (15 + 81 * t) 0 1 (kt t) (tower t)
  rw [Bt_eq]
  exact key.trans (by ring)

theorem child_exit (t : ℕ) :
    shortcutStep^[37 + 162 * t] (9 * Bt t - 1) = 3 ^ (35 + 162 * t) - 1 := by
  have key := TriplingProfile214TowerSlice.child_exit (15 + 81 * t) 0 1 (kt t) (tower t)
  have e0 : 9 * Bt t - 1 = 89 + 1296 * kt t := by rw [Bt_eq]; omega
  have e1 : 7 + 2 * (15 + 81 * t) + 0 = 37 + 162 * t := by ring
  have e2 : 3 ^ (5 + 2 * (15 + 81 * t) + 0) * 1 = 3 ^ (35 + 162 * t) := by ring
  rw [e1, e2] at key
  rw [e0]; exact key

theorem pow_bound (t : ℕ) : 3 ^ (15 + 81 * (t + 1)) ≤ 2 ^ (10 + 162 * (t + 1)) := by
  induction t with
  | zero => norm_num
  | succ t ih =>
    have h81 : (3 : ℕ) ^ 81 ≤ 2 ^ 162 := by norm_num
    have e3 : 15 + 81 * (t + 1 + 1) = 15 + 81 * (t + 1) + 81 := by ring
    have e2 : 10 + 162 * (t + 1 + 1) = 10 + 162 * (t + 1) + 162 := by ring
    rw [e3, e2, pow_add 3 (15 + 81 * (t + 1)) 81, pow_add 2 (10 + 162 * (t + 1)) 162]
    exact Nat.mul_le_mul ih h81

/-- The lower exit is paid for at nine times the one-family constant. -/
theorem paid (t : ℕ) (ht : 1 ≤ t) : 9 * 196609 * (1 + 3 ^ (15 + 81 * t)) ≤ Bt t := by
  obtain ⟨s, rfl⟩ : ∃ s, t = s + 1 := ⟨t - 1, by omega⟩
  have hb := pow_bound s
  have hs := Bt_spec (s + 1)
  have h27 : 2 ^ (37 + 162 * (s + 1)) = 134217728 * 2 ^ (10 + 162 * (s + 1)) := by
    rw [show 37 + 162 * (s + 1) = 27 + (10 + 162 * (s + 1)) by ring, pow_add]
    norm_num
  have hpos : 1 ≤ 3 ^ (15 + 81 * (s + 1)) := Nat.one_le_pow _ _ (by norm_num)
  rw [h27] at hs
  omega

theorem paid_one (t : ℕ) (ht : 1 ≤ t) : 196609 * (1 + 3 ^ (15 + 81 * t)) ≤ Bt t := by
  have h := paid t ht
  omega

/-- On the w = 1 tower, under the comparisons at all smaller parents, the
callback is the single label P (3^(35+162t) - 1) ↔ P 1. -/
theorem comparison_iff_of_rank {P : ℕ → Prop} (hp : ∀ m, P m ↔ P (shortcutStep m)) (t : ℕ)
    (ht : 1 ≤ t)
    (hq : ∀ j, 10 + 144 * j < Bt t → (P (10 + 144 * j) ↔ P (9 * (10 + 144 * j) - 1))) :
    (P (Bt t) ↔ P (9 * Bt t - 1)) ↔ (P (3 ^ (35 + 162 * t) - 1) ↔ P 1) := by
  have hpay := paid_one t ht
  have hlow : P (1 + 3 ^ (15 + 81 * t)) ↔ P 1 :=
    OneFamilyReduction.invariant_below_of_profile214 hp (1 + 3 ^ (15 + 81 * t))
      (fun j hj => hq j (lt_of_lt_of_le hj hpay)) (1 + 3 ^ (15 + 81 * t)) (by positivity) le_rfl
  have h1 : P (Bt t) ↔ P (1 + 3 ^ (15 + 81 * t)) := by
    rw [← parent_exit t]; exact TrivialCycleLadder.label_iterate hp _ _
  have h2 : P (9 * Bt t - 1) ↔ P (3 ^ (35 + 162 * t) - 1) := by
    rw [← child_exit t]; exact TrivialCycleLadder.label_iterate hp _ _
  rw [h1, h2, hlow]
  exact ⟨fun h => h.symm, fun h => h.symm⟩

end CollatzConjecture.TriplingProfile214MersenneTower
