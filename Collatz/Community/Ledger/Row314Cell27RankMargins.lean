import Collatz.Community.Ledger.Row314Cell27TwoFloor

namespace CollatzConjecture.Row314Cell27RankMargins

open ThreeHeightSixGateCertificates (value)
open ThreeLowPairRank (Q)
open Row314Cell27TwoFloor (caller first second index)

set_option exponentiation.threshold 4096
set_option maxRecDepth 40000

theorem first_margin (z : ℕ) : 61 * value first z < value caller z := by
  change 61 * (160938906418 + (2^419 * 3^111) * z) <
    228299610910199708560690 + (2^566 * 3^22) * z
  rw [Nat.mul_add, ← Nat.mul_assoc]
  exact Nat.add_lt_add_of_lt_of_le (by decide +kernel)
    (Nat.mul_le_mul_right z (by decide +kernel))

theorem second_margin (z : ℕ) : 831 * value second z < value caller z := by
  change 831 * (159251309362 + (2^588 * 3^2) * z) <
    228299610910199708560690 + (2^566 * 3^22) * z
  rw [Nat.mul_add, ← Nat.mul_assoc]
  exact Nat.add_lt_add_of_lt_of_le (by decide +kernel)
    (Nat.mul_le_mul_right z (by decide +kernel))

theorem margins_sharp : value caller 1 ≤ 62 * value first 1 ∧
    value caller 1 ≤ 832 * value second 1 := by decide +kernel

theorem of_actual_rank {W : ℕ → ℕ} {P : ℕ → Prop}
    (inv : ∀ n, P n ↔ P (shortcutStep n)) (z : ℕ)
    (h1 : W (value first z) < W (value caller z))
    (h2 : W (value second z) < W (value caller z))
    (below : TriplingAgreementBelowWith W P (value caller z)) :
    Q P (value caller z) := by
  let localWeight : ℕ → ℕ := fun n =>
    if W n < W (value caller z) then n else value caller z
  apply Row314Cell27TwoFloor.two_helpers (W := localWeight) inv z
  · simp [localWeight]
  · simp [localWeight, h1]
  · simp [localWeight, h2]
  · intro n pos row hn
    by_cases affordable : W n < W (value caller z)
    · exact below n pos row affordable
    · simp [localWeight, affordable] at hn

theorem of_fee_bounds {W : ℕ → ℕ} {P : ℕ → Prop}
    (inv : ∀ n, P n ↔ P (shortcutStep n)) (z p : ℕ) (hp : 0 < p)
    (hb : p * value caller z ≤ W (value caller z))
    (h1 : W (value first z) ≤ p * (61 * value first z))
    (h2 : W (value second z) ≤ p * (831 * value second z))
    (below : TriplingAgreementBelowWith W P (value caller z)) :
    Q P (value caller z) :=
  of_actual_rank inv z
    (h1.trans_lt ((Nat.mul_lt_mul_of_pos_left (first_margin z) hp).trans_le hb))
    (h2.trans_lt ((Nat.mul_lt_mul_of_pos_left (second_margin z) hp).trans_le hb)) below

theorem of_fee_bounds_at_index {W : ℕ → ℕ} {P : ℕ → Prop}
    (inv : ∀ n, P n ↔ P (shortcutStep n)) (z p : ℕ) (hp : 0 < p)
    (hb : p * value caller z ≤ W (value caller z))
    (h1 : W (value first z) ≤ p * (61 * value first z))
    (h2 : W (value second z) ≤ p * (831 * value second z))
    (below : TriplingAgreementBelowWith W P (82 + 288 * index z)) :
    Q P (82 + 288 * index z) := by
  rw [← Row314Cell27TwoFloor.caller_index] at below ⊢
  exact of_fee_bounds inv z p hp hb h1 h2 below

#print axioms first_margin
#print axioms second_margin
#print axioms margins_sharp
#print axioms of_actual_rank
#print axioms of_fee_bounds
#print axioms of_fee_bounds_at_index

end CollatzConjecture.Row314Cell27RankMargins
