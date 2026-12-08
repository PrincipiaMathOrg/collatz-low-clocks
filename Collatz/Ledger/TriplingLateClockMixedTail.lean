import Collatz.Ledger.TriplingResonantDepthZero

namespace CollatzConjecture

open Function

set_option maxRecDepth 5000
set_option maxHeartbeats 900000

private theorem mixedTailLabel {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {l x y : ℕ} (h : shortcutStep^[l] x = y) : P x ↔ P y := by
  subst y
  induction l with
  | zero => rfl
  | succ l ih => rw [iterate_succ_apply']; exact ih.trans (hp _)

/-- The positive reference traces from 5 and 8 leave binary precisions
differing by one. A single admissible small phase edge joins the labels. -/
theorem triplingLateClockMixedTail_afterStep {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hcap : ∀ c, W c ≤ 1048576 * c)
    {b w : ℕ} (hw : 0 < w) (h64 : 64 ∣ w) (hprice : 1048576 * w ≤ W b)
    (hbelow : TriplingAgreementBelowWith W P b) : P (3 * w + 5) ↔ P (9 * w + 8) := by
  obtain ⟨w₀, hw₀⟩ := h64
  obtain ⟨e, t, hpart, ht⟩ := adaptive_exists_odd_part w₀ (by omega)
  let k := e / 2
  let q := 3 ^ (k + 1) * t
  let x := 4 ^ k * t
  have hq : Odd q := ((by decide : Odd 3).pow).mul ht
  have hq3 : 3 ∣ q := ⟨3 ^ k * t, by dsimp [q]; rw [pow_succ]; ring⟩
  have hx : 0 < x := by have := ht.pos; dsimp [x]; positivity
  have hqsize : q ≤ 3 * x := by
    have hpow : (3 : ℕ) ^ k ≤ 4 ^ k := Nat.pow_le_pow_left (by decide) _
    rw [show q = 3 * (3 ^ k * t) by dsimp [q]; rw [pow_succ]; ring]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right t hpow)
  have hsize (m : ℕ) (hm : m + 2 * k ≤ e) : 64 * (2 ^ m * x) ≤ w := by
    have hpow : 2 ^ m * 4 ^ k ≤ (2 : ℕ) ^ e := by
      rw [show (4 : ℕ) = 2 ^ 2 by decide, ← pow_mul, ← pow_add]
      exact Nat.pow_le_pow_right (by decide) hm
    rw [hw₀, hpart]
    apply Nat.mul_le_mul_left
    dsimp [x]
    rw [← mul_assoc]
    exact Nat.mul_le_mul_right _ hpow
  have hpay (c : ℕ) (hc : c < w) : W c < W b :=
    (hcap c).trans_lt ((Nat.mul_lt_mul_of_pos_left hc (by decide)).trans_le hprice)
  have hl : shortcutStep^[4] (3 * w + 5) = 1 + 2 ^ (e + 2) * (3 ^ 2 * t) := by
    rw [show 3 * w + 5 = 5 + 2 ^ 4 * (2 ^ (e + 2) * (3 * t)) by
      rw [hw₀, hpart, pow_add]; ring, shortcutIterate_add_pow]
    change 1 + 3 * (2 ^ (e + 2) * (3 * t)) = _
    ring
  have hr : shortcutStep^[3] (9 * w + 8) = 1 + 2 ^ (e + 3) * (3 ^ 2 * t) := by
    rw [show 9 * w + 8 = 8 + 2 ^ 3 * (2 ^ (e + 3) * (3 ^ 2 * t)) by
      rw [hw₀, hpart, pow_add]; ring, shortcutIterate_add_pow]
    change 1 + 1 * (2 ^ (e + 3) * (3 ^ 2 * t)) = _
    rw [one_mul]
  by_cases he : e % 2 = 0
  · have hleft := (mixedTailLabel hp hl).trans
      (triplingRationalBridgePhase hp (n := e + 2) (E := 2) (i := k + 2) ht (by dsimp [k]; omega))
    have hright := (mixedTailLabel hp hr).trans
      (triplingRationalBridgePhase hp (n := e + 3) (E := 2) (i := k + 2) ht (by dsimp [k]; omega))
    rw [show (e + 2) % 2 = 0 by omega] at hleft
    rw [show (e + 3) % 2 = 1 by omega] at hright
    change P (3 * w + 5) ↔ P (3 ^ (k + 2) * t) at hleft
    change P (9 * w + 8) ↔ P (2 + 3 ^ (k + 2 + 2) * t) at hright
    rw [show 3 ^ (k + 2) * t = 3 * q by simp only [q, pow_add]; ring] at hleft
    rw [show 2 + 3 ^ (k + 2 + 2) * t = 27 * q + 2 by simp only [q, pow_add]; ring] at hright
    have hs := hsize 0 (by dsimp [k]; omega)
    exact hleft.trans ((triplingPositive_firstSmallEdge hp hq hq3
      (hpay _ (by omega)) hbelow).trans hright.symm)
  · have hleft := (mixedTailLabel hp hl).trans
      (triplingRationalBridgePhase hp (n := e + 2) (E := 2) (i := k + 2) ht (by dsimp [k]; omega))
    have hright := (mixedTailLabel hp hr).trans
      (triplingRationalBridgePhase hp (n := e + 3) (E := 2) (i := k + 3) ht (by dsimp [k]; omega))
    rw [show (e + 2) % 2 = 1 by omega] at hleft
    rw [show (e + 3) % 2 = 0 by omega] at hright
    change P (3 * w + 5) ↔ P (2 + 3 ^ (k + 2 + 2) * t) at hleft
    change P (9 * w + 8) ↔ P (3 ^ (k + 3) * t) at hright
    rw [show 2 + 3 ^ (k + 2 + 2) * t = 27 * q + 2 by simp only [q, pow_add]; ring] at hleft
    rw [show 3 ^ (k + 3) * t = 9 * q by simp only [q, pow_add]; ring] at hright
    have hs := hsize 1 (by dsimp [k]; omega)
    exact hleft.trans ((triplingPositive_secondSmallEdge hp hq hq3
      (hpay _ (by omega)) hbelow).trans hright.symm)

/-- Coefficient form of the same return at the shared clock-86 endpoints. -/
theorem triplingLateClockMixedTail_cofactor {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hcap : ∀ c, W c ≤ 1048576 * c)
    {b w : ℕ} (hw : 0 < w) (h64 : 64 ∣ w) (hprice : 1048576 * w ≤ W b)
    (hbelow : TriplingAgreementBelowWith W P b) : P (2 * w + 3) ↔ P (6 * w + 5) := by
  have hl : shortcutStep (2 * w + 3) = 3 * w + 5 := by
    rw [shortcutStep, ite_eq_right (Nat.not_even_iff_odd.mpr (Nat.odd_iff.mpr (by omega)))]
    omega
  have hr : shortcutStep (6 * w + 5) = 9 * w + 8 := by
    rw [shortcutStep, ite_eq_right (Nat.not_even_iff_odd.mpr (Nat.odd_iff.mpr (by omega)))]
    omega
  exact (mixedTailLabel hp (l := 1) hl).trans
    ((triplingLateClockMixedTail_afterStep hp hcap hw h64 hprice hbelow).trans
      (mixedTailLabel hp (l := 1) hr).symm)

#print axioms triplingLateClockMixedTail_afterStep
#print axioms triplingLateClockMixedTail_cofactor

end CollatzConjecture
