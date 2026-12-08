import Collatz.Ledger.TriplingResonantDepthZero

namespace CollatzConjecture

set_option maxRecDepth 5000
set_option maxHeartbeats 900000

/-- The two common positive phase edges close the whole high binary tail
when the shared displacement has a factor of three. -/
theorem triplingLateClockPositiveTail_cofactor {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b w : ℕ} (hw : 0 < w) (h3 : 3 ∣ w) (h8 : 8 ∣ w)
    (hprice : 2 ^ 22 * w ≤ b) (hbelow : TriplingAgreementBelowWith W P b) :
    P (1 + 2 * w) ↔ P (1 + 6 * w) := by
  obtain ⟨w₀, hw₀⟩ := h8
  obtain ⟨e, t, hpart, ht⟩ := adaptive_exists_odd_part w₀ (by omega)
  have hshape : w = 2 ^ (e + 3) * t := by rw [hw₀, hpart, pow_add]; ring
  have h3w : 3 ∣ 2 ^ (e + 3) * t := by rwa [← hshape]
  have h3t : 3 ∣ t := (Nat.prime_three.dvd_mul.mp h3w).resolve_left
    fun h => (by decide : ¬3 ∣ (2 : ℕ)) (Nat.prime_three.dvd_of_dvd_pow h)
  let k := e / 2
  let q := 3 ^ k * t
  have hq : Odd q := ((by decide : Odd 3).pow).mul ht
  have hq3 : 3 ∣ q := h3t.mul_left _
  have hlinks : (e + 4) / 2 = k + 2 := by dsimp [k]; omega
  have hlift : 2 ^ (e + 4) * t = 2 * w := by
    rw [show e + 4 = (e + 3) + 1 by omega, pow_succ, hshape]
    ring
  have hrift : 2 ^ (e + 4) * (3 ^ 1 * t) = 6 * w := calc
    _ = 3 * (2 ^ (e + 4) * t) := by ring
    _ = _ := by rw [hlift]; ring
  have hleft := triplingRationalBridgePhase hp (n := e + 4) (E := 0) (i := k + 1) ht
    (by rw [hlinks])
  rw [pow_zero, one_mul, hlift] at hleft
  have hright := triplingRationalBridgePhase hp (n := e + 4) (E := 1) (i := k + 2) ht
    (by rw [hlinks])
  rw [hrift] at hright
  have hqpow : (3 : ℕ) ^ k ≤ 4 ^ k := Nat.pow_le_pow_left (by decide) _
  have hpow (m : ℕ) (hm : m + 2 * k ≤ e) : 2 ^ m * 4 ^ k ≤ (2 : ℕ) ^ e := by
    rw [show (4 : ℕ) = 2 ^ 2 by decide, ← pow_mul, ← pow_add]
    exact Nat.pow_le_pow_right (by decide) hm
  have hsize (m : ℕ) (hm : m + 2 * k ≤ e) : 8 * (2 ^ m * q) ≤ w := by
    have hq' : 2 ^ m * q ≤ 2 ^ e * t := by
      dsimp [q]
      rw [← mul_assoc]
      exact Nat.mul_le_mul_right _ ((Nat.mul_le_mul_left _ hqpow).trans (hpow m hm))
    rw [hw₀, hpart]
    exact Nat.mul_le_mul_left _ hq'
  have hpay (c : ℕ) (hc : c < 4 * w) : W c < W b :=
    (hW.2.1 c).trans_lt <| (show 1048576 * c < 2 ^ 22 * w by omega).trans_le
      (hprice.trans ((extendedTriplingWeight_ge b).trans (hW.1 b)))
  by_cases he : e % 2 = 0
  · have hpar : (e + 4) % 2 = 0 := by omega
    rw [hpar] at hleft hright
    have hl : triplingMixedPhaseLabel t (k + 1) 0 = 3 * q := by
      change 3 ^ (k + 1) * t = 3 * (3 ^ k * t)
      rw [pow_succ]
      ring
    have hr : triplingMixedPhaseLabel t (k + 2) 0 = 9 * q := by
      change 3 ^ (k + 2) * t = 9 * (3 ^ k * t)
      rw [pow_add]
      ring
    rw [hl] at hleft
    rw [hr] at hright
    have hs := hsize 0 (by dsimp [k]; omega)
    have ha := triplingPositive_firstSmallEdge hp hq hq3 (hpay _ (by omega)) hbelow
    have hb := triplingPositive_secondSmallEdge hp hq hq3 (hpay _ (by omega)) hbelow
    exact hleft.trans (ha.trans (hb.trans hright.symm))
  · have hpar : (e + 4) % 2 = 1 := by omega
    rw [hpar] at hleft hright
    have hl : triplingMixedPhaseLabel t (k + 1) 1 = 27 * q + 2 := by
      change 2 + 3 ^ (k + 1 + 2) * t = 27 * (3 ^ k * t) + 2
      simp only [pow_add]
      ring
    have hr : triplingMixedPhaseLabel t (k + 2) 1 = 27 * (3 * q) + 2 := by
      change 2 + 3 ^ (k + 2 + 2) * t = 27 * (3 * (3 ^ k * t)) + 2
      simp only [pow_add]
      ring
    rw [hl] at hleft
    rw [hr] at hright
    have hs := hsize 1 (by dsimp [k]; omega)
    have ha := triplingPositive_secondSmallEdge hp hq hq3 (hpay _ (by omega)) hbelow
    have hb := triplingPositive_firstSmallEdge hp (((by decide : Odd 3).mul hq))
      (hq3.mul_left 3) (hpay _ (by omega)) hbelow
    rw [show 3 * (3 * q) = 9 * q by ring] at hb
    exact hleft.trans (ha.trans (hb.trans hright.symm))

#print axioms triplingLateClockPositiveTail_cofactor

end CollatzConjecture
