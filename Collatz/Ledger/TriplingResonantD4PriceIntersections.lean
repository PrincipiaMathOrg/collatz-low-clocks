import Collatz.Ledger.TriplingSelectiveShallowRank

namespace CollatzConjecture

set_option maxRecDepth 8000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 600

/-- The middle small comparison meets the explicit shallow reserve exactly
on the two indicated congruence families. -/
theorem triplingD4_middleSmallPriceReserved {q : ℕ} (hq : 3 ∣ q) :
    TriplingShallowPriceReserved (1 + 24 * q) ↔
      (2 ^ 38 ∣ 1 + 9 * q ∨ q % 64 = 21) := by
  unfold TriplingShallowPriceReserved
  have hlong : 2199023255552 ∣ 9 * (1 + 24 * q) + 15 ↔ 2 ^ 38 ∣ 1 + 9 * q := by
    constructor
    · rintro ⟨k, hk⟩
      have hm : 8 * (3 * (1 + 9 * q)) = 8 * (2 ^ 38 * k) := by
        rw [show (8 : ℕ) * (3 * (1 + 9 * q)) = 9 * (1 + 24 * q) + 15 by ring, hk]
        norm_num
        ring
      have hdiv : 2 ^ 38 ∣ 3 * (1 + 9 * q) := ⟨k, Nat.eq_of_mul_eq_mul_left (by decide) hm⟩
      exact (by decide : Nat.Coprime (2 ^ 38) 3).dvd_of_dvd_mul_left hdiv
    · rintro ⟨k, hk⟩
      refine ⟨3 * k, ?_⟩
      rw [show 9 * (1 + 24 * q) + 15 = 24 * (1 + 9 * q) by ring, hk]
      norm_num
      ring
  have heven : (1 + 24 * q) % 4608 = 505 ↔ q % 64 = 21 := by
    constructor
    · intro h
      have he := Nat.mod_add_div (1 + 24 * q) 4608
      rw [h] at he
      omega
    · intro h
      have he := Nat.mod_add_div q 64
      rw [h] at he
      obtain ⟨k, hk⟩ := hq
      have hf : 1 + 24 * q = 505 + 4608 * (q / 64 / 3) := by omega
      rw [hf]
      omega
  rw [hlong, heven]

/-- One arithmetic overlap triggers the deep, shallow and free-phase lower
bounds at the three small comparison bases. -/
theorem triplingD4_smallPriceLongOverlap {q : ℕ} (h : 2 ^ 38 ∣ 1 + 9 * q) :
    (274877906944 ∣ 3 * (1 + 12 * q) + 1) ∧
      TriplingShallowPriceReserved (1 + 24 * q) ∧ TriplingFreePhaseBase (1 + 36 * q) := by
  have hdeep : 274877906944 ∣ 3 * (1 + 12 * q) + 1 := by
    rw [show 3 * (1 + 12 * q) + 1 = 4 * (1 + 9 * q) by ring]
    exact dvd_mul_of_dvd_right h _
  have hsh : TriplingShallowPriceReserved (1 + 24 * q) := by
    left
    obtain ⟨k, hk⟩ := h
    refine ⟨3 * k, ?_⟩
    rw [show 9 * (1 + 24 * q) + 15 = 24 * (1 + 9 * q) by ring, hk]
    norm_num
    ring
  have h8 : (8 : ℕ) ∣ 1 + 9 * q := (by decide : 8 ∣ 2 ^ 38).trans h
  obtain ⟨k, hk⟩ := h8
  have hkpos : 0 < k := by clear h hdeep hsh; omega
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hkpos.ne'
  have hz : 1 + 27 * q = 2 * (12 * j + 11) := by clear h hdeep hsh; omega
  have ho : Odd (12 * j + 11) := ⟨6 * j + 5, by ring⟩
  have hp : (3 ^ 1 * (12 * j + 11)) % 4 = 1 := by
    rw [show (3 : ℕ) ^ 1 * (12 * j + 11) = 1 + 4 * (9 * j + 8) by ring]
    simp
  refine ⟨hdeep, hsh, ⟨1, 12 * j + 11, ?_, ho, hp⟩⟩
  rw [show 3 * (1 + 36 * q) + 1 = 4 * (1 + 27 * q) by ring, hz]
  rfl

/-- On the long-reserve overlap a rank preserving the existing price
premises cannot buy any of the three small helpers below a light D4 target. -/
theorem triplingD4_smallPriceObstruction {W : ℕ → ℕ}
    (hdeep : ∀ a, deepAdaptiveTriplingWeight a ≤ W a)
    (hsh : ∀ a, a % 16 = 9 → TriplingShallowPriceReserved a → 1048576 * a ≤ W a)
    {d s w : ℕ} (hd : d ≤ 2) (hs : 8 ≤ s) (hshort : s ≤ 23) (hw : Odd w)
    (hlight : W (2 ^ d * (1 + 2 ^ s * w)) = 2 ^ d * (1 + 2 ^ s * w))
    (hreserve : 2 ^ 38 ∣ 1 + 9 * (3 ^ ((s - 4) / 2) * w)) :
    let b := 2 ^ d * (1 + 2 ^ s * w)
    let q := 3 ^ ((s - 4) / 2) * w
    W b < W (1 + 12 * q) ∧ W b < W (1 + 24 * q) ∧ W b < W (1 + 36 * q) := by
  let b := 2 ^ d * (1 + 2 ^ s * w)
  let q := 3 ^ ((s - 4) / 2) * w
  let c1 := 1 + 12 * q
  let c2 := 1 + 24 * q
  let c3 := 1 + 36 * q
  obtain ⟨h1, h2, h3⟩ := triplingD4_smallPriceLongOverlap hreserve
  have hc1 : 1048576 * c1 ≤ W c1 := by
    have h := hdeep c1
    exact (by simpa only [deepAdaptiveTriplingWeight,
      ite_eq_left (show 274877906944 ∣ 3 * c1 + 1 from h1)] using h)
  have hc2mod : c2 % 16 = 9 := by
    have ho : Odd q := ((by decide : Odd (3 : ℕ)).pow).mul hw
    obtain ⟨k, hk⟩ := ho
    change (1 + 24 * q) % 16 = 9
    rw [hk, show 1 + 24 * (2 * k + 1) = 9 + 16 * (1 + 3 * k) by ring]
    simp
  have hc2 : 1048576 * c2 ≤ W c2 := hsh c2 hc2mod h2
  have hc3 : 1048576 * c3 ≤ W c3 := by
    have h := hdeep c3
    unfold deepAdaptiveTriplingWeight at h
    split_ifs at h
    · exact h
    · have hfree : TriplingFreePhaseBase c3 ∨ c3 % 262144 = 194543 := Or.inl h3
      simpa only [adaptiveTriplingWeight, ite_eq_left hfree] using h
  have hwpos := hw.pos
  have hpow3 : 9 ≤ (3 : ℕ) ^ ((s - 4) / 2) :=
    Nat.pow_le_pow_right (by decide : 0 < (3 : ℕ)) (by omega : 2 ≤ (s - 4) / 2)
  have hq : 9 * w ≤ q := Nat.mul_le_mul_right _ hpow3
  have hnum : b ≤ (4 * (1 + 2 ^ 23)) * w := calc
    _ ≤ 4 * (1 + 2 ^ 23 * w) := Nat.mul_le_mul
      (Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) hd)
      (Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) hshort)) _)
    _ ≤ 4 * (w + 2 ^ 23 * w) := Nat.mul_le_mul_left _ (Nat.add_le_add_right (by omega) _)
    _ = _ := by ring
  have hcost (a : ℕ) (ha : 12 ≤ a) : W b < 1048576 * (1 + a * q) := calc
    W b = b := hlight
    _ ≤ (4 * (1 + 2 ^ 23)) * w := hnum
    _ < (1048576 * 12 * 9) * w := Nat.mul_lt_mul_of_pos_right (by decide) hwpos
    _ ≤ 1048576 * (1 + a * q) := by
      rw [mul_assoc (1048576 : ℕ), mul_assoc 1048576]
      apply Nat.mul_le_mul_left
      rw [mul_assoc 12]
      exact (Nat.mul_le_mul ha hq).trans (Nat.le_add_left _ _)
  exact ⟨(hcost 12 le_rfl).trans_le hc1, (hcost 24 (by decide)).trans_le hc2,
    (hcost 36 (by decide)).trans_le hc3⟩

#print axioms triplingD4_middleSmallPriceReserved
#print axioms triplingD4_smallPriceObstruction

end CollatzConjecture
