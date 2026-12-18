import Collatz.Community.Ledger.TriplingAffordableDoublingStep

/-! # Bit-length of the affordable-doubling parents

Part lean-54c62e4c10b4 (n-36bd34a777). For `B = 10+144k` and the family
`TriplingAffordableDoublingStep.Fam a w d u k`:

* `log_lower`: every member has `d < log2 (B+1)` (indeed `2^(d+1) ≤ B`, from `3^(2d+34) ≤ 2^d (6B-1)+1`).
* `exists_family_bitlength`: for every `d ≥ 40` with `27 ∣ 59·2^d+1` and every `N` the CRT
  construction gives a member with `N < k` and `log2 (B+1) < 12d+298+N`; with `N = 0`,
  `log2 (B+1) < 12d+395` (`exists_family_bitlength_zero`).
* `upper_fails`: the upper bound is a property of the construction, not of `Fam`: for the same `d`
  there are members with `12d+395 ≤ log2 (B+1)`. -/

namespace CollatzConjecture.TriplingAffordableBitLength

open Function TriplingOneFamilySparseRequests TriplingDeepRowZeroWindow
open TriplingAffordableDoublingStep

set_option maxHeartbeats 1000000 in
theorem exists_family_sized (d : ℕ) (hd : 40 ≤ d) (h27 : 27 ∣ 59*2^d+1) (N : ℕ) :
    ∃ a w u k, N < k ∧ Fam a w d u k ∧ a = 4*(2*d+36) + (N+81) ∧ w < 2*3^(2*d+36) := by
  obtain ⟨n, hn⟩ : ∃ n, n = 2*d+36 := ⟨_, rfl⟩
  obtain ⟨a, ha⟩ : ∃ a, a = 4*n + (N+81) := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c, c = a+d+5 := ⟨_, rfl⟩
  have h3odd : 3^n % 2 = 1 := Nat.odd_iff.mp (Odd.pow ⟨1, rfl⟩)
  obtain ⟨i2, two_i2⟩ : ∃ i2, 2*i2 = 3^n+1 := ⟨(3^n+1)/2, by omega⟩
  have h9 : 9 ≤ 13*2^d := by
    have : 1 ≤ 2^d := Nat.one_le_two_pow
    omega
  obtain ⟨X, hX⟩ : ∃ X, X = 13*2^d - 9 := ⟨_, rfl⟩
  obtain ⟨w, hw⟩ : ∃ w, w = (i2^c * X) % 3^n + 3^n := ⟨_, rfl⟩
  have npos : 0 < 3^n := by positivity
  have wpos : 0 < w := by omega
  have wlt : w < 2*3^n := by have := Nat.mod_lt (i2^c * X) npos; omega
  have cong : 2^c * w ≡ X [MOD 3^n] := by
    have h1 : w ≡ i2^c * X [MOD 3^n] := by
      unfold Nat.ModEq
      rw [hw, Nat.add_mod_right, Nat.mod_mod]
    have h2 : 3^n + 1 ≡ 1 [MOD 3^n] := by
      unfold Nat.ModEq
      rw [Nat.add_mod_left]
    calc 2^c * w ≡ 2^c * (i2^c * X) [MOD 3^n] := Nat.ModEq.mul_left _ h1
      _ = (3^n+1)^c * X := by rw [← two_i2, mul_pow]; ring
      _ ≡ 1^c * X [MOD 3^n] := Nat.ModEq.mul_right _ (Nat.ModEq.pow _ h2)
      _ = X := by rw [one_pow, one_mul]
  have D1 : ((3^n : ℕ) : ℤ) ∣ (X : ℤ) - ((2^c * w : ℕ) : ℤ) := (Nat.modEq_iff_dvd).mp cong
  rw [hX] at D1
  push_cast [Nat.cast_sub h9] at D1
  have hdvd243 : (243:ℤ) ∣ 3^n := by
    rw [hn]; exact ⟨3^(2*d+31), by ring⟩
  have h27' : (27:ℤ) ∣ 59*2^d+1 := by exact_mod_cast h27
  have D2 : (243:ℤ) ∣ (2^a*w - 17) * 2^(d+5) := by
    have e : ((2:ℤ)^a*w - 17) * 2^(d+5) =
        -((13*2^d-9) - 2^c*w) - 9*(59*2^d+1) := by
      rw [hc]; ring
    rw [e]
    apply dvd_sub (dvd_neg.mpr (dvd_trans hdvd243 D1))
    obtain ⟨q, hq⟩ := h27'
    exact ⟨q, by rw [hq]; ring⟩
  have cop : IsCoprime (243:ℤ) (2^(d+5)) := IsCoprime.pow_right ⟨1, -121, by norm_num⟩
  have D3 : (243:ℤ) ∣ 2^a*w - 17 := cop.dvd_of_dvd_mul_right D2
  have h17 : 17 ≤ 2^a*w := by
    have : 32 ≤ 2^a := by
      calc 32 = 2^5 := by norm_num
        _ ≤ 2^a := Nat.pow_le_pow_right (by norm_num) (by omega)
    nlinarith
  have D3n : 243 ∣ 2^a*w - 17 := by
    have : ((243:ℕ):ℤ) ∣ ((2^a*w - 17 : ℕ) : ℤ) := by
      rw [Nat.cast_sub h17]; push_cast; exact D3
    exact Int.natCast_dvd_natCast.mp this
  obtain ⟨k, hk0⟩ := D3n
  have hk : 243*k+17 = 2^a*w := by omega
  have six : 6*(10+144*k)-1 = 59+864*k := by omega
  have D4 : (9:ℤ) * 3^(2*d+34) ∣ 9 * ((2^d*(59+864*k) + 1 : ℕ) : ℤ) := by
    have e1 : (9:ℤ) * 3^(2*d+34) = 3^n := by rw [hn]; ring
    have hk' : ((243*k+17 : ℕ) : ℤ) = ((2^a*w : ℕ) : ℤ) := by rw [hk]
    push_cast at hk' ⊢
    have e2 : (9:ℤ) * (2^d*(59+864*k) + 1) = -((13*2^d-9) - 2^c*w) := by
      have h2c : (2:ℤ)^c*w = 2^d*32*(2^a*w) := by rw [hc]; ring
      rw [h2c, show (2:ℤ)^a*w = 243*k+17 by linarith]
      ring
    rw [e1, e2]
    exact dvd_neg.mpr D1
  have D5 := (mul_dvd_mul_iff_left (by norm_num : (9:ℤ) ≠ 0)).mp D4
  have D5n : 3^(2*d+34) ∣ 2^d*(59+864*k) + 1 := by exact_mod_cast D5
  obtain ⟨u, hu0⟩ := D5n
  refine ⟨a, w, u, k, ?_, ⟨by omega, hk, ?_, hd, by rw [six, hu0]⟩, by rw [ha, hn], by rw [← hn]; exact wlt⟩
  · have hNa : 2^(N+81) ≤ 2^a := Nat.pow_le_pow_right (by norm_num) (by omega)
    have hN : N < 2^N := ltPow N
    have e : 2^(N+81) = 2^N * 2^81 := pow_add _ _ _
    have : 2^a ≤ 2^a*w := Nat.le_mul_of_pos_right _ wpos
    norm_num at e
    omega
  · have g1 := growth n (by omega)
    have g2 : 2^(N+81) ≤ 3^(N+81) := Nat.pow_le_pow_left (by norm_num) _
    have e1 : 2^a = 16^n * 2^(N+81) := by
      rw [ha, pow_add (2:ℕ) (4*n) (N+81), pow_mul]; norm_num
    have e2 : 3^(a+2) = 9 * 81^n * 3^(N+81) := by
      rw [ha, pow_add (3:ℕ) (4*n+(N+81)) 2, pow_add (3:ℕ) (4*n) (N+81), pow_mul]
      norm_num <;> ring
    have e3 : (16:ℕ)^n * 3^n = 48^n := by rw [← mul_pow]; norm_num
    rw [e1, e2]
    calc 8*(16^n*2^(N+81)*w) < 8*(16^n*2^(N+81)*(2*3^n)) :=
          Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_pos_left wlt (by positivity))
            (by norm_num)
      _ = (16*(16^n*3^n))*2^(N+81) := by ring
      _ = (16*48^n)*2^(N+81) := by rw [e3]
      _ ≤ (9*81^n)*3^(N+81) := Nat.mul_le_mul g1 g2
      _ = 9 * 81^n * 3^(N+81) := by ring

variable {a w d u k : ℕ}

theorem log_lower (F : Fam a w d u k) : d < Nat.log 2 (10+144*k+1) := by
  have hu := F.hu
  have upos : 0 < u := Nat.pos_of_ne_zero (by rintro rfl; rw [mul_zero] at hu; omega)
  have h1 : 3^(2*d+34) ≤ 2^d*(6*(10+144*k)-1)+1 := by
    rw [← hu]; exact Nat.le_mul_of_pos_right _ upos
  have key : 2^(d+1) ≤ 10+144*k := by
    by_contra hB
    push_neg at hB
    have e1 : 2^(d+1) = 2*2^d := by ring
    have hle : 6*(10+144*k)-1 ≤ 12*2^d := by omega
    have h2 : 2^d*(6*(10+144*k)-1) ≤ 2^d*(12*2^d) := Nat.mul_le_mul_left _ hle
    have e9 : 3^(2*d+34) = 3^34*9^d := by rw [pow_add, pow_mul]; ring
    have h94 : 4^d ≤ 9^d := Nat.pow_le_pow_left (by norm_num) d
    have e4 : 2^d*(12*2^d) = 12*4^d := by
      rw [show (4:ℕ)^d = 2^d*2^d by rw [← mul_pow]; norm_num]; ring
    have p4 : 1 ≤ 4^d := Nat.one_le_pow _ _ (by norm_num)
    rw [e9] at h1
    rw [e4] at h2
    generalize 2^d*(6*(10+144*k)-1) = Y at h1 h2
    generalize 4^d = Q at h2 h94 p4
    generalize 9^d = R at h1 h94
    rw [show (3:ℕ)^34 = 16677181699666569 by norm_num] at h1
    omega
  exact Nat.le_log_of_pow_le (by norm_num) (by omega)

theorem log_upper (hk : 243*k+17 = 2^a*w) {n : ℕ} (hw : w < 2*3^n) (X : ℕ)
    (hX : a + 2*n + 1 ≤ X) : Nat.log 2 (10+144*k+1) < X := by
  apply Nat.log_lt_of_lt_pow (by omega)
  have h1 : 10+144*k+1 ≤ 2^a*w := by omega
  have h3 : 3^n ≤ 4^n := Nat.pow_le_pow_left (by norm_num) n
  have e : 2^(a+2*n+1) = 2^a*(2*4^n) := by
    rw [show (4:ℕ)^n = 2^(2*n) by rw [pow_mul]; norm_num]; ring
  have h4 : 2^a*w < 2^a*(2*4^n) := Nat.mul_lt_mul_of_pos_left (by omega) (by positivity)
  calc 10+144*k+1 ≤ 2^a*w := h1
    _ < 2^(a+2*n+1) := by rw [e]; exact h4
    _ ≤ 2^X := Nat.pow_le_pow_right (by norm_num) hX

/-- The CRT parents of `exists_family` have bit-length between `d` and `12d+298+N`. -/
theorem exists_family_bitlength (d : ℕ) (hd : 40 ≤ d) (h27 : 27 ∣ 59*2^d+1) (N : ℕ) :
    ∃ a w u k, N < k ∧ Fam a w d u k ∧ d < Nat.log 2 (10+144*k+1) ∧
      Nat.log 2 (10+144*k+1) < 12*d+298+N := by
  obtain ⟨a, w, u, k, hN, F, ha, hw⟩ := exists_family_sized d hd h27 N
  exact ⟨a, w, u, k, hN, F, log_lower F, log_upper F.hk hw _ (by omega)⟩

/-- The bound of n-36bd34a777: `d < log2 (B+1) < 12d+395`. -/
theorem exists_family_bitlength_zero (d : ℕ) (hd : 40 ≤ d) (h27 : 27 ∣ 59*2^d+1) :
    ∃ a w u k, 0 < k ∧ Fam a w d u k ∧ d < Nat.log 2 (10+144*k+1) ∧
      Nat.log 2 (10+144*k+1) < 12*d+395 := by
  obtain ⟨a, w, u, k, hN, F, h1, h2⟩ := exists_family_bitlength d hd h27 0
  exact ⟨a, w, u, k, hN, F, h1, by omega⟩

/-- For `d = 2·3^r-14`, `r ≥ 3`. -/
theorem bitlength_r (r : ℕ) (hr : 3 ≤ r) :
    ∃ a w u k, 0 < k ∧ Fam a w (2*3^r-14) u k ∧ 2*3^r-14 < Nat.log 2 (10+144*k+1) ∧
      Nat.log 2 (10+144*k+1) < 12*(2*3^r-14)+395 := by
  obtain ⟨hd, h27⟩ := d_good r hr
  exact exists_family_bitlength_zero _ hd h27

/-- The upper bound does not hold on all of `Fam`: at the same `d` some members are longer. -/
theorem upper_fails (d : ℕ) (hd : 40 ≤ d) (h27 : 27 ∣ 59*2^d+1) :
    ∃ a w u k, Fam a w d u k ∧ 12*d+395 ≤ Nat.log 2 (10+144*k+1) := by
  obtain ⟨a, w, u, k, hN, F⟩ := exists_family d hd h27 (2^(12*d+395))
  exact ⟨a, w, u, k, F, Nat.le_log_of_pow_le (by norm_num) (by omega)⟩

#print axioms exists_family_bitlength
#print axioms bitlength_r
#print axioms upper_fails
end CollatzConjecture.TriplingAffordableBitLength
