import Collatz.Ledger.ATGDigitError

/-!
# An explicit precision and error bound at rank N/16

A rational tilt suffices. The final inequality uses only integer powers.
If the squared Frobenius error is W then W^32 ≤ 8^32 N^63.
-/

namespace CollatzConjecture.ATGDigitRate
noncomputable section

open ATGDigitBasis ATGDigitRank ATGDigitCells ATGDigitError ATGCopiedParity

variable {m D g q : ℕ}

theorem rational_tilt (F : ℕ → ℤ) (hq : 1 ≤ q) (h : D+g = m) :
    (Layout.energy (E F D q : Table m) : ℝ) ≤
      8 * ((2:ℝ)^m)^2 * (2^q)^2 * (2^g * (67/70)^m) := by
  have h0 := energy_tilt m F D q (z:=7/5) (by norm_num)
  apply le_of_mul_le_mul_right _ (by positivity : 0 < (7/5:ℝ)^D)
  have ht : (2:ℝ) + 7/5 + (7/5)^2 = (2^2 * (67/70)) * (7/5) := by norm_num
  have hp : (2:ℝ)^q = 2*2^(q-1) := by rw [← pow_succ', Nat.sub_add_cancel hq]
  refine h0.trans ?_
  rw [ht, mul_pow, mul_pow, hp, show ((7/5:ℝ)^m) = (7/5)^D * (7/5)^g by rw [←pow_add, h]]
  calc
    _ ≤ ((2:ℝ)^(q-1))^2 * (32 * (((2^2)^m * (67/70)^m) * ((7/5)^D * 2^g))) := by
      gcongr
      norm_num
    _ = _ := by
      rw [← pow_mul (2:ℝ) 2 m, Nat.mul_comm 2 m, pow_mul]
      ring

theorem tilt_step : 2 * (2 * (67/70:ℝ)^16)^128 ≤ 1 := by
  have h : 2 * (67/70:ℝ)^16 ≤ 994/1000 := by norm_num
  calc
    _ ≤ 2 * (994/1000:ℝ)^128 := by gcongr
    _ ≤ 1 := by norm_num

theorem tilt_decay (h : 2048*g ≤ m) :
    (2^g * (67/70:ℝ)^m)^16 * 2^m ≤ 1 := by
  let a := 2 * (67/70:ℝ)^16
  have hn : 0 ≤ a := by unfold a; positivity
  have ha : a ≤ 1 := by unfold a; norm_num
  calc
    _ = (2:ℝ)^(16*g) * a^m := by
      unfold a
      rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul,
        Nat.mul_comm g 16, Nat.mul_comm m 16]
      ring
    _ ≤ 2^(16*g) * a^(2048*g) :=
      mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hn ha h) (by positivity)
    _ = (2 * a^128)^(16*g) := by
      conv_rhs => rw [mul_pow, ← pow_mul, show 128 * (16*g) = 2048*g by omega]
    _ ≤ 1 := pow_le_one₀ (by positivity) tilt_step

/-- Rank and error are independent of the magnitude of the input table. -/
theorem energy_rate (F : ℕ → ℤ) (hq : 1 ≤ q) (hq' : 64*q ≤ m)
    (h : D+g = m) (hg : 2048*g ≤ m) :
    Layout.energy (E F D q : Table m)^32 ≤ (8:ℤ)^32 * ((2:ℤ)^m)^63 := by
  let T := 2^g * (67/70:ℝ)^m
  have ht : (T^16 * 2^m)^2 ≤ 1 := pow_le_one₀ (by unfold T; positivity) (tilt_decay hg)
  have hp : ((2:ℝ)^q)^64 ≤ 2^m := by
    rw [← pow_mul, Nat.mul_comm]
    exact pow_le_pow_right₀ (by norm_num) hq'
  have he : 0 ≤ (Layout.energy (E F D q : Table m) : ℝ) := by
    unfold Layout.energy
    push_cast
    positivity
  have hb : (Layout.energy (E F D q : Table m) : ℝ)^32 ≤ (8:ℝ)^32 * ((2:ℝ)^m)^63 := by
    apply le_of_mul_le_mul_right _ (by positivity : 0 < ((2:ℝ)^m)^2)
    calc
      _ ≤ (8 * ((2:ℝ)^m)^2 * (2^q)^2 * T)^32 * (2^m)^2 :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ he (rational_tilt F hq h) 32)
          (by positivity)
      _ = 8^32 * ((2:ℝ)^m)^64 * ((2^q)^64) * (T^16 * 2^m)^2 := by ring
      _ ≤ 8^32 * ((2:ℝ)^m)^64 * 2^m * 1 := by gcongr
      _ = _ := by ring
  exact_mod_cast hb

def margin (m : ℕ) : ℕ := ⌈4 * Real.sqrt m⌉₊
def cutoff (m : ℕ) : ℕ := m - margin m

theorem margin_budget (hm : 10240^2 ≤ m) :
    2048 * margin m ≤ m ∧ cutoff m + margin m = m ∧
      (cutoff m : ℝ) + 4 * Real.sqrt m ≤ m := by
  have h1 : (10240:ℝ)^2 ≤ m := by exact_mod_cast hm
  have h2 : (10240:ℝ) ≤ Real.sqrt m := by
    rw [Real.le_sqrt (by norm_num) (by positivity)]
    exact h1
  have h3 : (margin m : ℝ) < 4 * Real.sqrt m + 1 :=
    Nat.ceil_lt_add_one (by positivity)
  have h4 : 2048 * (margin m : ℝ) ≤ m := by
    nlinarith [Real.sq_sqrt (Nat.cast_nonneg m : (0:ℝ) ≤ m)]
  have h5 : 2048 * margin m ≤ m := by exact_mod_cast h4
  have h6 : cutoff m + margin m = m := Nat.sub_add_cancel (by omega)
  refine ⟨h5, h6, ?_⟩
  have h7 : (cutoff m : ℝ) + (margin m : ℝ) = m := by exact_mod_cast h6
  exact (add_le_add_right (Nat.le_ceil (4 * Real.sqrt m)) _).trans h7.le

/-- Uniform in the precision from one bit up through floor(m/64). -/
theorem mixed (F : ℕ → ℤ) (hm : 10240^2 ≤ m) (hq : 1 ≤ q) (hq' : q ≤ m/64) :
    let A : Table m := Z F (cutoff m)
    let B : Table m := G F (cutoff m) q
    let R : Table m := E F (cutoff m) q
    16 * (rational A).rank ≤ 2^m ∧
      (∀ i j, H F i j = A i j + B i j + R i j ∧ (2:ℤ)^q ∣ B i j) ∧
      Layout.energy R ^ 32 ≤ (8:ℤ)^32 * ((2:ℤ)^m)^63 := by
  obtain ⟨hg, h, hr⟩ := margin_budget hm
  exact ⟨rank_budget F (by omega) hr, fun i j => ⟨fit _ _ _ _ _, divisible _ _ hq _ _⟩,
    energy_rate F hq (by omega) h hg⟩

end
end CollatzConjecture.ATGDigitRate

#print axioms CollatzConjecture.ATGDigitRate.rational_tilt
#print axioms CollatzConjecture.ATGDigitRate.tilt_step
#print axioms CollatzConjecture.ATGDigitRate.tilt_decay
#print axioms CollatzConjecture.ATGDigitRate.energy_rate
#print axioms CollatzConjecture.ATGDigitRate.margin_budget
#print axioms CollatzConjecture.ATGDigitRate.mixed
