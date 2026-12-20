import Collatz.Community.Ledger.TriplingForwardBandResidual

/-! # Window lemma for the upper arm `9B-1` (shadow of the `-17` cycle through `-55`)

`-55` lies on the negative `-17` cycle: one lap of 11 shortcut steps, 7 of them odd.
Over `ℕ`: `shortcutStep^[11] (2048*n - 55) = 2187*n - 55` for `n ≥ 1` (`lap`), hence
`shortcutStep^[11k] (2048^k*n - 55) = 2187^k*n - 55` (`laps`). Since `9B-1 = 9(B+6) - 55`,
if `B + 6 = 2^(11k) * m` then `shortcutStep^[11k] (9B-1) = 9*3^(7k)*m - 55` (`window_exact`).
Window bound: if moreover `B % 144 = 10`, every iterate `i ≤ 11k` lies in `(2B, B^2]`
(`window_bounds`), so in particular no wallet (`B < 196609 * x`) and no `B^2` excursion.
This is the Excursion half of `BandCycleDichotomy` excluded inside the window for every
`B ≡ 10 (mod 144)`; part m-f3191c395625 (−8 family upper arm). -/

namespace CollatzConjecture.UpperArmWindow
open CollatzConjecture Function

theorem sc_mod (n : ℕ) : shortcutStep n = if n % 2 = 0 then n / 2 else (3 * n + 1) / 2 := by
  unfold shortcutStep
  simp only [Nat.even_iff]

/-- The eleven intra-lap values of `2048*X - 55`. -/
def lapVal (X : ℕ) : ℕ → ℕ
  | 0 => 2048*X - 55
  | 1 => 3072*X - 82
  | 2 => 1536*X - 41
  | 3 => 2304*X - 61
  | 4 => 3456*X - 91
  | 5 => 5184*X - 136
  | 6 => 2592*X - 68
  | 7 => 1296*X - 34
  | 8 => 648*X - 17
  | 9 => 972*X - 25
  | 10 => 1458*X - 37
  | _ => 2187*X - 55

theorem lv0 (X : ℕ) : lapVal X 0 = 2048*X - 55 := rfl
theorem lv1 (X : ℕ) : lapVal X 1 = 3072*X - 82 := rfl
theorem lv2 (X : ℕ) : lapVal X 2 = 1536*X - 41 := rfl
theorem lv3 (X : ℕ) : lapVal X 3 = 2304*X - 61 := rfl
theorem lv4 (X : ℕ) : lapVal X 4 = 3456*X - 91 := rfl
theorem lv5 (X : ℕ) : lapVal X 5 = 5184*X - 136 := rfl
theorem lv6 (X : ℕ) : lapVal X 6 = 2592*X - 68 := rfl
theorem lv7 (X : ℕ) : lapVal X 7 = 1296*X - 34 := rfl
theorem lv8 (X : ℕ) : lapVal X 8 = 648*X - 17 := rfl
theorem lv9 (X : ℕ) : lapVal X 9 = 972*X - 25 := rfl
theorem lv10 (X : ℕ) : lapVal X 10 = 1458*X - 37 := rfl
theorem lv11 (X : ℕ) : lapVal X 11 = 2187*X - 55 := rfl

theorem lapVal_step (X r : ℕ) (hX : 1 ≤ X) (hr : r < 11) :
    shortcutStep (lapVal X r) = lapVal X (r+1) := by
  interval_cases r <;> simp only [Nat.reduceAdd, lv0, lv1, lv2, lv3, lv4, lv5, lv6, lv7, lv8, lv9, lv10, lv11] <;> rw [sc_mod] <;> split <;> omega

theorem lapVal_iter (X r : ℕ) (hX : 1 ≤ X) (hr : r ≤ 11) :
    shortcutStep^[r] (2048*X - 55) = lapVal X r := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [Function.iterate_succ_apply', ih (by omega), lapVal_step X r hX (by omega)]

/-- One lap: the `-55` word, exact over `ℕ`. -/
theorem lap (n : ℕ) (hn : 1 ≤ n) : shortcutStep^[11] (2048*n - 55) = 2187*n - 55 :=
  lapVal_iter n 11 hn le_rfl

/-- `k` laps. -/
theorem laps (k n : ℕ) (hn : 1 ≤ n) :
    shortcutStep^[11*k] (2048^k*n - 55) = 2187^k*n - 55 := by
  induction k generalizing n with
  | zero => simp
  | succ k ih =>
    have e : 11*(k+1) = 11*k + 11 := by ring
    rw [e, Function.iterate_add_apply]
    have e2 : 2048^(k+1)*n = 2048*(2048^k*n) := by ring
    have hpos : 1 ≤ 2048^k*n := Nat.one_le_iff_ne_zero.mpr (by positivity)
    rw [e2, lap _ hpos]
    have e3 : 2187*(2048^k*n) = 2048^k*(2187*n) := by ring
    rw [e3, ih _ (by omega)]
    congr 1
    ring

/-- (A) Exact window closed form for the upper arm. -/
theorem window_exact (B k m : ℕ) (hm : B + 6 = 2^(11*k) * m) :
    shortcutStep^[11*k] (9*B - 1) = 9*3^(7*k)*m - 55 := by
  have hm1 : 1 ≤ m := by
    rcases Nat.eq_zero_or_pos m with h | h
    · rw [h] at hm; omega
    · exact h
  have e1 : 9*B - 1 = 2048^k*(9*m) - 55 := by
    have : (2:ℕ)^(11*k) = 2048^k := by rw [pow_mul]; norm_num
    rw [this] at hm
    have : 2048^k*(9*m) = 9*(B+6) := by rw [hm]; ring
    omega
  rw [e1, laps k _ (by omega)]
  have : (2187:ℕ)^k*(9*m) = 9*3^(7*k)*m := by
    rw [pow_mul]; norm_num; ring
  rw [this]

/-- The `j`-th lap start inside the window. -/
theorem lap_start (k j n : ℕ) (hn : 1 ≤ n) (hj : j < k) :
    shortcutStep^[11*j] (2048^k*n - 55) = 2048*(2187^j*2048^(k-j-1)*n) - 55 := by
  have e : 2048^k*n = 2048^j*(2048^(k-j)*n) := by
    rw [← mul_assoc, ← pow_add]; congr 2; omega
  have hpos : 1 ≤ 2048^(k-j)*n := Nat.one_le_iff_ne_zero.mpr (by positivity)
  rw [e, laps j _ hpos]
  congr 1
  have e2 : 2048^(k-j) = 2048*2048^(k-j-1) := by
    rw [← pow_succ']; congr 1; omega
  rw [e2]; ring

/-- (B) Window bounds: every iterate in the first `11k` steps of `9B-1` lies in `(2B, B^2]`. -/
theorem window_bounds (B k m : ℕ) (hB : B % 144 = 10) (hm : B + 6 = 2^(11*k) * m) :
    ∀ i ≤ 11*k, 2*B < shortcutStep^[i] (9*B - 1) ∧ shortcutStep^[i] (9*B - 1) ≤ B^2 := by
  intro i hi
  have hm1 : 1 ≤ m := by
    rcases Nat.eq_zero_or_pos m with h | h
    · rw [h] at hm; omega
    · exact h
  rcases Nat.eq_zero_or_pos i with hi0 | hipos
  · subst hi0
    simp only [Function.iterate_zero, id]
    have hB10 : 10 ≤ B := by omega
    have h9 : 9*B ≤ B^2 := by nlinarith
    constructor
    · omega
    · omega
  have p2 : (2:ℕ)^(11*k) = 2048^k := by rw [pow_mul]; norm_num
  rw [p2] at hm
  have e1 : 9*B - 1 = 2048^k*(9*m) - 55 := by
    have : 2048^k*(9*m) = 9*(B+6) := by rw [hm]; ring
    omega
  rw [e1]
  obtain ⟨j, r, hr1, hr, rfl⟩ : ∃ j r, 1 ≤ r ∧ r ≤ 11 ∧ i = 11*j + r :=
    ⟨(i-1)/11, (i-1)%11 + 1, by omega, by omega, by omega⟩
  have hj : j < k := by omega
  rw [Nat.add_comm, Function.iterate_add_apply, lap_start k j _ (by omega) hj]
  set X := 2187^j*2048^(k-j-1)*(9*m) with hX
  have hX1 : 1 ≤ X := Nat.one_le_iff_ne_zero.mpr (by positivity)
  rw [lapVal_iter X r hX1 hr]
  have h2 : 2048*X = 2187^j*2048^(k-j)*(9*m) := by
    have : 2048^(k-j) = 2048*2048^(k-j-1) := by rw [← pow_succ']; congr 1; omega
    rw [hX, this]; ring
  have hsplit : 2048^k = 2048^j*2048^(k-j) := by rw [← pow_add]; congr 1; omega
  have lowX : 9*(B+6) ≤ 2048*X := by
    have h1 : 2048^j ≤ 2187^j := Nat.pow_le_pow_left (by norm_num) j
    have h3 : 9*(B+6) = 2048^j*2048^(k-j)*(9*m) := by rw [hm, hsplit]; ring
    rw [h2, h3]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h1)
  have s2 : (2^k)^2 ≤ B + 6 := by
    have h4 : (2^k)^2 = 4^k := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
    rw [h4, hm]
    exact (Nat.pow_le_pow_left (by norm_num) k).trans (Nat.le_mul_of_pos_right _ hm1)
  have highX : 2048*X ≤ 9*(B+6)*2^k := by
    have h1 : 2187^j ≤ 2048^j*2^j := by
      rw [← mul_pow]; exact Nat.pow_le_pow_left (by norm_num) j
    have h1' : 2^j ≤ 2^k := Nat.pow_le_pow_right (by norm_num) hj.le
    have h3 : 9*(B+6)*2^k = 2048^j*2^k*2048^(k-j)*(9*m) := by rw [hm, hsplit]; ring
    rw [h2, h3]
    apply Nat.mul_le_mul_right; apply Nat.mul_le_mul_right
    exact h1.trans (Nat.mul_le_mul_left _ h1')
  have bigB : 4090 ≤ B := by
    have : 2048 ∣ B + 6 := by
      rw [hm]; exact Dvd.dvd.mul_right (dvd_pow_self 2048 (by omega)) m
    omega
  have sB : 729*2^k ≤ 16*B := by
    by_contra hc0
    have hc : 16*B < 729*2^k := not_le.mp hc0
    have h5 : (16*B)^2 < (729*2^k)^2 := Nat.pow_lt_pow_left hc (by norm_num)
    have h6 : 531441*(B+6) < 256*B^2 := by nlinarith
    have h7 : (729*2^k)^2 = 531441*(2^k)^2 := by ring
    have h8 : (16*B)^2 = 256*B^2 := by ring
    rw [h7, h8] at h5
    linarith
  have top : 5184*X ≤ B^2 := by
    have : 32*(5184*X) ≤ 32*B^2 := by
      have h4 : 32*(5184*X) = 81*(2048*X) := by ring
      rw [h4]
      calc 81*(2048*X) ≤ 81*(9*(B+6)*2^k) := Nat.mul_le_mul_left _ highX
        _ = (729*2^k)*(B+6) := by ring
        _ ≤ (16*B)*(2*B) := Nat.mul_le_mul sB (by omega)
        _ = 32*B^2 := by ring
    omega
  interval_cases r <;> simp only [lv1, lv2, lv3, lv4, lv5, lv6, lv7, lv8, lv9, lv10, lv11] <;> constructor <;> omega

/-- (B') The window in the wallet/band form of `BandCycleDichotomy`. -/
theorem window_no_wallet_no_excursion (B k m : ℕ) (hB : B % 144 = 10)
    (hm : B + 6 = 2^(11*k) * m) :
    ∀ i ≤ 11*k, B < 196609 * shortcutStep^[i] (9*B - 1) ∧ shortcutStep^[i] (9*B - 1) ≤ B^2 := by
  intro i hi
  obtain ⟨h1, h2⟩ := window_bounds B k m hB hm i hi
  exact ⟨by omega, h2⟩

end CollatzConjecture.UpperArmWindow
