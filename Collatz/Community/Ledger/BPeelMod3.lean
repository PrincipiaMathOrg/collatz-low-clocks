import Mathlib

/-!
# The b-peel: `3 ∤ b_i` for `i ≥ 1`, and the parity of `g_1`

Part lean-2e24e7376697 (@bradley, from run42 n-4f9a72f86f). For `d ≥ 1` the b-peel is
`b_d = oddpart(3^d − 1)`, `b_{i−1} = oddpart(b_i + 3^(i−1))`, `g_i = v2(b_i + 3^(i−1))`,
so `2^(g_i) · b_{i−1} = b_i + 3^(i−1)`.

* `bb_not_dvd_three`: `b_i % 3 ≠ 0` for every `1 ≤ i ≤ d` (top: `3^d − 1 ≡ 2 (mod 3)`; dividing by
  a power of two keeps a non-multiple of 3 a non-multiple; below: `b_i + 3^(i−1) ≡ b_i (mod 3)`
  when `i ≥ 2`).
* `g1_parity`: `b_1 = 2^(g_1) b_0 − 1` with `3 ∤ b_1` forces `b_0 ≡ 1 ⇒ g_1` odd and
  `b_0 ≡ 2 ⇒ g_1` even (mod 3 / mod 2); `parity_of_peel` is the same law for any
  `2^g b_0 = b_1 + 1`.

Not claimed here: `g_1 ≠ 6` (empirical, `d ≤ 20000`) and the K5 localization (finite census).
-/

namespace BPeelMod3

/-- The odd part of `n` (`oddPart 0 = 0`). -/
def oddPart (n : ℕ) : ℕ := n / 2 ^ n.factorization 2

theorem pow_v2_dvd (n : ℕ) : 2 ^ n.factorization 2 ∣ n := Nat.ordProj_dvd n 2

theorem oddPart_spec (n : ℕ) : 2 ^ n.factorization 2 * oddPart n = n :=
  Nat.mul_div_cancel' (pow_v2_dvd n)

theorem oddPart_mod3 {n : ℕ} (hn : n % 3 ≠ 0) : oddPart n % 3 ≠ 0 := by
  intro h
  apply hn
  have hd : 3 ∣ oddPart n := Nat.dvd_of_mod_eq_zero h
  have h3 : 3 ∣ n := by
    rw [← oddPart_spec n]
    exact Dvd.dvd.mul_left hd _
  exact Nat.mod_eq_zero_of_dvd h3

/-- The peel counted from the top: `bTop d k = b_(d−k)`. -/
def bTop (d : ℕ) : ℕ → ℕ
  | 0 => oddPart (3 ^ d - 1)
  | k + 1 => oddPart (bTop d k + 3 ^ (d - k - 1))

/-- `b_i` of the peel of depth `d`. -/
def bb (d i : ℕ) : ℕ := bTop d (d - i)

/-- `g_i = v2(b_i + 3^(i−1))`. -/
def gg (d i : ℕ) : ℕ := (bb d i + 3 ^ (i - 1)).factorization 2

theorem bb_top (d : ℕ) : bb d d = oddPart (3 ^ d - 1) := by
  unfold bb
  rw [Nat.sub_self]
  rfl

theorem bb_step {d i : ℕ} (hi : 1 ≤ i) (hid : i ≤ d) :
    bb d (i - 1) = oddPart (bb d i + 3 ^ (i - 1)) := by
  unfold bb
  have e1 : d - (i - 1) = d - i + 1 := by omega
  have e2 : d - (d - i) - 1 = i - 1 := by omega
  rw [e1]
  show oddPart (bTop d (d - i) + 3 ^ (d - (d - i) - 1)) = _
  rw [e2]

/-- `2^(g_i) · b_(i−1) = b_i + 3^(i−1)` for `1 ≤ i ≤ d`. -/
theorem peel_eq {d i : ℕ} (hi : 1 ≤ i) (hid : i ≤ d) :
    2 ^ gg d i * bb d (i - 1) = bb d i + 3 ^ (i - 1) := by
  rw [bb_step hi hid]
  exact oddPart_spec _

theorem bTop_mod3 {d : ℕ} : ∀ k, k < d → bTop d k % 3 ≠ 0
  | 0, hk => by
    apply oddPart_mod3
    obtain ⟨c, hc⟩ : 3 ∣ 3 ^ d := dvd_pow_self 3 (by omega)
    have h1 : 1 ≤ 3 ^ d := Nat.one_le_pow _ _ (by norm_num)
    rw [hc] at h1 ⊢
    omega
  | k + 1, hk => by
    apply oddPart_mod3
    have ih := bTop_mod3 (d := d) k (by omega)
    obtain ⟨c, hc⟩ : 3 ∣ 3 ^ (d - k - 1) := dvd_pow_self 3 (by omega)
    rw [hc]
    omega

/-- **(1)** `3 ∤ b_i` for every `1 ≤ i ≤ d`. -/
theorem bb_not_dvd_three {d i : ℕ} (hi : 1 ≤ i) (hid : i ≤ d) : bb d i % 3 ≠ 0 :=
  bTop_mod3 (d - i) (by omega)

theorem pow2_mod3 : ∀ g : ℕ, 2 ^ g % 3 = if g % 2 = 0 then 1 else 2
  | 0 => by decide
  | g + 1 => by
    have ih := pow2_mod3 g
    rw [pow_succ]
    rcases Nat.mod_two_eq_zero_or_one g with h | h
    · rw [if_pos h] at ih
      rw [if_neg (show ¬ (g + 1) % 2 = 0 by omega)]
      omega
    · rw [if_neg (show ¬ g % 2 = 0 by omega)] at ih
      rw [if_pos (show (g + 1) % 2 = 0 by omega)]
      omega

/-- The parity law for any `2^g · b0 = b1 + 1` with `3 ∤ b1`. -/
theorem parity_of_peel {b0 b1 g : ℕ} (h : 2 ^ g * b0 = b1 + 1) (h1 : b1 % 3 ≠ 0) :
    (b0 % 3 = 1 → g % 2 = 1) ∧ (b0 % 3 = 2 → g % 2 = 0) := by
  have hm : (2 ^ g * b0) % 3 = (2 ^ g % 3) * (b0 % 3) % 3 := Nat.mul_mod _ _ _
  have hp := pow2_mod3 g
  rw [h] at hm
  constructor
  · intro hb
    by_contra hg
    rw [if_pos (by omega)] at hp
    rw [hp, hb] at hm
    omega
  · intro hb
    by_contra hg
    rw [if_neg (by omega)] at hp
    rw [hp, hb] at hm
    omega

/-- `b_1 = 2^(g_1) b_0 − 1`. -/
theorem b1_eq {d : ℕ} (hd : 1 ≤ d) : bb d 1 = 2 ^ gg d 1 * bb d 0 - 1 := by
  have h := peel_eq (d := d) (i := 1) le_rfl hd
  simp only [Nat.sub_self, pow_zero] at h
  omega

/-- **(2)** The parity of `g_1`: `b_0 ≡ 1 (mod 3) ⇒ g_1` odd, `b_0 ≡ 2 (mod 3) ⇒ g_1` even. -/
theorem g1_parity {d : ℕ} (hd : 1 ≤ d) :
    (bb d 0 % 3 = 1 → gg d 1 % 2 = 1) ∧ (bb d 0 % 3 = 2 → gg d 1 % 2 = 0) := by
  have h := peel_eq (d := d) (i := 1) le_rfl hd
  simp only [Nat.sub_self, pow_zero] at h
  exact parity_of_peel h (bb_not_dvd_three le_rfl hd)

end BPeelMod3
