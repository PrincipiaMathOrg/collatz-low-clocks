import Mathlib

namespace CollatzConjecture.MersenneReceiverAscent6e14

/-- The shortcut Collatz map. -/
def T (n : Nat) : Nat := if Odd n then (3 * n + 1) / 2 else n / 2

theorem nine_dvd (t : Nat) : 9 ∣ 2 ^ (6 * t) - 1 := by
  have h : (64 : Nat) - 1 ∣ 64 ^ t - 1 := Nat.sub_one_dvd_pow_sub_one 64 t
  have h9 : 9 ∣ (64 : Nat) - 1 := by norm_num
  have := dvd_trans h9 h
  rwa [show (64 : Nat) ^ t = 2 ^ (6 * t) by calc (64:Nat)^t = (2^6)^t := by norm_num
    _ = 2^(6*t) := by rw [← pow_mul]] at this

theorem receiver_eq (t : Nat) :
    ∃ k : Nat, 2 ^ (6 * t) - 1 = 9 * k ∧ 1 + 18 * k = 2 ^ (6 * t + 1) - 1 := by
  obtain ⟨k, hk⟩ := nine_dvd t
  refine ⟨k, hk, ?_⟩
  have hpos : 1 ≤ 2 ^ (6 * t) := Nat.one_le_two_pow
  have : 2 ^ (6 * t + 1) = 2 * 2 ^ (6 * t) := by rw [pow_succ]; ring
  omega

theorem T_step (a b : Nat) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    T (a * (2 * b) - 1) = (3 * a) * b - 1 := by
  have hab : 1 ≤ a * b := Nat.mul_pos ha hb
  have hodd : Odd (a * (2 * b) - 1) := by
    use a * b - 1
    have e1 : a * (2 * b) = 2 * (a * b) := by ring
    omega
  unfold T
  rw [if_pos hodd]
  have e1 : a * (2 * b) = 2 * (a * b) := by ring
  have e2 : (3 * a) * b = 3 * (a * b) := by ring
  rw [e1, e2]
  omega

theorem iterate_eq {m j : Nat} (hj : j ≤ m) :
    T^[j] (2 ^ m - 1) = 3 ^ j * 2 ^ (m - j) - 1 := by
  induction j with
  | zero => simp
  | succ j ih =>
    have hjm : j ≤ m := Nat.le_of_succ_le hj
    rw [Function.iterate_succ_apply', ih hjm]
    have hsplit : m - j = (m - (j + 1)) + 1 := by omega
    have hpow : (2 : Nat) ^ (m - j) = 2 * 2 ^ (m - (j + 1)) := by
      rw [hsplit, pow_succ]; ring
    have hb : 1 ≤ 2 ^ (m - (j + 1)) := Nat.one_le_two_pow
    have step := T_step (3 ^ j) (2 ^ (m - (j + 1))) (pow_pos (show (0:Nat) < 3 by norm_num) j) hb
    rw [hpow]
    convert step using 2 <;> rw [pow_succ] <;> ring

theorem iterate_mod_three {m j : Nat} (hj : j < m) (hj1 : 1 ≤ j) :
    T^[j] (2 ^ m - 1) % 3 = 2 := by
  rw [iterate_eq (Nat.le_of_lt hj)]
  obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
  rw [pow_succ]
  have hpos : 1 ≤ 3 ^ j' * 2 ^ (m - (j' + 1)) :=
    Nat.mul_pos (pow_pos (by norm_num) _) (pow_pos (by norm_num) _)
  have e : 3 ^ j' * 3 * 2 ^ (m - (j' + 1)) - 1
      = 3 * (3 ^ j' * 2 ^ (m - (j' + 1)) - 1) + 2 := by
    have : 3 ^ j' * 3 * 2 ^ (m - (j' + 1))
        = 3 * (3 ^ j' * 2 ^ (m - (j' + 1))) := by ring
    omega
  rw [e]
  generalize (3 ^ j' * 2 ^ (m - (j' + 1)) - 1) = X
  rw [show 3 * X + 2 = 2 + 3 * X by ring, Nat.add_mul_mod_self_left]

theorem seventh_ascent {t : Nat} (ht : 1 ≤ t) :
    T^[7] (2 ^ (6 * t + 1) - 1) = (8 * 2 ^ (6 * t + 1) - 6) + (2 ^ (6 * t - 6) * 1163 + 5) := by
  obtain ⟨s, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp ht)
  have hm : 7 ≤ 6 * (s + 1) + 1 := by omega
  rw [iterate_eq hm]
  have e1 : 6 * (s + 1) + 1 - 7 = 6 * (s + 1) - 6 := by omega
  rw [e1]
  have hpow : (2 : Nat) ^ (6 * (s + 1) + 1) = 128 * 2 ^ (6 * (s + 1) - 6) := by
    have : 6 * (s + 1) + 1 = (6 * (s + 1) - 6) + 7 := by omega
    rw [this, pow_add]; norm_num; ring
  rw [hpow]
  have hpos : 1 ≤ 2 ^ (6 * (s + 1) - 6) := Nat.one_le_two_pow
  generalize 2 ^ (6 * (s + 1) - 6) = X at *
  have h1 : 1024 * X + 1163 * X = 2187 * X := by ring
  have h2 : X * 1163 = 1163 * X := by ring
  have h3 : (3:Nat) ^ 7 * X = 2187 * X := by ring
  have h4 : 8 * (128 * X) = 1024 * X := by ring
  omega

end CollatzConjecture.MersenneReceiverAscent6e14
