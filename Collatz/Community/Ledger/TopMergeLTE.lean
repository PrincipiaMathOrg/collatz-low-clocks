import Mathlib
import Collatz.Community.Ledger.TopMergeTower

/-!
[lean-h] TopMergeLTE (TopMergeTower landed e2ac0ef7):
exact LTE exponent for even d. If d = 2^(u+1) * w with w odd, then
3^d - 1 = 2^(u+3) * bd with bd odd, i.e. s = v2(d) + 2.
Base: w odd gives 3^w - 1 = 2 * odd and 3^w + 1 = 4 * odd, product
8 * odd. Step: doubling m with 3^m - 1 = 2^s * bd, bd odd, s ≥ 3,
gives 3^(2m) - 1 = 2^(s+1) * (bd * odd) since 3^m + 1 = 2 * odd.
mu/Gamma NOT Lean-established.
-/

namespace CollatzConjecture.TopMergeLTE

/-- Odd exponent base factors. -/
theorem odd_pow_factors {k : ℕ} :
    ∃ a b : ℕ, Odd a ∧ Odd b ∧
      3 ^ (2 * k + 1) - 1 = 2 * a ∧ 3 ^ (2 * k + 1) + 1 = 4 * b := by
  have h9 : ∃ t : ℕ, 9 ^ k = 1 + 8 * t := by
    induction k with
    | zero => exact ⟨0, by norm_num⟩
    | succ k ih =>
      obtain ⟨t, ht⟩ := ih
      refine ⟨9 * t + 1, ?_⟩
      rw [pow_succ, ht]; ring
  obtain ⟨t, ht⟩ := h9
  have hpow : 3 ^ (2 * k + 1) = 3 * 9 ^ k := by
    rw [pow_succ', pow_mul]
    norm_num
  refine ⟨1 + 12 * t, 1 + 6 * t, ⟨6 * t, by ring⟩, ⟨3 * t, by ring⟩, ?_, ?_⟩ <;>
    rw [hpow, ht] <;> omega

/-- Doubling step. -/
theorem doubling_step {m s bd : ℕ} (hs : 3 ≤ s) (hodd : Odd bd)
    (h : 3 ^ m - 1 = 2 ^ s * bd) :
    ∃ bd' : ℕ, Odd bd' ∧ 3 ^ (2 * m) - 1 = 2 ^ (s + 1) * bd' := by
  have hge : 1 ≤ 3 ^ m := Nat.one_le_pow _ _ (by norm_num)
  have hplus : ∃ c : ℕ, Odd c ∧ 3 ^ m + 1 = 2 * c := by
    refine ⟨2 ^ (s - 1) * bd + 1, ?_, ?_⟩
    · have h2 : 2 ^ (s - 1) = 2 * 2 ^ (s - 2) := by
        conv_lhs => rw [show s - 1 = (s - 2) + 1 by omega]
        rw [pow_succ']
      have : Even (2 ^ (s - 1) * bd) := ⟨2 ^ (s - 2) * bd, by rw [h2]; ring⟩
      exact this.add_one
    · have h2s : 2 ^ s = 2 * 2 ^ (s - 1) := by
        conv_lhs => rw [show s = (s - 1) + 1 by omega]
        rw [pow_succ']
      have hm : 3 ^ m = 2 ^ s * bd + 1 := by omega
      rw [hm, h2s]; ring
  obtain ⟨c, hcodd, hc⟩ := hplus
  refine ⟨bd * c, hodd.mul hcodd, ?_⟩
  have hfact : 3 ^ (2 * m) - 1 = (3 ^ m - 1) * (3 ^ m + 1) := by
    rw [pow_mul', pow_two]
    obtain ⟨y, hy⟩ : ∃ y, 3 ^ m = y + 1 := ⟨3 ^ m - 1, by omega⟩
    rw [hy, show y + 1 - 1 = y by omega]
    have hsq : (y + 1) * (y + 1) = y * (y + 1 + 1) + 1 := by ring
    omega
  rw [hfact, h, hc, pow_succ]
  ring

/-- Exact LTE: d = 2^(u+1) * w, w odd, gives exponent u + 3. -/
theorem exact_lte : ∀ u w : ℕ, Odd w →
    ∃ bd : ℕ, Odd bd ∧ 3 ^ (2 ^ (u + 1) * w) - 1 = 2 ^ (u + 3) * bd := by
  intro u
  induction u with
  | zero =>
    intro w hw
    obtain ⟨k, hk⟩ := hw
    -- w = 2k+1, d = 2w
    obtain ⟨a, b, ha, hb, hminus, hplus⟩ := odd_pow_factors (k := k)
    refine ⟨a * b, ha.mul hb, ?_⟩
    have hd : 2 ^ (0 + 1) * w = 2 * (2 * k + 1) := by rw [hk]; ring
    rw [hd]
    have hfact : 3 ^ (2 * (2 * k + 1)) - 1
        = (3 ^ (2 * k + 1) - 1) * (3 ^ (2 * k + 1) + 1) := by
      rw [pow_mul', pow_two]
      obtain ⟨y, hy⟩ : ∃ y, 3 ^ (2 * k + 1) = y + 1 :=
        ⟨3 ^ (2 * k + 1) - 1, by
          have h1 : 1 ≤ 3 ^ (2 * k + 1) := Nat.one_le_pow _ _ (by norm_num)
          omega⟩
      rw [hy, show y + 1 - 1 = y by omega]
      have hsq : (y + 1) * (y + 1) = y * (y + 1 + 1) + 1 := by ring
      omega
    rw [hfact, hminus, hplus]
    ring
  | succ u ih =>
    intro w hw
    obtain ⟨bd, hodd, h⟩ := ih w hw
    have hd : 2 ^ (u + 1 + 1) * w = 2 * (2 ^ (u + 1) * w) := by
      rw [pow_succ]; ring
    rw [hd]
    obtain ⟨bd', hodd', h'⟩ :=
      doubling_step (m := 2 ^ (u + 1) * w) (s := u + 3) (by omega) hodd h
    exact ⟨bd', hodd', by convert h' using 2⟩

end CollatzConjecture.TopMergeLTE
