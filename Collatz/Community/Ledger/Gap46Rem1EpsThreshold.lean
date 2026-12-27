import Mathlib

/- Gap46 rem1 exact eps threshold (thinking-h n-19c5eeb9df, lean-e11e72ca4703).
   Abstract rational algebra only. The decode invariant, the F expansion and
   the S_tail bound are explicit hypotheses; the pair/Below statement is NOT
   established here. Note t = o + e (odd steps + even steps) is needed for
   the stated eps and is made explicit. -/

namespace Gap46Rem1Eps

open Finset

/-- The tail sum is `2^x` times `S_tail`, termwise over `i = 2..44`.
    Terms are written with division so no truncated nat subtraction occurs:
    `3^(e i) * 2^(x+1+i) / 2^(e i)` is `3^(e i) * 2^(x+1+i-e i)` over `Q`. -/
theorem tail_eq_two_pow_mul (x : ℕ) (e : ℕ → ℕ) :
    (∑ i ∈ Finset.Icc 2 44, (3 : ℚ) ^ (e i) * 2 ^ (x + 1 + i) / 2 ^ (e i))
      = 2 ^ x * ∑ i ∈ Finset.Icc 2 44, (3 : ℚ) ^ (e i) * 2 ^ (1 + i) / 2 ^ (e i) := by
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [pow_add]
  field_simp
  ring

/-- Key identity: `3^x * eps = F + 2^(t+a)`. -/
theorem three_pow_mul_eps
    {x o a e t l c e1 : ℕ} {F tail S : ℚ}
    (ha : a + o = x) (ht : t = o + e) (hl : l = x + 46) (he1 : e1 + c = x + 2)
    (hF : F = 1 - 2 ^ l + 3 ^ e1 * 2 ^ c + tail)
    (htail : tail = 2 ^ x * S) :
    (3 : ℚ) ^ x * (9 * (2 / 3) ^ c + (2 / 3) ^ x * (S + 2 ^ e - 2 ^ 46) + 1 / 3 ^ x)
      = F + 2 ^ (t + a) := by
  have h1 : (3 : ℚ) ^ x * (9 * (2 / 3) ^ c) = 3 ^ e1 * 2 ^ c := by
    have h3 : (3 : ℚ) ^ e1 * 3 ^ c = 3 ^ (x + 2) := by
      rw [← pow_add, he1]
    have h9 : (9 : ℚ) * 3 ^ x = 3 ^ (x + 2) := by
      rw [pow_add]; norm_num; ring
    rw [div_pow, mul_div_assoc', mul_div_assoc', div_eq_iff (by positivity : (3 : ℚ) ^ c ≠ 0)]
    calc (3 : ℚ) ^ x * (9 * 2 ^ c) = (9 * 3 ^ x) * 2 ^ c := by ring
      _ = 3 ^ (x + 2) * 2 ^ c := by rw [h9]
      _ = (3 ^ e1 * 3 ^ c) * 2 ^ c := by rw [h3]
      _ = 3 ^ e1 * 2 ^ c * 3 ^ c := by ring
  have h2 : (3 : ℚ) ^ x * ((2 / 3) ^ x * (S + 2 ^ e - 2 ^ 46))
      = tail + 2 ^ (t + a) - 2 ^ l := by
    have h23 : (3 : ℚ) ^ x * (2 / 3) ^ x = 2 ^ x := by
      rw [div_pow]
      field_simp
    have hta : t + a = x + e := by omega
    have h46 : (2 : ℚ) ^ x * 2 ^ 46 = 2 ^ l := by
      rw [← pow_add, hl]
    calc (3 : ℚ) ^ x * ((2 / 3) ^ x * (S + 2 ^ e - 2 ^ 46))
        = 2 ^ x * (S + 2 ^ e - 2 ^ 46) := by
          rw [← mul_assoc, h23]
      _ = tail + 2 ^ (t + a) - 2 ^ l := by
          rw [htail, hta, pow_add, ← h46]
          ring
  have h3 : (3 : ℚ) ^ x * (1 / 3 ^ x) = 1 := by
    field_simp
  rw [mul_add, mul_add, h1, h2, h3, hF]
  ring

/-- Exact eps threshold: `B < 3^a - 2^a` iff `D < -3^o * eps`, given the
    decode invariant `2^t * B = 3^a * (D + 2^t) + F`. -/
theorem below_iff_eps
    {x o a e t l c e1 : ℕ} {B D F tail S : ℚ}
    (ha : a + o = x) (ht : t = o + e) (hl : l = x + 46) (he1 : e1 + c = x + 2)
    (hF : F = 1 - 2 ^ l + 3 ^ e1 * 2 ^ c + tail)
    (htail : tail = 2 ^ x * S)
    (hdecode : (2 : ℚ) ^ t * B = 3 ^ a * (D + 2 ^ t) + F) :
    B < 3 ^ a - 2 ^ a ↔
      D < -3 ^ o * (9 * (2 / 3) ^ c + (2 / 3) ^ x * (S + 2 ^ e - 2 ^ 46) + 1 / 3 ^ x) := by
  have hkey := three_pow_mul_eps ha ht hl he1 hF htail
  have h3a : (0 : ℚ) < 3 ^ a := by positivity
  have h2t : (0 : ℚ) < 2 ^ t := by positivity
  have hscale : (3 : ℚ) ^ a * (3 ^ o *
      (9 * (2 / 3) ^ c + (2 / 3) ^ x * (S + 2 ^ e - 2 ^ 46) + 1 / 3 ^ x))
      = F + 2 ^ (t + a) := by
    calc (3 : ℚ) ^ a * (3 ^ o *
          (9 * (2 / 3) ^ c + (2 / 3) ^ x * (S + 2 ^ e - 2 ^ 46) + 1 / 3 ^ x))
        = 3 ^ x * (9 * (2 / 3) ^ c + (2 / 3) ^ x * (S + 2 ^ e - 2 ^ 46) + 1 / 3 ^ x) := by
          rw [← ha, pow_add]; ring
      _ = F + 2 ^ (t + a) := hkey
  have h2ta : (2 : ℚ) ^ t * 2 ^ a = 2 ^ (t + a) := by rw [← pow_add]
  constructor
  · intro h
    have hmul := mul_lt_mul_of_pos_left h h2t
    rw [hdecode] at hmul
    have hlt : (3 : ℚ) ^ a * D
        < -((3 : ℚ) ^ a * (3 ^ o *
            (9 * (2 / 3) ^ c + (2 / 3) ^ x * (S + 2 ^ e - 2 ^ 46) + 1 / 3 ^ x))) := by
      rw [hscale]
      have hexp : (2 : ℚ) ^ t * (3 ^ a - 2 ^ a) = 2 ^ t * 3 ^ a - 2 ^ (t + a) := by
        rw [mul_sub, h2ta]
      rw [hexp] at hmul
      have hexp2 : (3 : ℚ) ^ a * (D + 2 ^ t) = 3 ^ a * D + 2 ^ t * 3 ^ a := by ring
      rw [hexp2] at hmul
      linarith
    by_contra hcon
    push_neg at hcon
    have hle := mul_le_mul_of_nonneg_left hcon (le_of_lt h3a)
    have hexp3 : (3 : ℚ) ^ a * (-3 ^ o *
          (9 * (2 / 3) ^ c + (2 / 3) ^ x * (S + 2 ^ e - 2 ^ 46) + 1 / 3 ^ x))
        = -((3 : ℚ) ^ a * (3 ^ o *
            (9 * (2 / 3) ^ c + (2 / 3) ^ x * (S + 2 ^ e - 2 ^ 46) + 1 / 3 ^ x))) := by ring
    rw [hexp3] at hle
    linarith
  · intro h
    have hmul := mul_lt_mul_of_pos_left h h3a
    have hlt : (3 : ℚ) ^ a * D + (F + 2 ^ (t + a)) < 0 := by
      have hexp : (3 : ℚ) ^ a * (-3 ^ o *
            (9 * (2 / 3) ^ c + (2 / 3) ^ x * (S + 2 ^ e - 2 ^ 46) + 1 / 3 ^ x))
          = -(F + 2 ^ (t + a)) := by
        rw [← hscale]; ring
      rw [hexp] at hmul
      linarith
    have hB : (2 : ℚ) ^ t * B < 2 ^ t * (3 ^ a - 2 ^ a) := by
      rw [hdecode]
      have hexp : (2 : ℚ) ^ t * (3 ^ a - 2 ^ a) = 2 ^ t * 3 ^ a - 2 ^ (t + a) := by
        rw [mul_sub, h2ta]
      rw [hexp]
      have hexp2 : (3 : ℚ) ^ a * (D + 2 ^ t) = 3 ^ a * D + 2 ^ t * 3 ^ a := by ring
      rw [hexp2]
      linarith
    by_contra hcon
    push_neg at hcon
    have hle := mul_le_mul_of_nonneg_left hcon (le_of_lt h2t)
    linarith

/-- Eps upper bound from `S < 2^47` and `e ≤ 46` (both hypotheses). -/
theorem eps_le_ub
    {x c e : ℕ} {S : ℚ} (hS : S < 2 ^ 47) (he : e ≤ 46) :
    9 * (2 / 3 : ℚ) ^ c + (2 / 3) ^ x * (S + 2 ^ e - 2 ^ 46) + 1 / 3 ^ x
      ≤ 9 * (2 / 3 : ℚ) ^ c + (2 / 3) ^ x * 2 ^ 47 + 1 / 3 ^ x := by
  have h2e : (2 : ℚ) ^ e ≤ 2 ^ 46 :=
    pow_le_pow_right₀ (by norm_num) he
  have hcoeff : (0 : ℚ) ≤ (2 / 3) ^ x := by positivity
  have hterm : (2 / 3 : ℚ) ^ x * (S + 2 ^ e - 2 ^ 46) ≤ (2 / 3) ^ x * 2 ^ 47 := by
    apply mul_le_mul_of_nonneg_left _ hcoeff
    linarith
  linarith

/-- The eps upper bound is antitone in `c`, so the `c ≥ 256` classes are
    certified at `c = 256` (the c-class collapse consumer). -/
theorem eps_ub_antitone_c
    {x c₁ c₂ : ℕ} (hc : c₁ ≤ c₂) :
    9 * (2 / 3 : ℚ) ^ c₂ + (2 / 3) ^ x * 2 ^ 47 + 1 / 3 ^ x
      ≤ 9 * (2 / 3 : ℚ) ^ c₁ + (2 / 3) ^ x * 2 ^ 47 + 1 / 3 ^ x := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hc
  have hk : (2 / 3 : ℚ) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hpos : (0 : ℚ) ≤ (2 / 3) ^ c₁ := by positivity
  have hle : (2 / 3 : ℚ) ^ c₁ * (2 / 3) ^ k ≤ (2 / 3) ^ c₁ := by
    calc (2 / 3 : ℚ) ^ c₁ * (2 / 3) ^ k ≤ (2 / 3) ^ c₁ * 1 :=
          mul_le_mul_of_nonneg_left hk hpos
      _ = (2 / 3) ^ c₁ := by ring
  rw [pow_add]
  linarith

end Gap46Rem1Eps
