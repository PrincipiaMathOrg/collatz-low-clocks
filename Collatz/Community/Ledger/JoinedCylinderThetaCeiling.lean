import Mathlib

/-! JoinedCylinderThetaCeiling (lean-g, 2026-12-18).

Abstract-conditional assembly stage for lean-0105644e2c0d
(joined-cylinder ceiling). Consumer: the BoundedGaps mechanism
ceiling on that part.

Established here, sorry-free:
* numeric core: for k >= 2,
  32 * 3^k <= 9 * 2^(2 * 3^(k-1) - 1), i.e.
  32/9 <= 2^(2 * 3^(k-1) - 1) / 3^k in ℚ, with equality at k = 2;
* phase-floor algebra: if C >= 2^f * 2^(ord-1) / 3^k with
  ord = 2 * 3^(k-1), theta >= 1 / 2^f, and theta, C >= 0, then
  theta * C >= 32/9.

Explicit hypotheses only: the embedding of an actual joined
cylinder (k >= 2 at actual cylinders, the phase floor for the
actual C_cyl, and the theta bound at actual parameters) is NOT
established here and remains open on lean-0105644e2c0d. -/

namespace CollatzConjecture.JoinedCylinderThetaCeiling

/-- Numeric core of the joined-cylinder ceiling, integer form. -/
theorem numeric_core {k : ℕ} (hk : 2 ≤ k) :
    32 * 3 ^ k ≤ 9 * 2 ^ (2 * 3 ^ (k - 1) - 1) := by
  induction k, hk using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    have hk1 : 1 ≤ k := by omega
    have h3k : 3 ^ k = 3 * 3 ^ (k - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel hk1]
      rw [pow_succ]
      ring
    have hexp : 2 * 3 ^ k - 1
        = (2 * 3 ^ (k - 1) - 1) + 4 * 3 ^ (k - 1) := by
      rw [h3k]
      have hpos : 1 ≤ 3 ^ (k - 1) := Nat.one_le_pow _ _ (by norm_num)
      omega
    have hfactor : 3 ≤ 2 ^ (4 * 3 ^ (k - 1)) := by
      have hpos : 1 ≤ 3 ^ (k - 1) := Nat.one_le_pow _ _ (by norm_num)
      calc (3 : ℕ) ≤ 2 ^ 4 := by norm_num
        _ ≤ 2 ^ (4 * 3 ^ (k - 1)) :=
          Nat.pow_le_pow_right (by norm_num) (by omega)
    have hstep : 9 * 2 ^ (2 * 3 ^ (k - 1) - 1) * 3
        ≤ 9 * 2 ^ (2 * 3 ^ k - 1) := by
      rw [hexp, pow_add]
      have := Nat.mul_le_mul_left (9 * 2 ^ (2 * 3 ^ (k - 1) - 1)) hfactor
      calc 9 * 2 ^ (2 * 3 ^ (k - 1) - 1) * 3
          ≤ 9 * 2 ^ (2 * 3 ^ (k - 1) - 1) * 2 ^ (4 * 3 ^ (k - 1)) := this
        _ = 9 * (2 ^ (2 * 3 ^ (k - 1) - 1) * 2 ^ (4 * 3 ^ (k - 1))) := by
          ring
    calc 32 * 3 ^ (k + 1) = (32 * 3 ^ k) * 3 := by rw [pow_succ]; ring
      _ ≤ (9 * 2 ^ (2 * 3 ^ (k - 1) - 1)) * 3 :=
        Nat.mul_le_mul_right 3 ih
      _ = 9 * 2 ^ (2 * 3 ^ (k - 1) - 1) * 3 := by ring
      _ ≤ 9 * 2 ^ (2 * 3 ^ k - 1) := hstep
      _ = 9 * 2 ^ (2 * 3 ^ (k + 1 - 1) - 1) := by
        rw [Nat.add_sub_cancel]

/-- Numeric core in ℚ: 32/9 <= 2^(2*3^(k-1)-1) / 3^k for k >= 2. -/
theorem numeric_core_rat {k : ℕ} (hk : 2 ≤ k) :
    (32 : ℚ) / 9 ≤ (2 : ℚ) ^ (2 * 3 ^ (k - 1) - 1) / (3 : ℚ) ^ k := by
  have h := numeric_core hk
  have h3 : (0 : ℚ) < 3 ^ k := by positivity
  have hcast : (32 : ℚ) * 3 ^ k ≤ 9 * 2 ^ (2 * 3 ^ (k - 1) - 1) := by
    exact_mod_cast h
  rw [le_div_iff₀ h3]
  linarith [hcast]

/-- Phase-floor algebra: explicit hypotheses give theta * C >= 32/9. -/
theorem theta_mul_C_ge {k f : ℕ} (hk : 2 ≤ k) {theta C : ℚ}
    (htheta : 0 ≤ theta) (hC : 0 ≤ C)
    (htheta_ge : 1 / (2 : ℚ) ^ f ≤ theta)
    (hphase : ((2 : ℚ) ^ f * (2 : ℚ) ^ (2 * 3 ^ (k - 1) - 1)) / (3 : ℚ) ^ k ≤ C) :
    (32 : ℚ) / 9 ≤ theta * C := by
  have h2f : (0 : ℚ) < (2 : ℚ) ^ f := by positivity
  have h3 : (0 : ℚ) < (3 : ℚ) ^ k := by positivity
  have htheta_pos : 0 < theta :=
    lt_of_lt_of_le (by positivity : (0 : ℚ) < 1 / (2 : ℚ) ^ f) htheta_ge
  have hmul : (1 / (2 : ℚ) ^ f)
        * (((2 : ℚ) ^ f * (2 : ℚ) ^ (2 * 3 ^ (k - 1) - 1)) / (3 : ℚ) ^ k)
      ≤ theta * C :=
    mul_le_mul htheta_ge hphase (by positivity) htheta
  have hsimp : (1 / (2 : ℚ) ^ f)
        * (((2 : ℚ) ^ f * (2 : ℚ) ^ (2 * 3 ^ (k - 1) - 1)) / (3 : ℚ) ^ k)
      = (2 : ℚ) ^ (2 * 3 ^ (k - 1) - 1) / (3 : ℚ) ^ k := by
    rw [mul_div_assoc, ← mul_assoc,
      one_div_mul_cancel (ne_of_gt h2f), one_mul]
  rw [hsimp] at hmul
  exact le_trans (numeric_core_rat hk) hmul

end CollatzConjecture.JoinedCylinderThetaCeiling
