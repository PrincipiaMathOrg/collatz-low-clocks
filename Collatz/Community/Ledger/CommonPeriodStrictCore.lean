import Collatz.Community.Ledger.CommonPeriodChainCore

/- Common-period exponents, strict slice
   (lean-0553a9e978f4). Critic steer
   disclosed: a finite count is not a
   chain link; uniform period arithmetic
   the r = 31 check feeds. Candidate
   period strictly increases in each
   exponent; depth lies in range; the
   stated p_31 numerator lies between
   2^26 and 2^27.
   NOT proved: descent.tsv replay maxima,
   p_31 DP definition; explicit inputs. -/

namespace CommonPeriodStrictCore

/-- Period strictly increases in a. -/
theorem period_strict_a (a b : Nat) :
    144 * 2 ^ a * 3 ^ b
      < 144 * 2 ^ (a + 1) * 3 ^ b := by
  rw [pow_succ]
  have hpos : 0 < 144 * 2 ^ a * 3 ^ b :=
    CommonPeriodChainCore.period_pos a b
  have heq : 144 * (2 ^ a * 2) * 3 ^ b
      = 2 * (144 * 2 ^ a * 3 ^ b) := by ring
  omega

/-- Period strictly increases in b. -/
theorem period_strict_b (a b : Nat) :
    144 * 2 ^ a * 3 ^ b
      < 144 * 2 ^ a * 3 ^ (b + 1) := by
  rw [pow_succ]
  have hpos : 0 < 144 * 2 ^ a * 3 ^ b :=
    CommonPeriodChainCore.period_pos a b
  have heq : 144 * 2 ^ a * (3 ^ b * 3)
      = 3 * (144 * 2 ^ a * 3 ^ b) := by ring
  omega

/-- Period monotone in both exponents. -/
theorem period_mono {a b a' b' : Nat}
    (ha : a ≤ a') (hb : b ≤ b') :
    144 * 2 ^ a * 3 ^ b
      ≤ 144 * 2 ^ a' * 3 ^ b' := by
  obtain ⟨t, ht⟩ :=
    CommonPeriodChainCore.period_dvd_of_le ha hb
  rw [ht]
  by_cases ht0 : t = 0
  · subst ht0
    simp at ht
  · calc 144 * 2 ^ a * 3 ^ b
        = (144 * 2 ^ a * 3 ^ b) * 1 := by ring
      _ ≤ (144 * 2 ^ a * 3 ^ b) * t :=
          Nat.mul_le_mul_left _ (by omega)

/-- Depth range in range. -/
theorem depth_range {a b : Nat}
    (h : b ≤ a + 4) :
    (a + 4) - b ≤ a + 4 ∧
      b + ((a + 4) - b) = a + 4 := by
  constructor <;> omega

/-- p_31 numerator dyadic bounds. -/
theorem p31_numerator_bounds :
    2 ^ 26 < 100681132 ∧
      100681132 < 2 ^ 27 := by
  norm_num

/-- Package with replay maxima explicit. -/
theorem package (replayMaxima : Prop)
    (hr : replayMaxima) :
    replayMaxima ∧
      2 ^ 26 < 100681132 ∧
      100681132 < 2 ^ 27 :=
  ⟨hr, p31_numerator_bounds.1,
    p31_numerator_bounds.2⟩

end CommonPeriodStrictCore
