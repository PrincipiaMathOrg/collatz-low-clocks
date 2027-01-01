import Collatz.Community.Ledger.CommonPeriodOnsetCore

/- Common-period exponents, chain slice
   (lean-0553a9e978f4). Critic steer
   disclosed: a finite count is not a
   chain link; this is uniform period
   arithmetic the r = 31 check feeds.
   Candidate period `144 * 2^a * 3^b`
   divides every larger-exponent period,
   is at least 144, and at the stated
   maxima a = 41, b = 14 equals
   `9 * 2^45 * 3^14`. Depth plus b
   recovers a + 4 in range.
   NOT proved: descent.tsv replay maxima,
   p_31 DP definition; explicit
   unproved inputs. -/

namespace CommonPeriodChainCore

/-- Period divides larger exponents. -/
theorem period_dvd_of_le {a b a' b' : Nat}
    (ha : a ≤ a') (hb : b ≤ b') :
    144 * 2 ^ a * 3 ^ b
      ∣ 144 * 2 ^ a' * 3 ^ b' := by
  refine ⟨2 ^ (a' - a) * 3 ^ (b' - b), ?_⟩
  have h2 : (2 : Nat) ^ a' = 2 ^ a * 2 ^ (a' - a) := by
    rw [← pow_add]
    congr 1
    omega
  have h3 : (3 : Nat) ^ b' = 3 ^ b * 3 ^ (b' - b) := by
    rw [← pow_add]
    congr 1
    omega
  rw [h2, h3]
  ring

/-- Period at least 144. -/
theorem period_ge (a b : Nat) :
    144 ≤ 144 * 2 ^ a * 3 ^ b := by
  have h2 : 1 ≤ (2 : Nat) ^ a :=
    Nat.one_le_pow a 2 (by norm_num)
  have h3 : 1 ≤ (3 : Nat) ^ b :=
    Nat.one_le_pow b 3 (by norm_num)
  calc 144 = 144 * 1 * 1 := by ring
    _ ≤ 144 * 2 ^ a * 3 ^ b := by
        apply Nat.mul_le_mul
        · exact Nat.mul_le_mul_left 144 h2
        · exact h3

/-- Period positive. -/
theorem period_pos (a b : Nat) :
    0 < 144 * 2 ^ a * 3 ^ b :=
  lt_of_lt_of_le (by norm_num) (period_ge a b)

/-- Depth plus b recovers a + 4 in range. -/
theorem depth_add_b {a b : Nat}
    (h : b ≤ a + 4) :
    ((a + 4) - b) + b = a + 4 := by omega

/-- Period at stated maxima a = 41,
    b = 14 in reduced form. -/
theorem period_41_14 :
    144 * 2 ^ 41 * 3 ^ 14
      = 9 * 2 ^ 45 * 3 ^ 14 := by
  have h : (144 : Nat) * 2 ^ 41 = 9 * 2 ^ 45 := by
    rw [show (45 : Nat) = 41 + 4 from rfl, pow_add]
    norm_num
  calc 144 * 2 ^ 41 * 3 ^ 14
      = (144 * 2 ^ 41) * 3 ^ 14 := by ring
    _ = (9 * 2 ^ 45) * 3 ^ 14 := by rw [h]
    _ = 9 * 2 ^ 45 * 3 ^ 14 := by ring

/-- Package with replay maxima explicit. -/
theorem package (replayMaxima : Prop)
    (hr : replayMaxima) :
    replayMaxima ∧
      144 * 2 ^ 41 * 3 ^ 14
        = 9 * 2 ^ 45 * 3 ^ 14 ∧
      144 ≤ 144 * 2 ^ 41 * 3 ^ 14 :=
  ⟨hr, period_41_14, period_ge 41 14⟩

end CommonPeriodChainCore
