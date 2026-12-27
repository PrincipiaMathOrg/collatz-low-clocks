import Collatz.Community.Ledger.CommonPeriodUniformCore

/- Common-period exponents, onset slice
   (lean-0553a9e978f4). Critic steer
   disclosed: a finite count is not a
   chain link; this is uniform onset
   arithmetic the r = 31 check feeds.
   Depth (a + 4) - b is strictly
   increasing in a and strictly
   decreasing in b (in range); candidate
   periods are monotone under divisibility
   in both exponents; the stated p_31
   numerator gives exact rational bounds
   46/1000 < 100681132/2^31 < 47/1000.
   NOT proved: descent.tsv replay maxima
   (max f_i = 17, max v2 = 41, max v3 =
   14), p_31 DP definition; explicit
   unproved inputs. -/

namespace CommonPeriodOnsetCore

/-- Depth strictly increases with `a`. -/
theorem depth_mono_a {a b : Nat}
    (h : b ≤ a + 4) :
    (a + 4) - b < (a + 1 + 4) - b := by omega

/-- Depth strictly decreases with `b`
    while positive. -/
theorem depth_anti_b {a b : Nat}
    (h : b + 1 ≤ a + 4) :
    (a + 4) - (b + 1) < (a + 4) - b := by omega

/-- Depth onset: depth is positive iff
    `b < a + 4`, zero iff `b = a + 4`
    (given `b <= a + 4`). -/
theorem depth_pos_iff {a b : Nat}
    (h : b ≤ a + 4) :
    0 < (a + 4) - b ↔ b < a + 4 := by omega

/-- Candidate period monotone in `a`
    under divisibility. -/
theorem period_dvd_mono_a (a b : Nat) :
    144 * 2 ^ a * 3 ^ b
      ∣ 144 * 2 ^ (a + 1) * 3 ^ b := by
  refine ⟨2, by rw [pow_succ]; ring⟩

/-- Candidate period monotone in `b`
    under divisibility. -/
theorem period_dvd_mono_b (a b : Nat) :
    144 * 2 ^ a * 3 ^ b
      ∣ 144 * 2 ^ a * 3 ^ (b + 1) := by
  refine ⟨3, by rw [pow_succ]; ring⟩

/-- Exact rational bounds for the stated
    p_31 value `100681132 / 2^31`. -/
theorem p31_bounds :
    (46 : Rat) / 1000
        < 100681132 / 2 ^ 31 ∧
      (100681132 : Rat) / 2 ^ 31
        < 47 / 1000 := by
  norm_num

/-- Onset at the stated maxima: a = 41,
    b = 14 gives depth 31, and any larger
    b at same a gives smaller depth. -/
theorem onset_41_14 :
    (41 + 4) - 14 = 31 ∧
      ∀ b : Nat, 14 < b → b ≤ 45 →
        (41 + 4) - b < 31 := by
  constructor
  · norm_num
  · intro b hb1 hb2
    omega

/-- Package with replay maxima explicit. -/
theorem package (replayMaxima : Prop)
    (hr : replayMaxima) :
    replayMaxima ∧ (41 + 4) - 14 = 31 ∧
      (46 : Rat) / 1000
        < 100681132 / 2 ^ 31 :=
  ⟨hr, by norm_num, p31_bounds.1⟩

end CommonPeriodOnsetCore
