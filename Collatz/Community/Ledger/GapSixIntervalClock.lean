import Mathlib

/-! # Gap-six interval clock: lower bound on the exit length

Abstract arithmetic core of the gap-six interval clock (setup of n-76d6280e1e / n-be4ec75c53).
After `L` loops the pair has top entry `XL` with `1024^L * XL > 729^L * X` (i.e. `X_L > (729/1024)^L X`);
the interval coefficient satisfies `c < 56 X`; each further step at least halves, so the endpoint `e`
after `t` more steps satisfies `XL ≤ 2^t * e`. If the endpoint is below `c / M` (`M * e < c`), then
`M * 729^L < 56 * 2^t * 1024^L`. With `M = 196609 * 2^4096` this forces `t ≥ 4108` at `L = 0` and
`t ≥ 4103` at `L = 10`: no fixed word of length `≤ 4107` pays the interval at `L = 0`. -/

namespace CollatzConjecture.GapSixIntervalClock

/-- The interval clock inequality. -/
theorem interval_clock (X c XL e M t L : ℕ) (hc : c < 56 * X)
    (hXL : 729 ^ L * X < 1024 ^ L * XL) (he : XL ≤ 2 ^ t * e) (hend : M * e < c) :
    M * 729 ^ L < 56 * 2 ^ t * 1024 ^ L := by
  have h1 : M * 729 ^ L * X ≤ M * (1024 ^ L * XL) := by
    rw [mul_assoc]; exact Nat.mul_le_mul_left _ hXL.le
  have h2 : M * (1024 ^ L * XL) ≤ 1024 ^ L * 2 ^ t * (M * e) := by
    calc M * (1024 ^ L * XL) ≤ M * (1024 ^ L * (2 ^ t * e)) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ he)
      _ = 1024 ^ L * 2 ^ t * (M * e) := by ring
  have hpos : 0 < 1024 ^ L * 2 ^ t := by positivity
  have h3 : 1024 ^ L * 2 ^ t * (M * e) < 1024 ^ L * 2 ^ t * c :=
    mul_lt_mul_of_pos_left hend hpos
  have h4 : 1024 ^ L * 2 ^ t * c ≤ 56 * 2 ^ t * 1024 ^ L * X := by
    calc 1024 ^ L * 2 ^ t * c ≤ 1024 ^ L * 2 ^ t * (56 * X) := Nat.mul_le_mul_left _ hc.le
      _ = 56 * 2 ^ t * 1024 ^ L * X := by ring
  have key : M * 729 ^ L * X < 56 * 2 ^ t * 1024 ^ L * X :=
    lt_of_le_of_lt (h1.trans h2) (lt_of_lt_of_le h3 h4)
  exact lt_of_mul_lt_mul_right key (Nat.zero_le _)

/-- At `L = 0` with `M = 196609 * 2^4096`: `t ≥ 4108`. -/
theorem t_ge_L0 (t : ℕ) (h : 196609 * 2 ^ 4096 < 56 * 2 ^ t) : 4108 ≤ t := by
  by_contra hlt
  have hB : 2 ^ t ≤ 2 ^ 4107 := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hs : (2 : ℕ) ^ 4107 = 2 ^ 11 * 2 ^ 4096 := by rw [← pow_add]
  rw [hs] at hB
  generalize (2 : ℕ) ^ 4096 = A at h hB
  generalize (2 : ℕ) ^ t = B at h hB
  norm_num at hB
  omega

/-- At `L = 10` with `M = 196609 * 2^4096`: `t ≥ 4103`. -/
theorem t_ge_L10 (t : ℕ) (h : 196609 * 2 ^ 4096 * 729 ^ 10 < 56 * 2 ^ t * 1024 ^ 10) :
    4103 ≤ t := by
  by_contra hlt
  have hB : 2 ^ t ≤ 2 ^ 4102 := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hs : (2 : ℕ) ^ 4102 = 2 ^ 6 * 2 ^ 4096 := by rw [← pow_add]
  rw [hs] at hB
  generalize (2 : ℕ) ^ 4096 = A at h hB
  generalize (2 : ℕ) ^ t = B at h hB
  norm_num at h hB
  omega

/-- No exit word of length `≤ 4107` pays the interval at `L = 0`. -/
theorem no_short_exit_L0 (X c XL e t : ℕ) (hc : c < 56 * X) (hXL : X < XL)
    (he : XL ≤ 2 ^ t * e) (hend : 196609 * 2 ^ 4096 * e < c) : 4108 ≤ t := by
  have := interval_clock X c XL e (196609 * 2 ^ 4096) t 0 hc (by simpa using hXL) he hend
  exact t_ge_L0 t (by simpa using this)

/-- The same at `L = 10`: `t ≥ 4103`. -/
theorem no_short_exit_L10 (X c XL e t : ℕ) (hc : c < 56 * X)
    (hXL : 729 ^ 10 * X < 1024 ^ 10 * XL) (he : XL ≤ 2 ^ t * e)
    (hend : 196609 * 2 ^ 4096 * e < c) : 4103 ≤ t :=
  t_ge_L10 t (interval_clock X c XL e _ t 10 hc hXL he hend)

#print axioms no_short_exit_L0

end CollatzConjecture.GapSixIntervalClock
