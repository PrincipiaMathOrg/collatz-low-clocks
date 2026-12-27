import Mathlib

/-! Q-table and dead-trap classification (lean-e8f2ea92bfb9;
source note n-f21a7869c7, stage setup as in VMetricDominance).

With `e = 3^r * u`, `V = 2^r * u`, the three stage outputs have
3-adic exponents `q(0,1) = v3(2V-1)`, `q(0,3) = v3(8V-7)` and,
for `r ≥ 1`, `q(1,4) = v3(8V-5)`, where `q = r' - s`.  Those
identifications are recorded below from explicit stage-exponent
hypotheses; the classification consequences (alive/dead values,
the alive `(1,4)` eleven-fold bound, and the `r = 0` dead trap)
are proved unconditionally from `V % 3`.  Below / excursion cap
are NOT claimed. -/

namespace QTableTrap

/-- `q(0,1)`, the 3-adic exponent of the `(0,1)` stage output. -/
noncomputable def q01 (V : ℕ) : ℕ := multiplicity 3 (2 * V - 1)

/-- `q(0,3)`, the 3-adic exponent of the `(0,3)` stage output. -/
noncomputable def q03 (V : ℕ) : ℕ := multiplicity 3 (8 * V - 7)

/-- `q(1,4)`, the 3-adic exponent of the `(1,4)` stage output. -/
noncomputable def q14 (V : ℕ) : ℕ := multiplicity 3 (8 * V - 5)

/-- Stage-exponent identification: if the `(0,1)` output exponent
is `r' = 0 + v3(2V-1)` then `q = r' - 0 = q01 V`, and likewise for
`(0,3)`; if `r ≥ 1` and the `(1,4)` output exponent is
`r' = 1 + v3(8V-5)` then `q = r' - 1 = q14 V`. -/
theorem q_table {V r r01 r03 r14 : ℕ} (_hr : 1 ≤ r)
    (h01 : r01 = 0 + multiplicity 3 (2 * V - 1))
    (h03 : r03 = 0 + multiplicity 3 (8 * V - 7))
    (h14 : r14 = 1 + multiplicity 3 (8 * V - 5)) :
    r01 - 0 = q01 V ∧ r03 - 0 = q03 V ∧ r14 - 1 = q14 V := by
  refine ⟨?_, ?_, ?_⟩ <;> simp [q01, q03, q14, h01, h03, h14]

/-- Alive case `V % 3 = 2`: `q(1,4) = 0`, while `q(0,1) ≥ 1` and
`q(0,3) ≥ 1`. -/
theorem alive_q {V : ℕ} (hV : V % 3 = 2) :
    q14 V = 0 ∧ 1 ≤ q01 V ∧ 1 ≤ q03 V := by
  simp only [q01, q03, q14]
  have h14 : ¬ 3 ∣ 8 * V - 5 := by omega
  have h01 : 3 ∣ 2 * V - 1 := by omega
  have h03 : 3 ∣ 8 * V - 7 := by omega
  refine ⟨multiplicity_eq_zero_of_not_dvd h14, ?_, ?_⟩
  · exact Nat.one_le_iff_ne_zero.mpr
      (fun h => by
        have := (Nat.multiplicity_eq_zero_iff (p := 3)).mp h
        rcases this with h1 | h1 | h1
        · omega
        · omega
        · exact h1 h01)
  · exact Nat.one_le_iff_ne_zero.mpr
      (fun h => by
        have := (Nat.multiplicity_eq_zero_iff (p := 3)).mp h
        rcases this with h1 | h1 | h1
        · omega
        · omega
        · exact h1 h03)

/-- Dead case `V % 3 = 1`: `q(0,1) = q(0,3) = 0`, so both outputs
have `r' = 0` and values `2V - 1` and `8V - 7`. -/
theorem dead_q {V : ℕ} (hV : V % 3 = 1) :
    q01 V = 0 ∧ q03 V = 0 := by
  simp only [q01, q03]
  have h01 : ¬ 3 ∣ 2 * V - 1 := by omega
  have h03 : ¬ 3 ∣ 8 * V - 7 := by omega
  exact ⟨multiplicity_eq_zero_of_not_dvd h01,
    multiplicity_eq_zero_of_not_dvd h03⟩

/-- `3 * 2^q ≤ 2 * 3^q` for `q ≥ 1` (the ratio `(2/3)^q ≤ 2/3`). -/
theorem three_two_pow_le {q : ℕ} (hq : 1 ≤ q) :
    3 * 2 ^ q ≤ 2 * 3 ^ q := by
  obtain ⟨k, rfl⟩ := Nat.le.dest hq
  have h : 2 ^ k ≤ 3 ^ k := Nat.pow_le_pow_left (by norm_num) k
  rw [pow_add, pow_add]
  nlinarith [h]

/-- Alive `(1,4)` bound: with `V(1,4) = 16V - 10` and
`V(0,1) = 2^q * u` where `2V - 1 = 3^q * u`, `q = q(0,1) ≥ 1`,
`V ≥ 2`, one has `11 * V(0,1) ≤ V(1,4)`.  Equality at `V = 2`. -/
theorem alive14_ge_eleven {V q u : ℕ} (hV : 2 ≤ V) (hq : 1 ≤ q)
    (hstage : 2 * V - 1 = 3 ^ q * u) :
    11 * (2 ^ q * u) ≤ 16 * V - 10 := by
  have hle := three_two_pow_le hq
  have h1 : 3 * (11 * (2 ^ q * u)) ≤ 22 * (3 ^ q * u) := by
    have h2 : (3 * 2 ^ q) * u ≤ (2 * 3 ^ q) * u :=
      Nat.mul_le_mul_right u hle
    nlinarith [h2]
  rw [← hstage] at h1
  omega

/-- Alive `(1,4)` output value and next exponent: `q(1,4) = 0`
gives `r' = 1` and the stage value `16V - 10` (recorded from the
explicit stage-value hypothesis). -/
theorem alive14_value {V r14 v14 : ℕ} (hV : V % 3 = 2)
    (hr : r14 = 1 + q14 V) (hv : v14 = 16 * V - 10) :
    r14 = 1 ∧ v14 = 16 * V - 10 := by
  have hq := (alive_q hV).1
  exact ⟨by rw [hr, hq], hv⟩

/-- Dead trap at `r = 0`: if `V % 3 = 1` and `V > 1`, the `(0,1)`
and `(0,3)` outputs stay dead (`% 3 = 1`, `q = 0`, so `r' = 0`)
and strictly increase: `2V - 1 > V` and `8V - 7 > V`.  The only
fixed point is `V = 1`. -/
theorem dead_trap {V : ℕ} (hV : V % 3 = 1) (h1 : 1 < V) :
    q01 V = 0 ∧ q03 V = 0 ∧ (2 * V - 1) % 3 = 1 ∧
      (8 * V - 7) % 3 = 1 ∧ V < 2 * V - 1 ∧ V < 8 * V - 7 := by
  obtain ⟨hq1, hq3⟩ := dead_q hV
  refine ⟨hq1, hq3, by omega, by omega, by omega, by omega⟩

/-- At `V = 1` (dead, `r = 0`) both outputs are fixed: value `1`. -/
theorem dead_fixed_one : 2 * 1 - 1 = 1 ∧ 8 * 1 - 7 = 1 := by
  norm_num

end QTableTrap
