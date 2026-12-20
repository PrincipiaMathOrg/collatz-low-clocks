import Mathlib

/-!
Joint-q bound and W-decrement = gain identity (8a75 slice3).

(1) For any integer `V`, `2V-1` and `8V-7` are not both
divisible by `9` (since `4(2V-1) - (8V-7) = 3`), so for
natural `V ≥ 1`,
`min (multiplicity 3 (2V-1)) (multiplicity 3 (8V-7)) ≤ 1`
(the `padicValNat` valuation in multiplicity form):
at most one of the d1/d3 branches can have large `q`.

(2) With `W = V * 3^Q / 2^(D+Q)` in exact rational form, each
option transform `(d, V ↦ V', D ↦ D+d, Q ↦ Q+q)` satisfies
`W - W' = GAM[d] * 3^Q / 2^(D+Q)` with
`GAM = (1/2, 1/2, 7/8, 5/8)`, including the alternate
`q = 0` forms `V' = 4V-2` (d2) and `V' = 16V-10` (d4).
Hence accumulated gain `C = W0 - W` along any path by
telescoping (stated as the two-step corollary).

Honest scope: exact algebra with explicit `V/q` hypotheses;
the low-k finite check and `alpha_f ≤ 1` are not proved here
and `alpha_f` is not citable from this file.
-/

namespace CollatzConjecture.JointQWDecrement

/-- (1a) Not both divisible by 9, integer form. -/
theorem not_both_dvd_nine (V : ℤ) :
    ¬ ((9 : ℤ) ∣ 2 * V - 1 ∧ (9 : ℤ) ∣ 8 * V - 7) := by
  rintro ⟨h1, h2⟩
  have h : (9 : ℤ) ∣ 4 * (2 * V - 1) - (8 * V - 7) :=
    dvd_sub (dvd_mul_of_dvd_right h1 4) h2
  have h3 : (9 : ℤ) ∣ 3 := by
    convert h using 1
    ring
  exact absurd h3 (by decide)

/-- (1b) Joint-q bound, natural form. -/
theorem joint_q_le_one (V : ℕ) (hV : 1 ≤ V) :
    min (multiplicity 3 (2 * V - 1)) (multiplicity 3 (8 * V - 7)) ≤ 1 := by
  by_contra hcon
  push_neg at hcon
  have h1 : 2 ≤ multiplicity 3 (2 * V - 1) := (lt_min_iff.mp hcon).1
  have h2 : 2 ≤ multiplicity 3 (8 * V - 7) := by
    have := (lt_min_iff.mp hcon).2
    omega
  have hdvd1 : 9 ∣ 2 * V - 1 := by
    have hd : 3 ^ multiplicity 3 (2 * V - 1) ∣ 2 * V - 1 := pow_multiplicity_dvd 3 _
    exact dvd_trans (pow_dvd_pow 3 h1) hd
  have hdvd2 : 9 ∣ 8 * V - 7 := by
    have hd : 3 ^ multiplicity 3 (8 * V - 7) ∣ 8 * V - 7 := pow_multiplicity_dvd 3 _
    exact dvd_trans (pow_dvd_pow 3 h2) hd
  -- transfer to integers
  obtain ⟨a, ha⟩ := hdvd1
  obtain ⟨b, hb⟩ := hdvd2
  apply not_both_dvd_nine (V : ℤ)
  constructor
  · refine ⟨a, ?_⟩
    have hV' : (1 : ℤ) ≤ V := by exact_mod_cast hV
    have : ((2 * V - 1 : ℕ) : ℤ) = 2 * (V : ℤ) - 1 := by
      rw [Nat.cast_sub (by omega)]; push_cast; ring
    rw [← this, ha]; push_cast; ring
  · refine ⟨b, ?_⟩
    have : ((8 * V - 7 : ℕ) : ℤ) = 8 * (V : ℤ) - 7 := by
      rw [Nat.cast_sub (by omega)]; push_cast; ring
    rw [← this, hb]; push_cast; ring

/-- The potential `W = V * 3^Q / 2^(D+Q)`, exact rational form. -/
def Wpot (V : ℚ) (D Q : ℕ) : ℚ := V * 3 ^ Q / 2 ^ (D + Q)

private theorem pow_ne_zero_q (a : ℚ) (ha : a ≠ 0) (n : ℕ) :
    a ^ n ≠ 0 := pow_ne_zero n ha

/-- (2, d1) `V' = (2V-1) * 2^q / 3^q`, `D ↦ D+1`, `Q ↦ Q+q`,
gain `1/2`.  No hypothesis on `V` or `q` needed for the identity. -/
theorem w_decrement_d1 (V : ℚ) (D Q q : ℕ) :
    Wpot V D Q - Wpot ((2 * V - 1) * 2 ^ q / 3 ^ q) (D + 1) (Q + q)
      = (1 / 2) * 3 ^ Q / 2 ^ (D + Q) := by
  rw [Wpot, Wpot]
  field_simp
  ring

/-- (2, d2) `V' = 2 * (2V-1) * 2^q / 3^q`, `D ↦ D+2`, `Q ↦ Q+q`,
gain `1/2`. -/
theorem w_decrement_d2 (V : ℚ) (D Q q : ℕ) :
    Wpot V D Q - Wpot (2 * (2 * V - 1) * 2 ^ q / 3 ^ q) (D + 2) (Q + q)
      = (1 / 2) * 3 ^ Q / 2 ^ (D + Q) := by
  rw [Wpot, Wpot]
  field_simp
  ring

/-- (2, d2 alt) `V' = 4V - 2` (the `q = 0` form), gain `1/2`. -/
theorem w_decrement_d2_alt (V : ℚ) (D Q : ℕ) :
    Wpot V D Q - Wpot (4 * V - 2) (D + 2) Q
      = (1 / 2) * 3 ^ Q / 2 ^ (D + Q) := by
  rw [Wpot, Wpot]
  field_simp
  ring

/-- (2, d3) `V' = (8V-7) * 2^q / 3^q`, `D ↦ D+3`, `Q ↦ Q+q`,
gain `7/8`. -/
theorem w_decrement_d3 (V : ℚ) (D Q q : ℕ) :
    Wpot V D Q - Wpot ((8 * V - 7) * 2 ^ q / 3 ^ q) (D + 3) (Q + q)
      = (7 / 8) * 3 ^ Q / 2 ^ (D + Q) := by
  rw [Wpot, Wpot]
  field_simp
  ring

/-- (2, d4) `V' = 16V - 10` (the `q = 0` form), `D ↦ D+4`,
gain `5/8`. -/
theorem w_decrement_d4 (V : ℚ) (D Q : ℕ) :
    Wpot V D Q - Wpot (16 * V - 10) (D + 4) Q
      = (5 / 8) * 3 ^ Q / 2 ^ (D + Q) := by
  rw [Wpot, Wpot]
  field_simp
  ring

/-- (2, d4 alt) `V' = 2 * (8V-5) * 2^q / 3^q`, `D ↦ D+4`,
`Q ↦ Q+q`, gain `5/8`. -/
theorem w_decrement_d4_alt (V : ℚ) (D Q q : ℕ) :
    Wpot V D Q - Wpot (2 * (8 * V - 5) * 2 ^ q / 3 ^ q) (D + 4) (Q + q)
      = (5 / 8) * 3 ^ Q / 2 ^ (D + Q) := by
  rw [Wpot, Wpot]
  field_simp
  ring

/-- Accumulated gain telescopes: two steps' gains add to
`W0 - W2`.  Induction gives any path length. -/
theorem accumulated_gain_two (W0 W1 W2 g1 g2 : ℚ)
    (h1 : W0 - W1 = g1) (h2 : W1 - W2 = g2) :
    W0 - W2 = g1 + g2 := by linarith

end CollatzConjecture.JointQWDecrement
