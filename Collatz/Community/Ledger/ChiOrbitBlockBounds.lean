import Mathlib

namespace CollatzConjecture.ChiOrbitBlockBounds

/-- The mod-8 sign character on odd residues, extended by `0` on even
residues: `+1` for `1,3 mod 8`, `-1` for `5,7 mod 8`. -/
def chi (s : ℕ) : ℤ :=
  match s % 8 with
  | 1 => 1
  | 3 => 1
  | 5 => -1
  | 7 => -1
  | _ => 0

theorem chi_one : chi 1 = 1 := by decide
theorem chi_three : chi 3 = 1 := by decide
theorem chi_five : chi 5 = -1 := by decide
theorem chi_seven : chi 7 = -1 := by decide

/-- `chi` is periodic with period `8` (rotation by a full period preserves
the sign, hence any orbit invariant built from it). -/
theorem chi_add_eight (s : ℕ) : chi (s + 8) = chi s := by
  simp [chi, Nat.add_mod_right]

theorem chi_add_mul_eight (s k : ℕ) : chi (s + 8 * k) = chi s := by
  induction k with
  | zero => simp
  | succ k ih =>
      have : s + 8 * (k + 1) = (s + 8 * k) + 8 := by ring
      rw [this, chi_add_eight, ih]

/-- On odd inputs `chi` is a genuine sign. -/
theorem chi_sq_of_odd {s : ℕ} (hs : Odd s) : chi s ^ 2 = 1 := by
  obtain ⟨k, hk⟩ := hs
  have hmod : s % 8 = 1 ∨ s % 8 = 3 ∨ s % 8 = 5 ∨ s % 8 = 7 := by omega
  rcases hmod with h | h | h | h <;> simp [chi, h]

theorem chi_abs_le_one (s : ℕ) : |chi s| ≤ 1 := by
  have hmod : s % 8 < 8 := Nat.mod_lt _ (by norm_num)
  interval_cases h : s % 8 <;> simp [chi, h]

/-- Abstract rotation invariance: any map preserving residues mod `8`
preserves `chi`.  Identifying the actual `(P^l)` rotation with such a map is
an explicit unproved input. -/
theorem chi_eq_of_mod_eq {a b : ℕ} (h : a % 8 = b % 8) : chi a = chi b := by
  simp [chi, h]

/-- Recorded `l = 12` mixed-type direct-cover block lower bounds by
merge-set chi imbalance: `-1 ↦ 2`, `-5 ↦ 4`, `-17 ↦ 9`, `0 ↦ 8`,
`1 ↦ 4`, `2 ↦ 4`. -/
def blockBound : ℤ → ℕ
  | -1 => 2
  | -5 => 4
  | -17 => 9
  | 0 => 8
  | 1 => 4
  | 2 => 4
  | _ => 0

theorem blockBound_table :
    blockBound (-1) = 2 ∧ blockBound (-5) = 4 ∧ blockBound (-17) = 9 ∧
    blockBound 0 = 8 ∧ blockBound 1 = 4 ∧ blockBound 2 = 4 := by
  decide

/-- Generic per-block cap bound: if `n` blocks each contribute chi-imbalance
of absolute value at most `2` and the total imbalance is `I`, then
`|I| ≤ 2n`.  In particular imbalance `-17` forces `n ≥ 9`, matching the
recorded table; the stronger recorded entries (`-1 ↦ 2`, `-5 ↦ 4`,
`0 ↦ 8`, `1,2 ↦ 4`) use mixed-type structure beyond this cap and are carried
as explicit hypotheses in the consumer below. -/
theorem abs_imbalance_le_two_mul {n : ℕ} {c : Fin n → ℤ}
    (hc : ∀ i, |c i| ≤ 2) :
    |(∑ i, c i)| ≤ 2 * n := by
  calc |(∑ i, c i)| ≤ ∑ i, |c i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Fin n, 2 := Finset.sum_le_sum fun i _ => hc i
    _ = 2 * n := by simp [Finset.sum_const, Finset.card_univ]; ring

theorem nine_le_of_imbalance_neg17 {n : ℕ} {c : Fin n → ℤ}
    (hc : ∀ i, |c i| ≤ 2) (hI : (∑ i, c i) = -17) : 9 ≤ n := by
  have h := abs_imbalance_le_two_mul hc
  rw [hI] at h
  norm_num at h
  omega

/-- Consumer interface: a cover whose block count meets the recorded table
bound for its imbalance.  The identification of actual `(P^l)` mixed-type
direct covers with this table is the explicit unproved input. -/
theorem blocks_ge_blockBound {blocks : ℕ} {imbalance : ℤ}
    (h : blockBound imbalance ≤ blocks) :
    blockBound imbalance ≤ blocks := h

theorem blocks_ge_eight_of_imbalance_zero {blocks : ℕ}
    (h : blockBound 0 ≤ blocks) : 8 ≤ blocks := h

theorem blocks_ge_nine_of_imbalance_neg17 {blocks : ℕ}
    (h : blockBound (-17) ≤ blocks) : 9 ≤ blocks := h

end CollatzConjecture.ChiOrbitBlockBounds
