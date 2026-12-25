import Collatz.Ledger.GapTwoRationalRestart

/-!
# Pair-state step: the affine updates and the exact walk rule

Lean form of the lemma "e is a fair walk" (section 2 of n-f832537b3a, @mali / Dingus137, drafts D1–D2 in
work/pairstate-joint/DRAFTS.md of makmanalp/principia-coordinator). Only the exact, deterministic part is
formalised here; the probabilistic reading (fair bits from the parity-word bijection) and the 1/√k floor are not.

World `d` (odd): `T d n = n/2` for even `n`, `(3n+d)/2` for odd `n`, on `ℤ` (`d = 1` is Collatz). This is the
landed `shortcutRationalNumeratorStep d`.

A pair is written with a *base* `B` and an *other* member `O = 3^m B - D` (`m : ℕ`). For the state `(e, D)` of
the note, the base is `X` when `e ≥ 0` (`m = e`) and `Y` when `e < 0` (`m = -e`), so the lemmas below cover both
signs. One step of `T` on both members:

1. `B, O` even:              `T O = 3^m T B - D'`,     `2 D' = D`.
2. `B, O` odd:               `T O = 3^m T B - D'`,     `2 D' = 3 D + d (3^m - 1)`.
3. `B` odd, `O` even, `m ≥ 1`: `T O = 3^(m-1) T B - D'`, `2 D' = D + d 3^(m-1)`.
4. `B` even, `O` odd:          `T O = 3^(m+1) T B - D'`, `2 D' = 3 D - d`.
5. `B` odd, `O` even, `m = 0`: `T B = 3 T O - D'`,       `2 D' = -(3 D + d)` (the base changes side).

Parity rule: `D` is even iff `B` and `O` have the same parity. Walk rule: for any pair `(X, Y)` in such a
relation (either orientation), `[Y odd] - [X odd]` is `0` when `D` is even, `+1` when `D` is odd and `X` is even,
`-1` when `D` is odd and `X` is odd. Since cases 1–5 change the exponent of `Y` relative to `X` by exactly
`[Y odd] - [X odd]`, the exponent after `j` steps is `e₀ + (#odd among Y_i) - (#odd among X_i)`.
-/

namespace CollatzConjecture.PairStateWalkStep

/-- The world-`d` shortcut map on `ℤ`. -/
def T (d n : ℤ) : ℤ := if n % 2 = 0 then n / 2 else (3 * n + d) / 2

theorem T_eq_shortcutRationalNumeratorStep (d n : ℤ) : T d n = shortcutRationalNumeratorStep d n := rfl

/-- Indicator of oddness. -/
def oddInd (n : ℤ) : ℤ := if n % 2 = 0 then 0 else 1

theorem two_mul_T_of_even {d n : ℤ} (h : Even n) : 2 * T d n = n := by
  obtain ⟨k, rfl⟩ := h
  have : (k + k) % 2 = 0 := by omega
  simp only [T, this, ite_true]
  omega

theorem two_mul_T_of_odd {d n : ℤ} (hd : Odd d) (h : Odd n) : 2 * T d n = 3 * n + d := by
  obtain ⟨k, rfl⟩ := h
  obtain ⟨c, rfl⟩ := hd
  have : (2 * k + 1) % 2 ≠ 0 := by omega
  simp only [T, this, ite_false]
  omega

theorem odd_three_pow (m : ℕ) : Odd ((3 : ℤ) ^ m) := Odd.pow (by decide)

/-- Parity rule: `D` is even exactly when base and other have the same parity. -/
theorem even_D_iff {B O D : ℤ} {m : ℕ} (h : O = 3 ^ m * B - D) : Even D ↔ (Even B ↔ Even O) := by
  have hD : D = 3 ^ m * B - O := by rw [h]; ring
  rw [hD, Int.even_sub, Int.even_mul]
  have h3 : ¬ Even ((3 : ℤ) ^ m) := Int.not_even_iff_odd.mpr (odd_three_pow m)
  tauto

/-- Case 1: both even. -/
theorem step_even_even {d B O D : ℤ} {m : ℕ} (h : O = 3 ^ m * B - D) (hB : Even B) (hO : Even O) :
    ∃ D', 2 * D' = D ∧ T d O = 3 ^ m * T d B - D' := by
  have hD : Even D := (even_D_iff h).mpr (iff_of_true hB hO)
  obtain ⟨D', hD'⟩ := hD
  refine ⟨D', by omega, ?_⟩
  have e1 := two_mul_T_of_even (d := d) hB
  have e2 := two_mul_T_of_even (d := d) hO
  have : 2 * T d O = 2 * (3 ^ m * T d B - D') := by
    linear_combination e2 - (3 : ℤ) ^ m * e1 + h - hD'
  exact mul_left_cancel₀ two_ne_zero this

/-- Case 2: both odd. -/
theorem step_odd_odd {d B O D : ℤ} {m : ℕ} (hd : Odd d) (h : O = 3 ^ m * B - D) (hB : Odd B)
    (hO : Odd O) :
    ∃ D', 2 * D' = 3 * D + d * (3 ^ m - 1) ∧ T d O = 3 ^ m * T d B - D' := by
  have hD : Even D := (even_D_iff h).mpr
    (iff_of_false (Int.not_even_iff_odd.mpr hB) (Int.not_even_iff_odd.mpr hO))
  have hE : Even (3 * D + d * (3 ^ m - 1)) := by
    have h3 : Even ((3 : ℤ) ^ m - 1) := (odd_three_pow m).sub_odd odd_one
    exact (hD.mul_left 3).add (h3.mul_left d)
  obtain ⟨D', hD'⟩ := hE
  refine ⟨D', by omega, ?_⟩
  have e1 := two_mul_T_of_odd hd hB
  have e2 := two_mul_T_of_odd hd hO
  have : 2 * T d O = 2 * (3 ^ m * T d B - D') := by
    linear_combination e2 - (3 : ℤ) ^ m * e1 + 3 * h - hD'
  exact mul_left_cancel₀ two_ne_zero this

/-- Case 3: base odd, other even, `m = m' + 1`: the exponent drops by one. -/
theorem step_odd_even {d B O D : ℤ} {m' : ℕ} (hd : Odd d) (h : O = 3 ^ (m' + 1) * B - D)
    (hB : Odd B) (hO : Even O) :
    ∃ D', 2 * D' = D + d * 3 ^ m' ∧ T d O = 3 ^ m' * T d B - D' := by
  have hD : Odd D := by
    have := (even_D_iff h).not.mpr (by
      intro hh; exact (Int.not_even_iff_odd.mpr hB) (hh.mpr hO))
    exact Int.not_even_iff_odd.mp this
  have hE : Even (D + d * 3 ^ m') := hD.add_odd (hd.mul (odd_three_pow m'))
  obtain ⟨D', hD'⟩ := hE
  refine ⟨D', by omega, ?_⟩
  have e1 := two_mul_T_of_odd hd hB
  have e2 := two_mul_T_of_even (d := d) hO
  have : 2 * T d O = 2 * (3 ^ m' * T d B - D') := by
    linear_combination e2 - (3 : ℤ) ^ m' * e1 + h - hD'
  exact mul_left_cancel₀ two_ne_zero this

/-- Case 4: base even, other odd: the exponent rises by one. -/
theorem step_even_odd {d B O D : ℤ} {m : ℕ} (hd : Odd d) (h : O = 3 ^ m * B - D) (hB : Even B)
    (hO : Odd O) :
    ∃ D', 2 * D' = 3 * D - d ∧ T d O = 3 ^ (m + 1) * T d B - D' := by
  have hD : Odd D := by
    have := (even_D_iff h).not.mpr (by
      intro hh; exact (Int.not_even_iff_odd.mpr hO) (hh.mp hB))
    exact Int.not_even_iff_odd.mp this
  have hE : Even (3 * D - d) := (Odd.mul (by decide : Odd (3 : ℤ)) hD).sub_odd hd
  obtain ⟨D', hD'⟩ := hE
  refine ⟨D', by omega, ?_⟩
  have e1 := two_mul_T_of_even (d := d) hB
  have e2 := two_mul_T_of_odd hd hO
  have : 2 * T d O = 2 * (3 ^ (m + 1) * T d B - D') := by
    linear_combination e2 - (3 : ℤ) ^ (m + 1) * e1 + 3 * h - hD'
  exact mul_left_cancel₀ two_ne_zero this

/-- Case 5: base odd, other even, `m = 0`: the base changes side, `T B = 3 T O - D'`. -/
theorem step_odd_even_zero {d B O D : ℤ} (hd : Odd d) (h : O = B - D) (hB : Odd B) (hO : Even O) :
    ∃ D', 2 * D' = -(3 * D + d) ∧ T d B = 3 * T d O - D' := by
  have hD : Odd D := by
    have h' : O = 3 ^ 0 * B - D := by simpa using h
    have := (even_D_iff h').not.mpr (by
      intro hh; exact (Int.not_even_iff_odd.mpr hB) (hh.mpr hO))
    exact Int.not_even_iff_odd.mp this
  have hE : Even (-(3 * D + d)) :=
    ((Odd.mul (by decide : Odd (3 : ℤ)) hD).add_odd hd).neg
  obtain ⟨D', hD'⟩ := hE
  refine ⟨D', by omega, ?_⟩
  have e1 := two_mul_T_of_odd hd hB
  have e2 := two_mul_T_of_even (d := d) hO
  have : 2 * T d B = 2 * (3 * T d O - D') := by
    linear_combination e1 - 3 * e2 - 3 * h - hD'
  exact mul_left_cancel₀ two_ne_zero this

theorem oddInd_of_even {n : ℤ} (h : Even n) : oddInd n = 0 := by
  have : n % 2 = 0 := Int.even_iff.mp h
  simp [oddInd, this]

theorem oddInd_of_odd {n : ℤ} (h : Odd n) : oddInd n = 1 := by
  have : n % 2 = 1 := Int.odd_iff.mp h
  simp [oddInd, this]

/-- Walk rule: the exponent increment `[Y odd] - [X odd]` is `0` when `D` is even and `±1` (by the
parity of `X` alone) when `D` is odd. Stated for `Y = 3^m X - D`. -/
theorem walk_move_fwd {X Y D : ℤ} {m : ℕ} (h : Y = 3 ^ m * X - D) :
    oddInd Y - oddInd X = if Even D then 0 else if Even X then 1 else -1 := by
  have hp := even_D_iff h
  rcases Int.even_or_odd X with hX | hX <;> rcases Int.even_or_odd Y with hY | hY
  · have hD : Even D := hp.mpr (iff_of_true hX hY)
    rw [oddInd_of_even hY, oddInd_of_even hX, if_pos hD]; norm_num
  · have hD : ¬ Even D := fun hd => (Int.not_even_iff_odd.mpr hY) ((hp.mp hd).mp hX)
    rw [oddInd_of_odd hY, oddInd_of_even hX, if_neg hD, if_pos hX]; norm_num
  · have hD : ¬ Even D := fun hd => (Int.not_even_iff_odd.mpr hX) ((hp.mp hd).mpr hY)
    rw [oddInd_of_even hY, oddInd_of_odd hX, if_neg hD, if_neg (Int.not_even_iff_odd.mpr hX)]
    norm_num
  · have hD : Even D :=
      hp.mpr (iff_of_false (Int.not_even_iff_odd.mpr hX) (Int.not_even_iff_odd.mpr hY))
    rw [oddInd_of_odd hY, oddInd_of_odd hX, if_pos hD]; norm_num

/-- Walk rule, mirrored orientation `X = 3^m Y - D` (the state with `e < 0`). -/
theorem walk_move_bwd {X Y D : ℤ} {m : ℕ} (h : X = 3 ^ m * Y - D) :
    oddInd Y - oddInd X = if Even D then 0 else if Even X then 1 else -1 := by
  have hp := even_D_iff h
  rcases Int.even_or_odd X with hX | hX <;> rcases Int.even_or_odd Y with hY | hY
  · have hD : Even D := hp.mpr (iff_of_true hY hX)
    rw [oddInd_of_even hY, oddInd_of_even hX, if_pos hD]; norm_num
  · have hD : ¬ Even D := fun hd => (Int.not_even_iff_odd.mpr hY) ((hp.mp hd).mpr hX)
    rw [oddInd_of_odd hY, oddInd_of_even hX, if_neg hD, if_pos hX]; norm_num
  · have hD : ¬ Even D := fun hd => (Int.not_even_iff_odd.mpr hX) ((hp.mp hd).mp hY)
    rw [oddInd_of_even hY, oddInd_of_odd hX, if_neg hD, if_neg (Int.not_even_iff_odd.mpr hX)]
    norm_num
  · have hD : Even D :=
      hp.mpr (iff_of_false (Int.not_even_iff_odd.mpr hY) (Int.not_even_iff_odd.mpr hX))
    rw [oddInd_of_odd hY, oddInd_of_odd hX, if_pos hD]; norm_num

end CollatzConjecture.PairStateWalkStep
