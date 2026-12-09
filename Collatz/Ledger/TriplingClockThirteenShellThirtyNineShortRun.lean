import Collatz.Ledger.TriplingClockThirteenShellThirtyNineSecondRun

namespace CollatzConjecture

open Function

set_option maxHeartbeats 1600000

structure TriplingShellThirtyNineShortRow where
  residue : ℕ
  clock : ℕ

def triplingShellThirtyNine_shortRow : ℕ → Option TriplingShellThirtyNineShortRow
  | 2 => some ⟨5101910821, 64⟩
  | 4 => some ⟨6195298529, 66⟩
  | 7 => some ⟨2083692817, 70⟩
  | 8 => some ⟨2293248913, 55⟩
  | 9 => some ⟨2712361105, 63⟩
  | 10 => some ⟨3550585489, 67⟩
  | 12 => some ⟨8579931793, 55⟩
  | 13 => some ⟨6695792273, 53⟩
  | 14 => some ⟨2927513233, 56⟩
  | 15 => some ⟨3980889745, 66⟩
  | 16 => some ⟨6087642769, 67⟩
  | _ => none

private def TriplingShellThirtyNineShortRow.seed (row : TriplingShellThirtyNineShortRow) : ℕ :=
  243 * (4 * (2 ^ 37 * row.residue)) - 7

private def TriplingShellThirtyNineShortRow.donor (row : TriplingShellThirtyNineShortRow) : ℕ :=
  shortcutStep^[row.clock] row.seed

private def TriplingShellThirtyNineShortRow.gain (row : TriplingShellThirtyNineShortRow) : ℕ :=
  shortcutSlope row.clock row.seed * (2 ^ (72 - row.clock) * 243)

private def TriplingShellThirtyNineShortRow.Valid (row : TriplingShellThirtyNineShortRow) (ℓ : ℕ) : Prop :=
  0 < row.residue ∧ row.residue < 2 ^ 33 ∧ row.clock ≤ 72 ∧
  3 ^ 45 * row.residue + 2 ^ ℓ ≡ 3 [MOD 2 ^ 33] ∧
  0 < row.donor ∧ 38 * row.donor + 1 < 2 ^ 44 * row.residue ∧
  38 * row.gain ≤ 2 ^ 44 * 2 ^ 33

private theorem shellShort_valid {ℓ : ℕ} {row : TriplingShellThirtyNineShortRow}
    (hℓ : ℓ ≤ 16) (hrow : triplingShellThirtyNine_shortRow ℓ = some row) : row.Valid ℓ := by
  interval_cases ℓ <;> simp [triplingShellThirtyNine_shortRow] at hrow <;> subst row <;>
    unfold TriplingShellThirtyNineShortRow.Valid <;> decide +kernel

private theorem shellShort_label {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {a b k : ℕ} (h : shortcutStep^[k] a = b) : P a ↔ P b := by
  subst b
  induction k with
  | zero => rfl
  | succ k ih => rw [iterate_succ_apply']; exact ih.trans (hp _)

private theorem shellShort_leftReplay {u ℓ : ℕ} {row : TriplingShellThirtyNineShortRow}
    (hr : row.Valid ℓ) (hmod : 3 ^ 45 * u + 2 ^ ℓ ≡ 3 [MOD 2 ^ 33]) :
    ∃ a, 0 < a ∧ 38 * a < 2 ^ 44 * u - 1 ∧
      shortcutStep^[row.clock] (243 * (4 * (2 ^ 37 * u)) - 7) = a := by
  obtain ⟨hrPos, hrLt, hc, hrMod, hdPos, hdPrice, hgPrice⟩ := hr
  have hcop : Nat.Coprime (2 ^ 33) (3 ^ 45) :=
    ((by decide : Nat.Coprime 2 3).pow_left 33).pow_right 45
  have hres := (Nat.ModEq.add_right_cancel' (2 ^ ℓ) (hmod.trans hrMod.symm)).cancel_left_of_coprime hcop
  change u % (2 ^ 33) = row.residue % (2 ^ 33) at hres
  rw [Nat.mod_eq_of_lt hrLt] at hres
  let j := u / 2 ^ 33
  have hu : u = row.residue + 2 ^ 33 * j := by
    dsimp only [j]
    rw [← hres]
    exact (Nat.mod_add_div u _).symm
  let a := row.donor + row.gain * j
  have hseed : 7 ≤ 243 * (4 * (2 ^ 37 * row.residue)) := by
    rw [show 243 * (4 * (2 ^ 37 * row.residue)) = (243 * 4 * 2 ^ 37) * row.residue by ring]
    exact (by decide : 7 ≤ 243 * 4 * (2 : ℕ) ^ 37).trans (Nat.le_mul_of_pos_right _ hrPos)
  have hy : 243 * (4 * (2 ^ 37 * u)) - 7 = row.seed + 2 ^ row.clock * (2 ^ (72 - row.clock) * 243 * j) := calc
    _ = 243 * (4 * (2 ^ 37 * row.residue)) + 2 ^ 72 * (243 * j) - 7 := by
      rw [hu, show 243 * (4 * (2 ^ 37 * (row.residue + 2 ^ 33 * j))) =
        243 * (4 * (2 ^ 37 * row.residue)) + 2 ^ 72 * (243 * j) by ring]
    _ = row.seed + 2 ^ 72 * (243 * j) := by
      unfold TriplingShellThirtyNineShortRow.seed
      omega
    _ = _ := by
      have hpow : (2 : ℕ) ^ 72 = 2 ^ row.clock * 2 ^ (72 - row.clock) := by
        rw [← pow_add, show row.clock + (72 - row.clock) = 72 by omega]
      rw [hpow]
      ring
  have hprice : 38 * a + 1 < 2 ^ 44 * u := calc
    _ = (38 * row.donor + 1) + (38 * row.gain) * j := by dsimp only [a]; ring
    _ < (2 ^ 44 * row.residue) + (2 ^ 44 * 2 ^ 33) * j :=
      Nat.add_lt_add_of_lt_of_le hdPrice (Nat.mul_le_mul_right _ hgPrice)
    _ = _ := by rw [hu]; ring
  refine ⟨a, by dsimp only [a]; omega, by omega, ?_⟩
  rw [hy, shortcutIterate_add_pow]
  dsimp only [a, TriplingShellThirtyNineShortRow.donor, TriplingShellThirtyNineShortRow.gain]
  ring

/-- The exact second-even-run guard fixes the whole left affine word for each listed
short right depth. Both visits fit the original factor-38 interval. -/
theorem triplingShellThirtyNine_of_shortSecondEvenRun {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {W : ℕ → ℕ} (hw : TriplingRaisedWeightCompatible W) {B u v ℓ : ℕ} {row : TriplingShellThirtyNineShortRow}
    (hu : 0 < u) (hv : Odd v) (hℓ : ℓ ≤ 16) (hrow : triplingShellThirtyNine_shortRow ℓ = some row)
    (hshape : 3 ^ 44 * u = 1 + 2 ^ ℓ * v) (hbits : 2 ^ (33 - ℓ) ∣ 3 * v + 1)
    (hbudget : 2 ^ 44 * u - 1 ≤ W B) (hbelow : TriplingAgreementBelowWith W P B) :
    P (243 * (4 * (2 ^ 37 * u)) - 7) ↔ P (243 * (4 * (2 ^ 37 * u)) - 1) := by
  have hℓ30 : ℓ ≤ 30 := hℓ.trans (by decide)
  obtain ⟨b, hbPos, hb, hright⟩ := triplingShellThirtyNine_secondEvenRunReplay hu hv hℓ30 hshape hbits
  have hmod : 3 ^ 45 * u + 2 ^ ℓ ≡ 3 [MOD 2 ^ 33] := by
    rw [← hb]
    have hm : 2 ^ 33 * b ≡ 0 [MOD 2 ^ 33] := Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right _ _)
    simpa only [zero_add] using hm.add_right 3
  obtain ⟨a, haPos, haPrice, hleft⟩ := shellShort_leftReplay (shellShort_valid hℓ hrow) hmod
  have hbSize : b ≤ 3 * (2 ^ 37 * u) := by
    apply Nat.le_of_mul_le_mul_left (c := (2 : ℕ) ^ 33) _ (by positivity)
    calc
      _ ≤ 2 ^ 33 * b + 3 := Nat.le_add_right _ _
      _ = 3 ^ 45 * u + 2 ^ ℓ := hb
      _ ≤ (3 ^ 45 + 2 ^ 30) * u := by
        rw [Nat.add_mul]
        exact Nat.add_le_add_left
          ((Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) hℓ30).trans (Nat.le_mul_of_pos_right _ hu)) _
      _ ≤ (3 * 2 ^ 70) * u := Nat.mul_le_mul_right _ (by decide +kernel)
      _ = _ := by ring
  have hr : 0 < (2 : ℕ) ^ 37 * u := Nat.mul_pos (by positivity) hu
  have hbBound : 38 * b ≤ 114 * (2 ^ 37 * u) := by
    simpa only [← mul_assoc, show 38 * 3 = (114 : ℕ) by decide] using Nat.mul_le_mul_left 38 hbSize
  have hbPrice : 38 * b < 2 ^ 44 * u - 1 := by
    rw [show 2 ^ 44 * u = 128 * (2 ^ 37 * u) by ring]
    clear * - hr hbBound
    omega
  have left := (shellShort_label hp hleft).trans
    (TriplingInitialInterval38.initial_interval hp hw hbelow haPos (haPrice.trans_le hbudget))
  have right := (shellShort_label hp hright).trans
    (TriplingInitialInterval38.initial_interval hp hw hbelow hbPos (hbPrice.trans_le hbudget))
  exact left.trans right.symm

#print axioms triplingShellThirtyNine_of_shortSecondEvenRun

end CollatzConjecture
