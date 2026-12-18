import Collatz.Community.Ledger.Row314ShieldPowerWindow

/-!
# Signed-prefix terminal budget (n-3f7e31fcc0)

Native port of kelvinleung's locally checked `terminal_interval` (SHA-256 af82e8aa…), now importing the landed `Collatz.Community.Ledger.Row314ShieldPowerWindow`, plus the
two monotonicity facts the interval sieve uses:
* `above_stays`: a numerator `> −D` stays `> −D`, so it never reaches `−D`;
* `positive_stays`: a positive numerator stays positive, so it never reaches `0`.
-/

namespace CollatzConjecture.Row314TerminalBudget

open Function

def step (D z : ℤ) : ℤ := if Even z then z / 2 else (3*z+D)/2

def evenInputs (D : ℤ) : ℕ → ℤ → ℕ
  | 0, _ => 0
  | k+1, z => evenInputs D k (step D z) + (if Even z then 1 else 0)

private theorem twice_even (D : ℤ) {z : ℤ} (h : Even z) :
    2 * step D z = z := by
  unfold step
  rw [ite_eq_left h]
  obtain ⟨a,ha⟩ := h
  omega

private theorem twice_odd {D z : ℤ} (hD : Odd D) (h : ¬Even z) :
    2 * step D z = 3*z+D := by
  unfold step
  rw [ite_eq_right h]
  obtain ⟨a,ha⟩ := Int.not_even_iff_odd.mp h
  obtain ⟨b,hb⟩ := hD
  omega

/-- Exact interval used below the remaining even-input budget. -/
theorem terminal_interval {D : ℤ} (hD : Odd D) (pos : 0 < D) {k : ℕ} {z : ℤ}
    (finish : (step D)^[k] z = -D) :
    -D * (2:ℤ)^(evenInputs D k z) ≤ z ∧ z ≤ -D := by
  induction k generalizing z with
  | zero =>
    have hz : z=-D := by simpa using finish
    simp [hz,evenInputs]
  | succ k ih =>
    rw [iterate_succ_apply] at finish
    have prev := ih finish
    by_cases he : Even z
    · have hz := twice_even D he
      rw [evenInputs,if_pos he,pow_succ]
      refine ⟨?_,by omega⟩
      have bound := mul_le_mul_of_nonneg_right prev.1 (by decide : (0:ℤ)≤2)
      linear_combination bound + hz
    · have hz := twice_odd hD he
      rw [evenInputs,if_neg he,Nat.add_zero]
      have upper : z ≤ -D := by omega
      have noninc : step D z ≤ z := by omega
      exact ⟨prev.1.trans noninc,upper⟩

/-- One step keeps a numerator strictly above `−D`. -/
theorem above_step {D z : ℤ} (hD : Odd D) (pos : 0 < D) (hz : -D < z) : -D < step D z := by
  by_cases he : Even z
  · have h := twice_even D he
    omega
  · have h := twice_odd hD he
    omega

/-- A numerator above `−D` never reaches `−D`. -/
theorem above_stays {D : ℤ} (hD : Odd D) (pos : 0 < D) :
    ∀ k : ℕ, ∀ z : ℤ, -D < z → -D < (step D)^[k] z
  | 0, z, hz => by simpa using hz
  | k + 1, z, hz => by
    rw [iterate_succ_apply]
    exact above_stays hD pos k _ (above_step hD pos hz)

/-- One step keeps a numerator positive. -/
theorem positive_step {D z : ℤ} (hD : Odd D) (pos : 0 < D) (hz : 0 < z) : 0 < step D z := by
  by_cases he : Even z
  · have h := twice_even D he
    obtain ⟨a, ha⟩ := he
    omega
  · have h := twice_odd hD he
    omega

/-- A positive numerator never reaches `0`. -/
theorem positive_stays {D : ℤ} (hD : Odd D) (pos : 0 < D) :
    ∀ k : ℕ, ∀ z : ℤ, 0 < z → 0 < (step D)^[k] z
  | 0, z, hz => by simpa using hz
  | k + 1, z, hz => by
    rw [iterate_succ_apply]
    exact positive_stays hD pos k _ (positive_step hD pos hz)

#print axioms terminal_interval
#print axioms above_stays
#print axioms positive_stays

end CollatzConjecture.Row314TerminalBudget
