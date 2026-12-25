import Collatz.Community.Ledger.Row314ShieldPowerWindow

/-! Common-clock horizon 2k+29 for the Shield power-window family (paper proof
n-9ac281247a): the two physical arms have no common state at any clock s ≤ 2k+29. -/

namespace CollatzConjecture.Row314ShieldPowerWindowHorizon

open Function
open Row314ShieldPowerWindow (upper lower upperSection powerSection_no_direct
  powerSection_paths shortcut_halving_bound)

private theorem one_orbit (n : ℕ) : shortcutStep^[n] 1 = 1 ∨ shortcutStep^[n] 1 = 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [iterate_succ_apply']
    rcases ih with h | h <;> rw [h]
    · right; decide
    · left; decide

private theorem nine_pow_bound (t : ℕ) : 2 ^ (t + 3) + 1 ≤ 9 * 3 ^ t := by
  induction t with
  | zero => norm_num
  | succ t ih =>
    have h1 : (2:ℕ) ^ (t + 1 + 3) = 2 ^ (t + 3) * 2 := by ring
    have h2 : (3:ℕ) ^ (t + 1) = 3 ^ t * 3 := by ring
    rw [h1, h2]
    omega

/-- No common state of the two physical arms at any clock through 2k+29
(paper proof n-9ac281247a): after clock 32+k the upper arm stays in {1,2}
while the lower arm, at least 2^(k-1) there, stays at least four. -/
theorem powerSection_no_merge_horizon {k v s : ℕ} (hk : 4 ≤ k) (fit : s ≤ 2 * k + 29)
    (power : upperSection v = 2 ^ k) :
    shortcutStep^[s] (upper v) ≠ shortcutStep^[s] (lower v) := by
  by_cases hs : s ≤ k + 32
  · exact powerSection_no_direct hk hs power
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le (show k + 32 ≤ s by omega)
  rw [Nat.add_comm (k + 32) n, iterate_add_apply shortcutStep n (k + 32) (upper v),
    iterate_add_apply shortcutStep n (k + 32) (lower v),
    (powerSection_paths hk power).1, (powerSection_paths hk power).2]
  intro h
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [show 4 + t - 4 = t by omega] at h
  have hx := nine_pow_bound t
  have hb := shortcut_halving_bound n (9 * 3 ^ t - 1)
  have hp : (2:ℕ) ^ (n + 2) ≤ 2 ^ (t + 3) := Nat.pow_le_pow_right (by decide) (by omega)
  have h4 : (2:ℕ) ^ (n + 2) = 2 ^ n * 4 := by ring
  have hpos : 0 < (2:ℕ) ^ n := by positivity
  rcases one_orbit n with h1 | h1 <;> rw [h1] at h <;> rw [← h] at hb
  · have : (2:ℕ) ^ n * 1 < 2 ^ n * 4 := by omega
    omega
  · have : (2:ℕ) ^ n * 2 < 2 ^ n * 4 := by omega
    omega

#print axioms powerSection_no_merge_horizon

end CollatzConjecture.Row314ShieldPowerWindowHorizon
