import Collatz.Ledger.TriplingClockThirteenShellThirtyNine

namespace CollatzConjecture

open Function

set_option maxHeartbeats 1600000

private theorem shellSecondRun_label {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {a b k : ℕ} (h : shortcutStep^[k] a = b) : P a ↔ P b := by
  subst b
  induction k with
  | zero => rfl
  | succ k ih => rw [iterate_succ_apply']; exact ih.trans (hp _)

/-- After the first right exit, an odd shortcut and its even tail give
a fixed total clock at all intermediate valuations. -/
theorem triplingShellThirtyNine_secondEvenRunReplay {u v ℓ : ℕ} (hu : 0 < u) (hv : Odd v)
    (hℓ : ℓ ≤ 30) (hshape : 3 ^ 44 * u = 1 + 2 ^ ℓ * v)
    (hbits : 2 ^ (33 - ℓ) ∣ 3 * v + 1) :
    ∃ donor : ℕ, 0 < donor ∧ 2 ^ 33 * donor + 3 = 3 ^ 45 * u + 2 ^ ℓ ∧
      shortcutStep^[72] (243 * (4 * (2 ^ 37 * u)) - 1) = donor := by
  let k := 33 - ℓ
  have hk : 1 ≤ k := by dsimp only [k]; omega
  have hsum : ℓ + k = 33 := by dsimp only [k]; omega
  obtain ⟨donor, hd⟩ := hbits
  change 3 * v + 1 = 2 ^ k * donor at hd
  have hdpos : 0 < donor := by
    by_contra! hz
    simp [Nat.eq_zero_of_le_zero hz] at hd
  have hvalue : 2 ^ 33 * donor + 3 = 3 ^ 45 * u + 2 ^ ℓ := calc
    _ = 2 ^ ℓ * (2 ^ k * donor) + 3 := by rw [← hsum, pow_add, mul_assoc]
    _ = 2 ^ ℓ * (3 * v + 1) + 3 := by rw [← hd]
    _ = 3 * (1 + 2 ^ ℓ * v) + 2 ^ ℓ := by ring
    _ = _ := by rw [← hshape, pow_succ']; ring
  have hhalf : 3 ^ 44 * u - 1 = 2 ^ ℓ * v := by omega
  have hone : shortcutStep v = 2 ^ (k - 1) * donor := by
    rw [shortcutStep, ite_eq_right (Nat.not_even_iff_odd.mpr hv), hd,
      show (2 : ℕ) ^ k = 2 * 2 ^ (k - 1) by rw [← pow_succ', show k - 1 + 1 = k by omega],
      mul_assoc, Nat.mul_div_cancel_left _ (by decide : 0 < (2 : ℕ))]
  refine ⟨donor, hdpos, hvalue, ?_⟩
  rw [show 72 = (k - 1) + (1 + (ℓ + 39)) by omega,
    iterate_add_apply, iterate_add_apply, iterate_add_apply, triplingShellThirtyNine_rightReplay hu,
    hhalf, shortcutFork_halvings, iterate_one, hone, shortcutFork_halvings]

private theorem shellSecondRun_interval {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {W : ℕ → ℕ} (hw : TriplingRaisedWeightCompatible W) {B u donor : ℕ} (hu : 0 < u)
    (hbudget : 2 ^ 44 * u - 1 ≤ W B) (hbelow : TriplingAgreementBelowWith W P B)
    (hpos : 0 < donor) (hsize : donor ≤ 3 * (2 ^ 37 * u)) : P donor ↔ P 1 := by
  have hr : 0 < (2 : ℕ) ^ 37 * u := Nat.mul_pos (by positivity) hu
  have hscaled : 38 * donor ≤ 114 * (2 ^ 37 * u) := by
    simpa only [← mul_assoc, show 38 * 3 = (114 : ℕ) by decide] using Nat.mul_le_mul_left 38 hsize
  have hcost : 38 * donor < 2 ^ 44 * u - 1 := by
    rw [show 2 ^ 44 * u = 128 * (2 ^ 37 * u) by ring]
    clear * - hr hscaled
    omega
  exact TriplingInitialInterval38.initial_interval hp hw hbelow hpos (hcost.trans_le hbudget)

/-- The second even run gives a further whole family at every right
depth from 17 to 30 while retaining the original weighted allowance. -/
theorem triplingShellThirtyNine_of_secondEvenRun {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {W : ℕ → ℕ} (hw : TriplingRaisedWeightCompatible W) {B u v ℓ : ℕ}
    (hu : 0 < u) (hv : Odd v) (hℓ0 : 17 ≤ ℓ) (hℓ1 : ℓ ≤ 30)
    (hshape : 3 ^ 44 * u = 1 + 2 ^ ℓ * v) (hbits : 2 ^ (33 - ℓ) ∣ 3 * v + 1)
    (hbudget : 2 ^ 44 * u - 1 ≤ W B) (hbelow : TriplingAgreementBelowWith W P B) :
    P (243 * (4 * (2 ^ 37 * u)) - 7) ↔ P (243 * (4 * (2 ^ 37 * u)) - 1) := by
  have hprec : 2 ^ 17 ∣ 3 ^ 44 * u - 1 := by
    rw [show 3 ^ 44 * u - 1 = 2 ^ ℓ * v by omega]
    exact (Nat.pow_dvd_pow 2 hℓ0).trans (dvd_mul_right _ _)
  obtain ⟨a, ha, hleft, _⟩ := triplingShellThirtyNine_leftReplay hu hprec
  obtain ⟨b, hbPos, hb, hright⟩ := triplingShellThirtyNine_secondEvenRunReplay hu hv hℓ1 hshape hbits
  have haPos : 0 < a := by
    by_contra! hz
    simp [Nat.eq_zero_of_le_zero hz] at ha
  have haSize : a ≤ 3 * (2 ^ 37 * u) := by
    apply Nat.le_of_mul_le_mul_left (c := (2 : ℕ) ^ 17) _ (by positivity)
    calc
      _ = 3 ^ 35 * u + 42805 := ha
      _ ≤ (3 ^ 35 + 42805) * u := by
        rw [Nat.add_mul]
        exact Nat.add_le_add_left (Nat.le_mul_of_pos_right _ hu) _
      _ ≤ (3 * 2 ^ 54) * u := Nat.mul_le_mul_right _ (by decide +kernel)
      _ = _ := by ring
  have hbSize : b ≤ 3 * (2 ^ 37 * u) := by
    apply Nat.le_of_mul_le_mul_left (c := (2 : ℕ) ^ 33) _ (by positivity)
    calc
      _ ≤ 2 ^ 33 * b + 3 := Nat.le_add_right _ _
      _ = 3 ^ 45 * u + 2 ^ ℓ := hb
      _ ≤ (3 ^ 45 + 2 ^ 30) * u := by
        rw [Nat.add_mul]
        exact Nat.add_le_add_left
          ((Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) hℓ1).trans (Nat.le_mul_of_pos_right _ hu)) _
      _ ≤ (3 * 2 ^ 70) * u := Nat.mul_le_mul_right _ (by decide +kernel)
      _ = _ := by ring
  have left := (shellSecondRun_label hp hleft).trans
    (shellSecondRun_interval hp hw hu hbudget hbelow haPos haSize)
  have right := (shellSecondRun_label hp hright).trans
    (shellSecondRun_interval hp hw hu hbudget hbelow hbPos hbSize)
  exact left.trans right.symm

#print axioms triplingShellThirtyNine_secondEvenRunReplay
#print axioms triplingShellThirtyNine_of_secondEvenRun

end CollatzConjecture
