import Collatz.Ledger.TriplingContractingStableTail

namespace CollatzConjecture

open Function

set_option maxRecDepth 12000
set_option maxHeartbeats 1600000

private theorem widthOneStable_label {P : ℕ → Prop} (hp : ∀ x, P x ↔ P (shortcutStep x))
    {k a b : ℕ} (h : shortcutStep^[k] a = b) : P a ↔ P b := by
  subst b
  induction k with
  | zero => rfl
  | succ k ih => rw [iterate_succ_apply']; exact ih.trans (hp _)

private theorem widthOneStable_budget {x y b r : ℕ} (hy : 0 < y) (hxb : x ≤ 8 * b)
    (hr : 7 ≤ r) (hmetric : 8 ^ r * (5 * y - 1) = 3 ^ r * (5 * x - 1)) :
    16384 * y ≤ 243 * b := by
  have hpowers : 163840 * 3 ^ r ≤ 243 * 8 ^ r := by
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hr
    rw [pow_add, pow_add, ← mul_assoc, ← mul_assoc]
    have hseven : 163840 * (3 : ℕ) ^ 7 ≤ 243 * 8 ^ 7 := by decide
    have hj : (3 : ℕ) ^ j ≤ 8 ^ j := Nat.pow_le_pow_left (by decide) j
    exact (Nat.mul_le_mul_right _ hseven).trans (Nat.mul_le_mul_left _ hj)
  have hsmall : 4 * y ≤ 5 * y - 1 := by omega
  have hlarge : 5 * x - 1 ≤ 40 * b := by omega
  have hfund : (4 * 8 ^ r) * (16384 * y) ≤ (4 * 8 ^ r) * (243 * b) := calc
    _ = 16384 * (8 ^ r * (4 * y)) := by ring
    _ ≤ 16384 * (8 ^ r * (5 * y - 1)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hsmall)
    _ = 16384 * (3 ^ r * (5 * x - 1)) := by rw [hmetric]
    _ ≤ 16384 * (3 ^ r * (40 * b)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hlarge)
    _ = 4 * ((163840 * 3 ^ r) * b) := by ring
    _ ≤ 4 * ((243 * 8 ^ r) * b) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hpowers)
    _ = _ := by ring
  exact Nat.le_of_mul_le_mul_left hfund (by positivity)

/-- The exact contraction metric can pay the stabilized terminal even if the
entry is up to eight times the original base. -/
theorem triplingAgreement_of_stablePrefixAtEightfoldBudget {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ x, P x ↔ P (shortcutStep x)) (hW : TriplingRaisedWeightCompatible W)
    {b x p : ℕ} (hx : 0 < x) (hxb : x ≤ 8 * b) (hfactor : 5 * x - 1 = 3 * p)
    (hp3 : p % 3 = 1) (hprefix : 8 ^ 7 ∣ 5 * x - 1)
    (hbelow : TriplingAgreementBelowWith W P b) : P x ↔ P (9 * x - 1) := by
  obtain ⟨r, hr, hdiv, hlast⟩ := triplingContractingStep_existsLast hx hprefix
  let y := triplingContractingStep^[r] x
  obtain ⟨hy, _, hmetric⟩ := triplingContractingStep_iterateMetric hx hdiv
  have hbudget : 16384 * y ≤ 243 * b := widthOneStable_budget hy hxb hr hmetric
  have hternary := triplingContractingStep_iterateTernary hx hdiv (show 3 ^ 1 ∣ 5 * x - 1 from
    ⟨p, by simpa only [pow_one] using hfactor⟩)
  have h8 : 6561 ∣ 5 * y - 1 := (Nat.pow_dvd_pow 3 (by omega : 8 ≤ r + 1)).trans hternary
  obtain ⟨k, hk⟩ := h8
  have hk7 : k % 9 ≠ 7 := by
    by_cases hr7 : r = 7
    · have he : 8 ^ 7 * (5 * y - 1) = 3 ^ 7 * (5 * x - 1) := by simpa only [y, hr7] using hmetric
      have hkp : 8 ^ 7 * k = p := by
        apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < (6561 : ℕ))
        calc
          6561 * (8 ^ 7 * k) = 8 ^ 7 * (5 * y - 1) := by rw [hk]; ring
          _ = 3 ^ 7 * (5 * x - 1) := he
          _ = 6561 * p := by rw [hfactor]; ring
      intro hk9
      have hk3 : k % 3 = 1 := by omega
      have hp2 : p % 3 = 2 := by
        rw [← hkp, Nat.mul_mod, hk3] <;> decide
      omega
    · have h9 : 19683 ∣ 5 * y - 1 := (Nat.pow_dvd_pow 3 (by omega : 9 ≤ r + 1)).trans hternary
      obtain ⟨j, hj⟩ := h9
      have hkj : k = 3 * j := by clear * - hk hj; omega
      rw [hkj]
      omega
  apply triplingAgreement_of_contractingStableTailCovered hp hW (b := b) (x := x) _ hbelow
  exact ⟨r, k, hx, hdiv, triplingContractingStep_atLast hx hdiv hlast, hk, hk7, hbudget⟩

private theorem widthOneStable_phase {q : ℕ} (hprefix : 2 ^ 24 ∣ 5 * q - 1) (hq : 0 < q) :
    q % 8 = 5 := by
  obtain ⟨a, ha⟩ := hprefix
  norm_num at ha
  omega

/-- Both width-one arms reach the contracting pair by explicit shortcut clocks. -/
theorem triplingLowSecondaryWidthOne_stablePrefixLandings {h t w : ℕ}
    (hh : 1 ≤ h) (ht : Odd t) (hw : w = 2 ^ h * t - 1)
    (hprefix : 2 ^ 24 ∣ 5 * (3 ^ h * t) - 1) :
    let x := (3 * (3 ^ h * t) + 1) / 8
    shortcutStep^[h + 3] w = x ∧ shortcutStep^[h + 4] (1 + 2 * w) = 9 * x - 1 := by
  let q := 3 ^ h * t
  let z := (q - 1) / 4
  let x := (3 * q + 1) / 8
  have hqpos : 0 < q := by dsimp only [q]; exact Nat.mul_pos (by positivity) ht.pos
  have hphase : q % 8 = 5 := widthOneStable_phase hprefix hqpos
  have hq : q = 4 * z + 1 := by dsimp only [z]; omega
  have hz : Odd z := Nat.odd_iff.mpr (by omega)
  have hodd : Odd (9 * z + 2) := Nat.odd_iff.mpr (by have := Nat.odd_iff.mp hz; omega)
  have hx : 8 * x = 3 * q + 1 := by dsimp only [x]; omega
  obtain ⟨hupper, hlower⟩ := triplingLowSecondaryWidthOne_oddExit hh ht hw
  change shortcutStep^[h + 1] (1 + 2 * w) = 3 * q - 1 at hupper
  change shortcutStep^[h] w = q - 1 at hlower
  have hl : shortcutStep^[2] (q - 1) = z := by
    rw [show q - 1 = 2 ^ 2 * z by omega]
    exact shortcutFork_halvings 2 z
  have hu : shortcutStep^[2] (3 * q - 1) = 9 * z + 2 := by
    rw [show 3 * q - 1 = 2 + 2 ^ 2 * (3 * z) by omega, shortcutIterate_add_pow,
      show shortcutStep^[2] 2 = 2 by decide, show shortcutSlope 2 2 = 3 by decide]
    ring
  have hl' : shortcutStep z = x := by
    rw [shortcutStep, ite_eq_right (Nat.not_even_iff_odd.mpr hz)]
    omega
  have hu' : shortcutStep (9 * z + 2) = 9 * x - 1 := by
    rw [shortcutStep, ite_eq_right (Nat.not_even_iff_odd.mpr hodd)]
    omega
  have hleft : shortcutStep^[3] (q - 1) = x := by
    change shortcutStep^[2 + 1] (q - 1) = x
    rw [iterate_succ_apply', hl, hl']
  have hright : shortcutStep^[3] (3 * q - 1) = 9 * x - 1 := by
    change shortcutStep^[2 + 1] (3 * q - 1) = 9 * x - 1
    rw [iterate_succ_apply', hu, hu']
  change shortcutStep^[h + 3] w = x ∧ shortcutStep^[h + 4] (1 + 2 * w) = 9 * x - 1
  constructor
  · rw [show h + 3 = 3 + h by omega, iterate_add_apply, hlower, hleft]
  · rw [show h + 4 = 3 + (h + 1) by omega, iterate_add_apply, hupper, hright]

/-- A single divisibility guard closes the short secondary odd run under the
actual parent budget, uniformly in the compatible weight. -/
theorem triplingAgreement_of_lowSecondaryWidthOneStablePrefix {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ x, P x ↔ P (shortcutStep x)) (hW : TriplingRaisedWeightCompatible W)
    {b h t w : ℕ} (hb : 4 ≤ b) (hwb : w ≤ 6 * b) (hh : 1 ≤ h) (hh' : h ≤ 3)
    (ht : Odd t) (hw : w = 2 ^ h * t - 1) (hprefix : 2 ^ 24 ∣ 5 * (3 ^ h * t) - 1)
    (hbelow : TriplingAgreementBelowWith W P b) : P (1 + 2 * w) ↔ P w := by
  let q := 3 ^ h * t
  let x := (3 * q + 1) / 8
  have hqpos : 0 < q := by dsimp only [q]; exact Nat.mul_pos (by positivity) ht.pos
  have hphase : q % 8 = 5 := widthOneStable_phase hprefix hqpos
  have hxeq : 8 * x = 3 * q + 1 := by dsimp only [x]; omega
  have hx : 0 < x := by omega
  have hqscale : 8 * q ≤ 27 * (w + 1) := by
    have htpos := ht.pos
    have he : h = 1 ∨ h = 2 ∨ h = 3 := by omega
    rcases he with rfl | rfl | rfl <;> dsimp only [q] <;> norm_num at hw ⊢ <;> omega
  have hxb : x ≤ 8 * b := by omega
  have hq3 : q % 3 = 0 := by
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hh
    rw [show q = 3 * (3 ^ j * t) by dsimp only [q]; rw [pow_add, pow_one]; ring]
    omega
  change 2 ^ 24 ∣ 5 * q - 1 at hprefix
  obtain ⟨a, ha⟩ := hprefix
  have hpEq : 8 * (2097152 * a) = 5 * q - 1 := by norm_num at ha; omega
  have hxEq : 5 * x - 1 = 3 * (2097152 * a) := by omega
  have hp3 : (2097152 * a) % 3 = 1 := by omega
  have hstart : 8 ^ 7 ∣ 5 * x - 1 := ⟨3 * a, by rw [hxEq]; ring⟩
  have hpair := triplingAgreement_of_stablePrefixAtEightfoldBudget hp hW hx hxb hxEq hp3 hstart hbelow
  have hprefix' : 2 ^ 24 ∣ 5 * (3 ^ h * t) - 1 := ⟨a, ha⟩
  obtain ⟨hl, hu⟩ := triplingLowSecondaryWidthOne_stablePrefixLandings hh ht hw hprefix'
  exact (widthOneStable_label hp hu).trans (hpair.symm.trans (widthOneStable_label hp hl).symm)

/-- The existing exact reference replay supplies the input pair for any
eligible low-clock width-one profile. -/
theorem triplingAgreement_of_lowClockSecondaryWidthOneStablePrefix {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ x, P x ↔ P (shortcutStep x)) (hW : TriplingRaisedWeightCompatible W)
    {d δ g s u v w h t : ℕ} (hd : d < 40) (hδ : δ < 2) (hg : 2 ≤ g) (hg' : g ≤ 4)
    (hv : Odd v) (hupper : 3 ^ (d + 2 + δ) * u = 1 + 2 ^ g * v)
    (hsteps : 3 * v + 1 = 2 ^ (s + 1) * w)
    (hclock : (triplingLowSecondaryProfile d δ g).clock ≤ s + g + 1)
    (hwidth : (triplingLowSecondaryProfile d δ g).length g s = 1)
    (hb : 4 ≤ 2 ^ d * u) (hwb : w ≤ 6 * (2 ^ d * u)) (hh : 1 ≤ h) (hh' : h ≤ 3)
    (ht : Odd t) (hw : w = 2 ^ h * t - 1) (hprefix : 2 ^ 24 ∣ 5 * (3 ^ h * t) - 1)
    (hbelow : TriplingAgreementBelowWith W P (2 ^ d * u)) :
    P (2 ^ d * u) ↔ P (9 * (2 ^ d * u) - 1) := by
  apply (triplingAgreement_iff_lowClockSecondaryWidthOne hp hd hδ hg hg' hv hupper hsteps hclock hwidth).mpr
  exact triplingAgreement_of_lowSecondaryWidthOneStablePrefix hp hW hb hwb hh hh' ht hw hprefix hbelow

#print axioms triplingAgreement_of_stablePrefixAtEightfoldBudget
#print axioms triplingLowSecondaryWidthOne_stablePrefixLandings
#print axioms triplingAgreement_of_lowSecondaryWidthOneStablePrefix
#print axioms triplingAgreement_of_lowClockSecondaryWidthOneStablePrefix

end CollatzConjecture
