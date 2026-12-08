import Collatz.Ledger.TriplingClockSixtyOneReturn

namespace CollatzConjecture

open Function

set_option maxRecDepth 10000
set_option maxHeartbeats 4500000

abbrev TriplingScaledClockReplay (m g k E A : ℕ) (a : ℤ) : Prop :=
  (shortcutRationalNumeratorStep ((3 : ℤ) ^ m))^[g] a = 3 ^ (m - k) * (A : ℤ) ∧
  shortcutRationalOddCount ((3 : ℤ) ^ m) g a = m - k + E

private theorem scaledClockLabel {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {g x y : ℕ} (h : shortcutStep^[g] x = y) : P x ↔ P y := by
  subst y
  induction g with
  | zero => rfl
  | succ g ih => rw [iterate_succ_apply']; exact ih.trans (hp _)

/-- A checked scaled landing and an affordable label comparison discharge the
same clock at every depth that funds the drop, and in the direct phase-26 replay. -/
theorem triplingAgreement_of_scaledClockReturn {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {d D u v g k E A : ℕ} (hguard : 24 ≤ d ∨ (d = 23 ∧ D = 26))
    (hphase : D = d + 2 ∨ D = d + 3) (hg : 2 ≤ g) (hk : k ≤ 24)
    (hshape : 3 ^ D * u = 1 + 2 ^ g * v)
    (htwo : TriplingScaledClockReplay 24 g k E A (1 - 3 ^ 24))
    (hthree : TriplingScaledClockReplay 25 g k E A (1 - 3 ^ 25))
    (hshallow : TriplingScaledClockReplay 26 g k E A 1)
    (hconnect : P ((A + 3 ^ E * v) / 3 ^ k) ↔ P v) (hadm : (2 ^ d * u) % 9 = 1)
    (hbelow : TriplingAgreementBelowWith W P (2 ^ d * u)) :
    P (2 ^ d * u) ↔ P (9 * (2 ^ d * u) - 1) := by
  have hu : 0 < u := by
    apply Nat.pos_of_ne_zero
    intro hz
    rw [hz, mul_zero] at hshape
    exact (Nat.ne_of_lt (show 0 < 1 + 2 ^ g * v by positivity)) hshape
  have hleft := scaledClockLabel hp (shortcutFork_halvings d u)
  have hright := triplingUpperHalving_upperLabel hp hu hg hphase hshape
  have hlandOfScaled {x : ℕ} (h : 3 ^ k * shortcutStep^[g] x = A + 3 ^ E * v) :
      shortcutStep^[g] x = (A + 3 ^ E * v) / 3 ^ k := by
    rw [← h, Nat.mul_div_cancel_left _ (by positivity : 0 < (3 : ℕ) ^ k)]
  refine hleft.trans ((?_ : P u ↔ P ((A + 3 ^ E * v) / 3 ^ k)).trans (hconnect.trans hright.symm))
  rcases hguard with hd | ⟨rfl, rfl⟩
  · let e := d - 24
    let c := 2 ^ e * u
    have he : e + 24 = d := by dsimp [e]; omega
    have hbudget : W c < W (2 ^ d * u) := triplingCofactor_budget_of_largeDrop
      (show 2 ^ d * u = 2 ^ (e + 24) * u by rw [he]) rfl hu (by decide)
      (hW.2.1 c) ((extendedTriplingWeight_ge _).trans (hW.1 _))
    have hm := (show Nat.ModEq 9 (2 ^ 24) 1 by decide).mul_right c
    have hn : 2 ^ 24 * c = 2 ^ d * u := by
      dsimp only [c]
      rw [← mul_assoc, ← pow_add, Nat.add_comm 24 e, he]
    rw [hn, one_mul] at hm
    change (2 ^ d * u) % 9 = c % 9 at hm
    have hpaid := hbelow c (by dsimp [c]; positivity) (hm.symm.trans hadm) hbudget
    have hnorm := (triplingCofactor_normalized hp (d := e) rfl hu).mp hpaid
    have hland : 3 ^ k * shortcutStep^[g] (3 ^ (e + 2) * u - 1) = A + 3 ^ E * v := by
      rcases hphase with h | h
      · exact triplingDepthDrop_scaledLanding (m := 24) (e := e) hk (by omega) hshape htwo.1 htwo.2
      · exact triplingDepthDrop_scaledLanding (m := 25) (e := e) (by omega) (by omega) hshape hthree.1 hthree.2
    exact hnorm.trans (scaledClockLabel hp (hlandOfScaled hland))
  · have hx : (3 : ℤ) ^ 26 * (u : ℤ) = 1 + 2 ^ (g + 0) * (v : ℤ) := by exact_mod_cast hshape
    have hland := triplingRationalReplay_scaled (by omega : k ≤ 26) hx hshallow.1 hshallow.2
    exact scaledClockLabel hp (hlandOfScaled hland)

/-- An odd representative of the forced ternary residue determines the
cofactor modulo twice the chosen ternary power. -/
theorem triplingUpperCofactorResidue {D u v g m r : ℕ} (hm : m ≤ D)
    (hseed : (1 + 2 ^ g * r) % (3 ^ m) = 0) (hshape : 3 ^ D * u = 1 + 2 ^ g * v)
    (hv : Odd v) (hr : Odd r) : Nat.ModEq (2 * 3 ^ m) v r := by
  have hd : (3 : ℕ) ^ m ∣ 3 ^ D * u := (Nat.pow_dvd_pow 3 hm).trans (dvd_mul_right _ _)
  have hsum : Nat.ModEq ((3 : ℕ) ^ m) (1 + 2 ^ g * v) (1 + 2 ^ g * r) := by
    change (1 + 2 ^ g * v) % (3 ^ m) = (1 + 2 ^ g * r) % (3 ^ m)
    rw [← hshape, Nat.mod_eq_zero_of_dvd hd, hseed]
  have hc : Nat.Coprime (3 ^ m) (2 ^ g) := ((by decide : Nat.Coprime 3 2).pow_left m).pow_right g
  have ht := (Nat.ModEq.add_left_cancel' 1 hsum).cancel_left_of_coprime hc
  have ho : Nat.ModEq 2 v r := (Nat.odd_iff.mp hv).trans (Nat.odd_iff.mp hr).symm
  exact (Nat.modEq_and_modEq_iff_modEq_mul ((by decide : Nat.Coprime 2 3).pow_right m)).mp ⟨ho, ht⟩

private theorem clock59Checked :
    earlySignedCheck ⟨2 ^ 27 * 1339, 2 ^ 27 * 1458⟩ ⟨1339, 1458⟩ 0 (8, 1)
      ⟨149, 162⟩ [⟨171396, 8, 0, 4, false, 0, 7, true⟩] = true := by decide

theorem triplingClock59_adjacent {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b v : ℕ} (hres : v % 1458 = 1339) (hraw : 2 ^ 27 * v ≤ b)
    (hbelow : TriplingAgreementBelowWith W P b) : P ((v + 2) / 9) ↔ P v := by
  let k := v / 1458
  have hv : v = 1339 + 1458 * k := by rw [← hres]; exact (Nat.mod_add_div _ _).symm
  have hl : (v + 2) / 9 = 149 + 162 * k := by rw [hv]; omega
  have hcost : (⟨2 ^ 27 * 1339, 2 ^ 27 * 1458⟩ : EarlySignedAffine).value k ≤ b := by
    change 2 ^ 27 * 1339 + (2 ^ 27 * 1458) * k ≤ b
    rw [mul_assoc, ← mul_add, ← hv]
    exact hraw
  have hcore := earlySignedCheck_sound hp hW clock59Checked k hcost hbelow
  change P (149 + 162 * k) ↔ P (1339 + 1458 * k) at hcore
  rwa [← hl, ← hv] at hcore

theorem triplingAgreement_of_clockFiftyNineReturn {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {d D u v : ℕ} (hguard : 24 ≤ d ∨ (d = 23 ∧ D = 26))
    (hmax : D ≤ 42) (hphase : D = d + 2 ∨ D = d + 3)
    (hshape : 3 ^ D * u = 1 + 2 ^ 59 * v) (hv : Odd v) (hadm : (2 ^ d * u) % 9 = 1)
    (hbelow : TriplingAgreementBelowWith W P (2 ^ d * u)) :
    P (2 ^ d * u) ↔ P (9 * (2 ^ d * u) - 1) := by
  have hres : v % 1458 = 1339 := by
    exact triplingUpperCofactorResidue (m := 6) (r := 1339) (by omega) (by decide) hshape hv (by decide)
  have hadj := triplingClock59_adjacent hp hW hres
    (triplingUpperClockCofactorPrice (by decide : 27 + 28 ≤ 59) hmax hphase hshape) hbelow
  apply triplingAgreement_of_scaledClockReturn hp hW hguard hphase (by decide) (k := 2) (E := 0)
    (A := 2) (by decide) hshape (by decide) (by decide) (by decide) _ hadm hbelow
  simpa only [pow_zero, one_mul, Nat.add_comm 2 v, show (3 : ℕ) ^ 2 = 9 by decide] using hadj

#print axioms triplingAgreement_of_scaledClockReturn
#print axioms triplingUpperCofactorResidue
#print axioms triplingClock59_adjacent
#print axioms triplingAgreement_of_clockFiftyNineReturn

end CollatzConjecture
