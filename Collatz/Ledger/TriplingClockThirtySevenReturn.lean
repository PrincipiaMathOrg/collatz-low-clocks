import Collatz.Ledger.TriplingClockFiftyNineReturn

namespace CollatzConjecture

open Function

set_option maxRecDepth 12000
set_option maxHeartbeats 650000

private theorem clock37Label {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {t x y : ℕ} (h : shortcutStep^[t] x = y) : P x ↔ P y := by
  subst y
  induction t with
  | zero => rfl
  | succ t ih => rw [iterate_succ_apply']; exact ih.trans (hp _)

/-- Two admissible odd ancestors compare any positive start to its scaled
minus-two neighbor. The second helper inherits admissibility from the first. -/
theorem triplingPaidOddAncestorPair {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) {b c k x : ℕ} (hx : 0 < x)
    (hc : 3 * c + 1 = 2 ^ (k + 2) * x) (hmod : c % 9 = 1)
    (hcPrice : W c < W b) (hdPrice : W (2 * c - 1) < W b)
    (hbelow : TriplingAgreementBelowWith W P b) : P x ↔ P (3 * (2 ^ k * x) - 2) := by
  let y := 2 ^ k * x
  let d := 2 * c - 1
  have hy : 0 < y := by dsimp [y]; positivity
  have hcy : 3 * c + 1 = 4 * y := by
    rw [hc, pow_add, show (2 : ℕ) ^ 2 = 4 by decide]
    dsimp [y]
    ring
  have hcPos : 0 < c := by omega
  have hdPos : 0 < d := by dsimp [d]; omega
  have hdMod : d % 9 = 1 := by dsimp [d]; omega
  have hcOdd : ¬ Even c := by rw [Nat.even_iff]; omega
  have hdOdd : ¬ Even d := by rw [Nat.even_iff]; dsimp [d]; omega
  have hcStep : shortcutStep c = 2 * y := by rw [shortcutStep, ite_eq_right hcOdd]; omega
  have hdStep : shortcutStep d = 4 * y - 2 := by
    rw [shortcutStep, ite_eq_right hdOdd]
    dsimp [d]
    omega
  have hstep2 : shortcutStep (4 * y - 2) = 2 * y - 1 := by
    rw [shortcutStep, ite_eq_left (Nat.even_iff.mpr (by omega))]
    omega
  have hstep3 : shortcutStep (2 * y - 1) = 3 * y - 1 := by
    rw [shortcutStep, ite_eq_right (by rw [Nat.even_iff]; omega)]
    omega
  have hleft : P c ↔ P x := by
    rw [hp c, hcStep, show 2 * y = 2 ^ (k + 1) * x by dsimp [y]; rw [pow_succ]; ring]
    exact clock37Label hp (shortcutFork_halvings (k + 1) x)
  have hmid : P (9 * c - 1) ↔ P (3 * y - 1) := by
    rw [show 9 * c - 1 = 2 ^ 2 * (3 * y - 1) by omega]
    exact clock37Label hp (shortcutFork_halvings 2 (3 * y - 1))
  have hdMid : P d ↔ P (3 * y - 1) := by
    rw [hp d, hdStep, hp (4 * y - 2), hstep2, hp (2 * y - 1), hstep3]
  have hright : P (9 * d - 1) ↔ P (3 * y - 2) := by
    rw [show 9 * d - 1 = 2 ^ 3 * (3 * y - 2) by dsimp [d]; omega]
    exact clock37Label hp (shortcutFork_halvings 3 (3 * y - 2))
  exact hleft.symm.trans ((hbelow c hcPos hmod hcPrice).trans (hmid.trans
    (hdMid.symm.trans ((hbelow d hdPos hdMod hdPrice).trans hright))))

private theorem clock37EvenChecked :
    earlySignedCheck ⟨2 ^ 9 * 64650703, 2 ^ 9 * 172186884⟩ ⟨64650703, 172186884⟩
      0 (2, 0) ⟨122, 324⟩
      [⟨8775, 5, 0, 3, false, 0, 3, true⟩,
       ⟨17523, 6, 0, 3, false, 2, 3, true⟩,
       ⟨2190, 3, 0, 1, false, 3, 0, true⟩,
       ⟨280288, 10, 0, 0, false, 3, 10, false⟩,
       ⟨204329971, 10, 6, 0, true, 10, 10, false⟩,
       ⟨4903919380, 13, 7, 0, true, 10, 13, false⟩,
       ⟨90813322, 12, 4, 0, true, 7, 6, false⟩,
       ⟨4484568, 14, 0, 1, false, 10, 12, false⟩,
       ⟨15135418, 11, 3, 0, false, 11, 8, false⟩,
       ⟨1453000132, 16, 4, 0, true, 7, 12, false⟩,
       ⟨9577882, 4, 7, 0, false, 12, 0, false⟩] = true := by decide

private theorem clock37OddChecked :
    earlySignedCheck ⟨2 ^ 9 * 150744145, 2 ^ 9 * 172186884⟩ ⟨150744145, 172186884⟩
      0 (2, 0) ⟨284, 324⟩
      [⟨20439, 5, 0, 3, false, 0, 3, true⟩,
       ⟨40851, 6, 0, 3, false, 2, 3, true⟩,
       ⟨5106, 3, 0, 1, false, 3, 0, true⟩,
       ⟨326763, 9, 0, 2, true, 0, 6, true⟩,
       ⟨653536, 10, 0, 0, false, 2, 3, false⟩,
       ⟨3811422052, 13, 6, 0, false, 9, 12, false⟩,
       ⟨1905711022, 12, 6, 0, false, 10, 9, false⟩,
       ⟨51454197604, 12, 9, 0, true, 10, 10, false⟩,
       ⟨44665102, 5, 7, 0, true, 12, 5, false⟩,
       ⟨211745674, 12, 4, 0, true, 3, 10, false⟩,
       ⟨10456536, 14, 0, 1, false, 10, 12, false⟩,
       ⟨35290810, 11, 3, 0, false, 11, 8, false⟩,
       ⟨3387917764, 16, 4, 0, true, 7, 12, false⟩,
       ⟨22332466, 4, 7, 0, false, 12, 0, false⟩] = true := by decide

/-- Both binary classes use the same translated ancestor pair and the same
suffix. The two intervening short comparisons handle the different parity. -/
theorem triplingClock37_cofactor {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b v : ℕ} (hres : v % 86093442 = 64650703) (hraw : 2 ^ 9 * v ≤ b)
    (hbelow : TriplingAgreementBelowWith W P b) : P ((v + 185099) / 531441) ↔ P v := by
  let t := v / 86093442
  let j := t / 2
  have hv : v = 64650703 + 86093442 * t := by
    rw [← hres]
    exact (Nat.mod_add_div _ _).symm
  by_cases he : t % 2 = 0
  · have hbase : v = 64650703 + 172186884 * j := by dsimp [j]; omega
    have hx : (v + 185099) / 531441 = 122 + 324 * j := by omega
    have hfund : (⟨2 ^ 9 * 64650703, 2 ^ 9 * 172186884⟩ : EarlySignedAffine).value j ≤ b := by
      change 2 ^ 9 * 64650703 + (2 ^ 9 * 172186884) * j ≤ b
      rwa [mul_assoc, ← mul_add, ← hbase]
    have hcmp := earlySignedCheck_sound hp hW clock37EvenChecked j hfund hbelow
    change P (122 + 324 * j) ↔ P (64650703 + 172186884 * j) at hcmp
    rwa [← hx, ← hbase] at hcmp
  · have hbase : v = 150744145 + 172186884 * j := by dsimp [j]; omega
    have hx : (v + 185099) / 531441 = 284 + 324 * j := by omega
    have hfund : (⟨2 ^ 9 * 150744145, 2 ^ 9 * 172186884⟩ : EarlySignedAffine).value j ≤ b := by
      change 2 ^ 9 * 150744145 + (2 ^ 9 * 172186884) * j ≤ b
      rwa [mul_assoc, ← mul_add, ← hbase]
    have hcmp := earlySignedCheck_sound hp hW clock37OddChecked j hfund hbelow
    change P (284 + 324 * j) ↔ P (150744145 + 172186884 * j) at hcmp
    rwa [← hx, ← hbase] at hcmp

theorem triplingAgreement_of_clockThirtySevenReturn {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {d D u v : ℕ} (hguard : 24 ≤ d ∨ (d = 23 ∧ D = 26))
    (hmax : D ≤ 42) (hphase : D = d + 2 ∨ D = d + 3)
    (hshape : 3 ^ D * u = 1 + 2 ^ 37 * v) (hv : Odd v)
    (hadm : (2 ^ d * u) % 9 = 1) (hbelow : TriplingAgreementBelowWith W P (2 ^ d * u)) :
    P (2 ^ d * u) ↔ P (9 * (2 ^ d * u) - 1) := by
  have hres : v % 86093442 = 64650703 :=
    triplingUpperCofactorResidue (m := 16) (r := 64650703) (by omega) (by decide)
      hshape hv (by decide)
  have hcmp := triplingClock37_cofactor hp hW hres
    (triplingUpperClockCofactorPrice (by decide : 9 + 28 ≤ 37) hmax hphase hshape) hbelow
  apply triplingAgreement_of_scaledClockReturn hp hW hguard hphase
    (by decide) (k := 12) (E := 0) (A := 185099) (by decide)
    hshape (by decide) (by decide) (by decide) _ hadm hbelow
  simpa only [pow_zero, one_mul, Nat.add_comm 185099 v, show (3 : ℕ) ^ 12 = 531441 by decide] using hcmp

#print axioms triplingPaidOddAncestorPair
#print axioms triplingClock37_cofactor
#print axioms triplingAgreement_of_clockThirtySevenReturn

end CollatzConjecture
