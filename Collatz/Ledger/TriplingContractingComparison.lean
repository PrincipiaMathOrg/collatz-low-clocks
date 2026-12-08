import Collatz.Ledger.TriplingLowSecondaryShortClosure
import Collatz.Ledger.TriplingPhaseSixThreeHighGap

namespace CollatzConjecture

open Function

def triplingContractingStep (x : ℕ) : ℕ := (3 * x + 1) / 8

private theorem contractingLabel {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {k a b : ℕ} (h : shortcutStep^[k] a = b) : P a ↔ P b := by
  subst b
  induction k with
  | zero => rfl
  | succ k ih => rw [iterate_succ_apply']; exact ih.trans (hp _)

private theorem contractingStep_shape {x : ℕ} (hx : x % 8 = 5) :
    x = 5 + 8 * (x / 8) ∧ triplingContractingStep x = 2 + 3 * (x / 8) := by
  have he : x = 5 + 8 * (x / 8) := by omega
  refine ⟨he, ?_⟩
  change (3 * x + 1) / 8 = 2 + 3 * (x / 8)
  omega

/-- The free return preserves the comparison and consumes three powers of
two in the signed coordinate `5x - 1`. -/
theorem triplingContractingStep_metric {x : ℕ} (hx : x % 8 = 5) :
    0 < triplingContractingStep x ∧ triplingContractingStep x < x ∧
      8 * (5 * triplingContractingStep x - 1) = 3 * (5 * x - 1) := by
  obtain ⟨he, hf⟩ := contractingStep_shape hx
  omega

theorem triplingAgreement_iff_contractingStep {P : ℕ → Prop}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) {x : ℕ} (hx : x % 8 = 5) :
    (P x ↔ P (9 * x - 1)) ↔
      (P (triplingContractingStep x) ↔ P (9 * triplingContractingStep x - 1)) := by
  have hf := (contractingStep_shape hx).2
  have hL : shortcutStep^[3] x = triplingContractingStep x := by
    rw [hf, show x = 5 + 2 ^ 3 * (x / 8) by omega, shortcutIterate_add_pow,
      show shortcutStep^[3] 5 = 2 by decide, show shortcutSlope 3 5 = 3 by decide] <;> omega
  have hR : shortcutStep^[3] (9 * x - 1) = 9 * triplingContractingStep x - 1 := by
    rw [show 9 * x - 1 = 44 + 2 ^ 3 * (9 * (x / 8)) by omega, shortcutIterate_add_pow,
      show shortcutStep^[3] 44 = 17 by decide, show shortcutSlope 3 44 = 3 by decide]
    rw [hf]
    omega
  exact iff_congr (contractingLabel hp hL) (contractingLabel hp hR)

/-- One certified block of three dyadic digits buys each successive
strictly contracting free return. There is no fixed replay horizon. -/
theorem triplingAgreement_iff_contractingSteps {P : ℕ → Prop}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) {x r : ℕ} (hx : 0 < x)
    (hdiv : 8 ^ r ∣ 5 * x - 1) :
    (P x ↔ P (9 * x - 1)) ↔
      (P (triplingContractingStep^[r] x) ↔ P (9 * triplingContractingStep^[r] x - 1)) := by
  induction r generalizing x with
  | zero => rfl
  | succ r ih =>
    obtain ⟨m, hm⟩ := hdiv
    have he : 5 * x - 1 = 8 * (8 ^ r * m) := by rw [hm, pow_succ]; ring
    have hmod : x % 8 = 5 := by omega
    obtain ⟨hy, _, hmetric⟩ := triplingContractingStep_metric hmod
    have hdiv' : 8 ^ r ∣ 5 * triplingContractingStep x - 1 := by
      refine ⟨3 * m, ?_⟩
      apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 8)
      rw [hmetric, he]
      ring
    exact (triplingAgreement_iff_contractingStep hp hmod).trans
      (by simpa only [iterate_succ_apply] using ih hy hdiv')

/-- The first contraction sends every input in the ternary class two to
the comparison class two modulo nine. -/
theorem triplingContractingStep_mod {x : ℕ} (hx : x % 8 = 5) (h3 : x % 3 = 2) :
    triplingContractingStep x % 9 = 2 := by
  obtain ⟨he, hf⟩ := contractingStep_shape hx
  omega

/-- At an even exit, one admissible half reaches a free negative phase. -/
theorem triplingAgreement_of_contractingEvenExit {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) {b x d u : ℕ} (hu : Odd u)
    (hx : x = 2 * (2 ^ d * u)) (hadm : (2 ^ d * u) % 9 = 1)
    (hphase : (3 ^ d * u) % 4 = 3) (hprice : W (2 ^ d * u) < W b)
    (hbelow : TriplingAgreementBelowWith W P b) : P x ↔ P (9 * x - 1) := by
  let c := 2 ^ d * u
  let y := 9 * (3 ^ d * u)
  have huPos := hu.pos
  have hc : 0 < c := by dsimp [c]; positivity
  have hpay := hbelow c hc hadm hprice
  have hL : P x ↔ P c := by
    rw [hx]
    exact contractingLabel hp (shortcutFork_halvings 1 c)
  have hQ : P (9 * c - 1) ↔ P (y - 1) := by
    have h := adaptive_odd_shift d (9 * u) (by positivity : 0 < 9 * u)
    rw [show 2 ^ d * (9 * u) = 9 * c by dsimp [c]; ring,
      show 3 ^ d * (9 * u) = y by dsimp [y]; ring] at h
    exact contractingLabel hp h
  have hR : P (9 * x - 1) ↔ P (3 * y - 1) := by
    have h := adaptive_odd_shift (d + 1) (9 * u) (by positivity : 0 < 9 * u)
    rw [show 2 ^ (d + 1) * (9 * u) = 9 * x by rw [hx, pow_succ]; ring,
      show 3 ^ (d + 1) * (9 * u) = 3 * y by rw [pow_succ]; dsimp [y]; ring] at h
    exact contractingLabel hp h
  have hy : y % 4 = 3 := by dsimp [y]; omega
  exact hL.trans (hpay.trans (hQ.trans ((adaptive_free_phase hp hy).trans hR.symm)))

/-- The same inexpensive even exit works following any number of contractions. -/
theorem triplingAgreement_of_contractingReturn {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) {b x r d u : ℕ}
    (hx : 0 < x) (hdiv : 8 ^ r ∣ 5 * x - 1) (hu : Odd u)
    (htarget : triplingContractingStep^[r] x = 2 * (2 ^ d * u))
    (hadm : (2 ^ d * u) % 9 = 1) (hphase : (3 ^ d * u) % 4 = 3)
    (hprice : W (2 ^ d * u) < W b) (hbelow : TriplingAgreementBelowWith W P b) :
    P x ↔ P (9 * x - 1) := by
  exact (triplingAgreement_iff_contractingSteps hp hx hdiv).mpr
    (triplingAgreement_of_contractingEvenExit hp hu htarget hadm hphase hprice hbelow)

/-- The other odd residue at the end of the contraction gives the same
mixed endpoints as the denominator-five bridge. -/
theorem triplingAgreement_iff_contractingMixedExit {P : ℕ → Prop}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (k : ℕ) :
    (P (4 * k + 3) ↔ P (9 * (4 * k + 3) - 1)) ↔
      (P (9 * k + 8) ↔ P (3 * (9 * k + 8) - 4)) := by
  have hL : shortcutStep^[2] (4 * k + 3) = 9 * k + 8 := by
    rw [show 4 * k + 3 = 3 + 2 ^ 2 * k by ring, shortcutIterate_add_pow,
      show shortcutStep^[2] 3 = 8 by decide, show shortcutSlope 2 3 = 9 by decide]
    omega
  have hR : shortcutStep^[2] (9 * (4 * k + 3) - 1) = 3 * (9 * k + 8) - 4 := by
    rw [show 9 * (4 * k + 3) - 1 = 26 + 2 ^ 2 * (9 * k) by omega, shortcutIterate_add_pow,
      show shortcutStep^[2] 26 = 20 by decide, show shortcutSlope 2 26 = 3 by decide]
    omega
  exact iff_congr (contractingLabel hp hL) (contractingLabel hp hR)

/-- At the last odd residue the two endpoints differ by one. -/
theorem triplingAgreement_iff_contractingAdjacentExit {P : ℕ → Prop}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (k : ℕ) :
    (P (8 * k + 1) ↔ P (9 * (8 * k + 1) - 1)) ↔
      (P (9 * k + 2) ↔ P (9 * k + 1)) := by
  have hL : shortcutStep^[3] (8 * k + 1) = 9 * k + 2 := by
    rw [show 8 * k + 1 = 1 + 2 ^ 3 * k by ring, shortcutIterate_add_pow,
      show shortcutStep^[3] 1 = 2 by decide, show shortcutSlope 3 1 = 9 by decide]
    omega
  have hR : shortcutStep^[3] (9 * (8 * k + 1) - 1) = 9 * k + 1 := by
    rw [show 9 * (8 * k + 1) - 1 = 8 + 2 ^ 3 * (9 * k) by omega, shortcutIterate_add_pow,
      show shortcutStep^[3] 8 = 1 by decide, show shortcutSlope 3 8 = 1 by decide]
    omega
  exact iff_congr (contractingLabel hp hL) (contractingLabel hp hR)

/-- The inexpensive terminal comparison can be paid at the same parent
throughout the contraction. -/
def TriplingContractingReturnCovered (b x : ℕ) : Prop :=
  ∃ r d u : ℕ, 0 < x ∧ 8 ^ r ∣ 5 * x - 1 ∧ Odd u ∧
    triplingContractingStep^[r] x = 2 * (2 ^ d * u) ∧ (2 ^ d * u) % 9 = 1 ∧
    (3 ^ d * u) % 4 = 3 ∧ TriplingLowSecondaryQuarterFits b (2 ^ d * u)

theorem triplingAgreement_of_contractingReturnCovered {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b x : ℕ} (h : TriplingContractingReturnCovered b x)
    (hbelow : TriplingAgreementBelowWith W P b) : P x ↔ P (9 * x - 1) := by
  obtain ⟨r, d, u, hx, hdiv, hu, htarget, hadm, hphase, hbudget⟩ := h
  exact triplingAgreement_of_contractingReturn hp hx hdiv hu htarget hadm hphase
    (triplingLowSecondaryQuarterFits_price hW hbudget) hbelow

/-- Clock two at depth zero and phase two reaches the comparison without a
paid entry. The normalized base runs through the entire displayed progression. -/
theorem triplingAgreement_iff_contractingClockTwoDepthZero {P : ℕ → Prop}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (k : ℕ) :
    (P (37 + 72 * k) ↔ P (9 * (37 + 72 * k) - 1)) ↔
      (P (14 + 27 * k) ↔ P (9 * (14 + 27 * k) - 1)) := by
  have hL : shortcutStep^[3] (37 + 72 * k) = 14 + 27 * k := by
    rw [show 72 * k = 2 ^ 3 * (9 * k) by ring, shortcutIterate_add_pow,
      show shortcutStep^[3] 37 = 14 by decide, show shortcutSlope 3 37 = 3 by decide]
    ring
  have hR : shortcutStep^[3] (9 * (37 + 72 * k) - 1) = 9 * (14 + 27 * k) - 1 := by
    rw [show 9 * (37 + 72 * k) - 1 = 332 + 2 ^ 3 * (81 * k) by omega,
      shortcutIterate_add_pow, show shortcutStep^[3] 332 = 125 by decide,
      show shortcutSlope 3 332 = 3 by decide]
    omega
  exact iff_congr (contractingLabel hp hL) (contractingLabel hp hR)

/-- Clock four at depth zero and phase two reaches the comparison by buying
one entry, whose two ordinary landings swap the target arms. -/
theorem triplingAgreement_of_contractingClockFourDepthZero {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (k : ℕ)
    (hprice : W (55 + 216 * k) < W (73 + 288 * k))
    (hpair : P (62 + 243 * k) ↔ P (9 * (62 + 243 * k) - 1))
    (hbelow : TriplingAgreementBelowWith W P (73 + 288 * k)) :
    P (73 + 288 * k) ↔ P (9 * (73 + 288 * k) - 1) := by
  have hL : shortcutStep^[2] (73 + 288 * k) = 55 + 216 * k := by
    rw [show 288 * k = 2 ^ 2 * (72 * k) by ring, shortcutIterate_add_pow,
      show shortcutStep^[2] 73 = 55 by decide, show shortcutSlope 2 73 = 3 by decide]
    ring
  have hM : shortcutStep^[3] (9 * (55 + 216 * k) - 1) = 9 * (62 + 243 * k) - 1 := by
    rw [show 9 * (55 + 216 * k) - 1 = 494 + 2 ^ 3 * (243 * k) by omega,
      shortcutIterate_add_pow, show shortcutStep^[3] 494 = 557 by decide,
      show shortcutSlope 3 494 = 9 by decide]
    omega
  have hR : shortcutStep^[5] (9 * (73 + 288 * k) - 1) = 62 + 243 * k := by
    rw [show 9 * (73 + 288 * k) - 1 = 656 + 2 ^ 5 * (81 * k) by omega,
      shortcutIterate_add_pow, show shortcutStep^[5] 656 = 62 by decide,
      show shortcutSlope 5 656 = 3 by decide]
    ring
  have hpay := hbelow (55 + 216 * k) (by omega) (by omega) hprice
  exact (contractingLabel hp hL).trans (hpay.trans ((contractingLabel hp hM).trans
    (hpair.symm.trans (contractingLabel hp hR).symm)))

def TriplingLowClockContractingEntry (terminal : ℕ → ℕ → Prop) (b : ℕ) : Prop :=
  (∃ k : ℕ, b = 37 + 72 * k ∧ terminal b (14 + 27 * k)) ∨
  (∃ k : ℕ, b = 73 + 288 * k ∧ TriplingLowSecondaryQuarterFits b (55 + 216 * k) ∧
    terminal b (62 + 243 * k)) ∨
  ∃ d u v z : ℕ, b = 2 ^ d * u ∧ (d = 3 ∨ d = 4) ∧ 729 * u = 1 + 8 * v ∧ Odd v ∧
    shortcutStep v = 8 * (6 * z + 1) ∧ Odd z ∧ terminal b (shortcutStep z)

theorem triplingAgreement_of_lowClockContractingEntry {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {terminal : ℕ → ℕ → Prop}
    (hterminal : ∀ {b x : ℕ}, terminal b x → TriplingAgreementBelowWith W P b → (P x ↔ P (9 * x - 1)))
    {b : ℕ} (hadm : b % 9 = 1) (h : TriplingLowClockContractingEntry terminal b)
    (hbelow : TriplingAgreementBelowWith W P b) : P b ↔ P (9 * b - 1) := by
  rcases h with ⟨k, rfl, hpair⟩ | ⟨k, rfl, hprice, hpair⟩ |
    ⟨d, u, v, z, rfl, hd, hshape, hv, hexit, hz, hpair⟩
  · exact (triplingAgreement_iff_contractingClockTwoDepthZero hp k).mpr (hterminal hpair hbelow)
  · exact triplingAgreement_of_contractingClockFourDepthZero hp k
      (triplingLowSecondaryQuarterFits_price hW hprice) (hterminal hpair hbelow) hbelow
  · apply triplingAgreement_of_phaseSixLengthThree_of_gap hp hW hd hadm hshape hv hexit _ hbelow
    intro _ _
    have ho : Odd (9 * z + 2) := by rw [Nat.odd_iff]; have := Nat.odd_iff.mp hz; omega
    have hR : shortcutStep (9 * z + 2) = 9 * shortcutStep z - 1 := by
      simp only [shortcutStep, ite_eq_right (Nat.not_even_iff_odd.mpr ho),
        ite_eq_right (Nat.not_even_iff_odd.mpr hz)]
      have := Nat.odd_iff.mp hz
      omega
    have hRight := hp (9 * z + 2)
    rw [hR] at hRight
    exact (hp z).trans ((hterminal hpair hbelow).trans hRight.symm)

def TriplingLowClockContractingCovered (b : ℕ) : Prop :=
  TriplingLowClockContractingEntry TriplingContractingReturnCovered b

theorem triplingAgreement_of_lowClockContractingCovered {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b : ℕ} (hadm : b % 9 = 1) (h : TriplingLowClockContractingCovered b)
    (hbelow : TriplingAgreementBelowWith W P b) : P b ↔ P (9 * b - 1) :=
  triplingAgreement_of_lowClockContractingEntry hp hW
    (fun hpair hbelow => triplingAgreement_of_contractingReturnCovered hp hW hpair hbelow) hadm h hbelow

#print axioms triplingContractingStep_metric
#print axioms triplingAgreement_iff_contractingStep
#print axioms triplingAgreement_iff_contractingSteps
#print axioms triplingContractingStep_mod
#print axioms triplingAgreement_of_contractingEvenExit
#print axioms triplingAgreement_of_contractingReturn
#print axioms triplingAgreement_iff_contractingMixedExit
#print axioms triplingAgreement_iff_contractingAdjacentExit
#print axioms triplingAgreement_of_contractingReturnCovered
#print axioms triplingAgreement_iff_contractingClockTwoDepthZero
#print axioms triplingAgreement_of_contractingClockFourDepthZero
#print axioms triplingAgreement_of_lowClockContractingEntry
#print axioms triplingAgreement_of_lowClockContractingCovered

end CollatzConjecture
