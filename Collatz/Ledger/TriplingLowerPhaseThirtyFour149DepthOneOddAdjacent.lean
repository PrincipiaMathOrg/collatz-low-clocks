import Collatz.Ledger.TriplingLowerPhaseThirtyFour149DepthOneMinusEight

namespace CollatzConjecture

set_option maxRecDepth 12000
set_option maxHeartbeats 2200000

private theorem width149OddAdjacentPrefixChecked :
    triplingFundedAffineCheck ⟨207146, 1417176⟩ ⟨109115, 746496⟩ (0, 0)
      ⟨51787, 354294⟩ [⟨⟨129322, 884736⟩, true, false, 1, 15⟩,
        ⟨⟨12124, 82944⟩, false, false, 5, 0⟩] = true := by decide

private theorem width149OddAdjacentResidue {y : ℕ} (hodd : Odd y) (hternary : y % 177147 = 51787) :
    y % 354294 = 51787 := by
  have hb : Nat.ModEq 2 y 51787 := Nat.odd_iff.mp hodd
  have ht : Nat.ModEq 177147 y 51787 := hternary
  exact (Nat.modEq_and_modEq_iff_modEq_mul (by decide : Nat.Coprime 2 177147)).mp ⟨hb, ht⟩

/-- On the whole forced odd progression, two protected comparisons reach
the integer reference `(512 * y + 1) / 243`. -/
theorem triplingWidth149_oddAdjacentPrefix {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b y : ℕ} (hodd : Odd y) (hternary : y % 177147 = 51787) (hprice : 4 * y - 2 ≤ b)
    (hbelow : TriplingAgreementBelowWith W P b) : P y ↔ P ((512 * y + 1) / 243) := by
  have hr := width149OddAdjacentResidue hodd hternary
  let j := y / 354294
  have hy : y = 51787 + 354294 * j := by rw [← hr]; exact (Nat.mod_add_div _ _).symm
  have hfinish : (512 * y + 1) / 243 = 109115 + 746496 * j := by rw [hy]; omega
  have hbudget : (⟨207146, 1417176⟩ : EarlySignedAffine).value j ≤ b := by
    change 207146 + 1417176 * j ≤ b
    rw [hy] at hprice
    omega
  have he := triplingAgreement_of_fundedAffineCheck hp hW width149OddAdjacentPrefixChecked hbudget hbelow
  change P (51787 + 354294 * j) ↔ P (109115 + 746496 * j) at he
  rwa [← hy, ← hfinish] at he

private theorem width149OddAdjacentSixChecked :
    triplingFundedAffineCheck ⟨207146, 1417176⟩ ⟨310721, 2125764⟩ (10, 0)
      ⟨109115, 746496⟩ [⟨⟨145486, 995328⟩, false, false, 0, 2⟩] = true := by decide

/-- Before the last parity split, three protected comparisons transport
every forced odd label to its `6y-1` companion. -/
theorem triplingWidth149_oddAdjacentSixReturn {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b y : ℕ} (hodd : Odd y) (hternary : y % 177147 = 51787) (hprice : 4 * y - 2 ≤ b)
    (hbelow : TriplingAgreementBelowWith W P b) : P y ↔ P (6 * y - 1) := by
  refine (triplingWidth149_oddAdjacentPrefix hp hW hodd hternary hprice hbelow).trans ?_
  have hr := width149OddAdjacentResidue hodd hternary
  let j := y / 354294
  have hy : y = 51787 + 354294 * j := by rw [← hr]; exact (Nat.mod_add_div _ _).symm
  have hstart : (512 * y + 1) / 243 = 109115 + 746496 * j := by rw [hy]; omega
  have htarget : 6 * y - 1 = 310721 + 2125764 * j := by rw [hy]; omega
  have hbudget : (⟨207146, 1417176⟩ : EarlySignedAffine).value j ≤ b := by
    change 207146 + 1417176 * j ≤ b
    rw [hy] at hprice
    omega
  have he := triplingAgreement_of_fundedAffineCheck hp hW width149OddAdjacentSixChecked hbudget hbelow
  change P (109115 + 746496 * j) ↔ P (310721 + 2125764 * j) at he
  rwa [← hstart, ← htarget] at he

private theorem width149OddAdjacentOneFreeChecked :
    earlySignedCheck ⟨0, 0⟩ ⟨2, 12⟩ 0 (3, 2) ⟨5, 24⟩ [] = true := by decide

private theorem width149OddAdjacentSevenChecked :
    triplingFundedAffineCheck ⟨3041498, 5668704⟩ ⟨2281124, 4251528⟩ (8, 3)
      ⟨1602107, 2985984⟩ [⟨⟨2703556, 5038848⟩, false, false, 7, 3⟩] = true := by decide

/-- The common protected entry has a light final comparison on `1` modulo
four or `7` modulo eight. -/
theorem triplingAgreement_of_width149OddAdjacentTerminal {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b y : ℕ} (hbinary : y % 4 = 1 ∨ y % 8 = 7) (hternary : y % 177147 = 51787)
    (hprice : 4 * y - 2 ≤ b) (hbelow : TriplingAgreementBelowWith W P b) : P y ↔ P (3 * y - 1) := by
  have hodd : Odd y := Nat.odd_iff.mpr (by omega)
  rcases hbinary with h₄ | h₈
  · refine (triplingWidth149_oddAdjacentSixReturn hp hW hodd hternary hprice hbelow).trans ?_
    let j := y / 4
    have hy : y = 1 + 4 * j := by rw [← h₄]; exact (Nat.mod_add_div _ _).symm
    have hstart : 6 * y - 1 = 5 + 24 * j := by rw [hy]; omega
    have htarget : 3 * y - 1 = 2 + 12 * j := by rw [hy]; omega
    have hzero : (⟨0, 0⟩ : EarlySignedAffine).value j ≤ b := by simp [EarlySignedAffine.value]
    have he := earlySignedCheck_sound hp hW width149OddAdjacentOneFreeChecked j hzero hbelow
    change P (5 + 24 * j) ↔ P (2 + 12 * j) at he
    rwa [← hstart, ← htarget] at he
  · refine (triplingWidth149_oddAdjacentPrefix hp hW hodd hternary hprice hbelow).trans ?_
    have hb : Nat.ModEq 8 y 760375 := h₈
    have ht : Nat.ModEq 177147 y 760375 := hternary
    have hr : y % 1417176 = 760375 :=
      (Nat.modEq_and_modEq_iff_modEq_mul (by decide : Nat.Coprime 8 177147)).mp ⟨hb, ht⟩
    let j := y / 1417176
    have hy : y = 760375 + 1417176 * j := by rw [← hr]; exact (Nat.mod_add_div _ _).symm
    have hstart : (512 * y + 1) / 243 = 1602107 + 2985984 * j := by rw [hy]; omega
    have htarget : 3 * y - 1 = 2281124 + 4251528 * j := by rw [hy]; omega
    have hbudget : (⟨3041498, 5668704⟩ : EarlySignedAffine).value j ≤ b := by
      change 3041498 + 5668704 * j ≤ b
      rw [hy] at hprice
      omega
    have he := triplingAgreement_of_fundedAffineCheck hp hW width149OddAdjacentSevenChecked hbudget hbelow
    change P (1602107 + 2985984 * j) ↔ P (2281124 + 4251528 * j) at he
    rwa [← hstart, ← htarget] at he

/-- On the covered odd adjacent residues, one shortcut on the two original
labels gives the terminal pair in reverse order. -/
theorem triplingAgreement_of_width149OddAdjacentCheckpoint {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b x : ℕ} (hbinary : x % 8 = 1 ∨ x % 16 = 13) (hternary : x % 177147 = 103573)
    (hprice : 2 * x ≤ b) (hbelow : TriplingAgreementBelowWith W P b) : P x ↔ P (x + 1) := by
  let y := (x + 1) / 2
  have hxodd : Odd x := Nat.odd_iff.mpr (by omega)
  have hxnext : Even (x + 1) := Nat.even_iff.mpr (by omega)
  have hbinary' : y % 4 = 1 ∨ y % 8 = 7 := by dsimp only [y]; omega
  have hternary' : y % 177147 = 51787 := by
    have hx := Nat.mod_add_div x 177147
    rw [hternary] at hx
    dsimp only [y]
    omega
  have hprice' : 4 * y - 2 ≤ b := by dsimp only [y]; omega
  have hpair := triplingAgreement_of_width149OddAdjacentTerminal hp hW hbinary' hternary' hprice' hbelow
  have hleft := hp x
  have hright := hp (x + 1)
  rw [show shortcutStep x = 3 * y - 1 by
    rw [shortcutStep, ite_eq_right (Nat.not_even_iff_odd.mpr hxodd)]
    dsimp only [y]
    omega] at hleft
  rw [show shortcutStep (x + 1) = y by rw [shortcutStep, ite_eq_left hxnext]] at hright
  exact hleft.trans (hpair.symm.trans hright.symm)

def TriplingLowerPhaseThirtyFour149DepthOneOddAdjacentCovered (b : ℕ) : Prop :=
  ∃ d D δ u t w x : ℕ, δ ≤ 1 ∧ D + δ = 34 ∧ (D = d + 2 ∨ D = d + 3) ∧
    b = 2 ^ d * u ∧ u = 3 ^ δ + 2 ^ 149 * t ∧ Odd t ∧
    triplingLowerPhaseThirtyFour149Neighbor δ t = 2 * w ∧ 3 * w = 2 * x + 1 ∧
    (x % 8 = 1 ∨ x % 16 = 13)

theorem triplingAgreement_of_lowerPhaseThirtyFour149DepthOneOddAdjacentCovered
    {P : ℕ → Prop} {W : ℕ → ℕ} (hp : ∀ x, P x ↔ P (shortcutStep x))
    (hW : TriplingRaisedWeightCompatible W) {b : ℕ}
    (hc : TriplingLowerPhaseThirtyFour149DepthOneOddAdjacentCovered b)
    (hbelow : TriplingAgreementBelowWith W P b) : P b ↔ P (9 * b - 1) := by
  obtain ⟨d, D, δ, u, t, w, x, hδ, hM, hd, rfl, hu, ht, hR, hshape, hbinary⟩ := hc
  apply triplingAgreement_of_lowerPhaseThirtyFour149DepthOneWithBudget hp hW hδ hM hd hu ht hR hshape _ hbelow
  intro hprice
  exact triplingAgreement_of_width149OddAdjacentCheckpoint hp hW hbinary
    (triplingLowerPhaseThirtyFour149_minusEightResidue hδ hR hshape) hprice hbelow

#print axioms triplingWidth149_oddAdjacentPrefix
#print axioms triplingWidth149_oddAdjacentSixReturn
#print axioms triplingAgreement_of_width149OddAdjacentTerminal
#print axioms triplingAgreement_of_width149OddAdjacentCheckpoint
#print axioms triplingAgreement_of_lowerPhaseThirtyFour149DepthOneOddAdjacentCovered

end CollatzConjecture
