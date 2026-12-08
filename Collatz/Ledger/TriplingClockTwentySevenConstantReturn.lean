import Collatz.Ledger.TriplingClockTwentySevenEarlyShallow
import Collatz.Ledger.TriplingClockTwentyNineAffine

namespace CollatzConjecture

set_option maxRecDepth 12000
set_option maxHeartbeats 2600000

-- The cofactor progression has odd stride. These joins require no extra
-- binary residue or secondary depth to reproduce the signed references.
private theorem clock27ConstantChecked :
    triplingFundedAffineCheck ⟨715087332, 2324522934⟩ ⟨3217892999, 10460353203⟩ (24, 0)
      ⟨1072630999, 3486784401⟩
      [⟨⟨565007275, 1836660096⟩, true, false, 0, 7⟩,
       ⟨⟨282503638, 918330048⟩, true, false, 4, 3⟩,
       ⟨⟨27901594, 90699264⟩, true, false, 5, 8⟩,
       ⟨⟨2449522, 7962624⟩, true, false, 7, 13⟩,
       ⟨⟨418051864, 1358954496⟩, false, false, 2, 11⟩] = true := by decide

/-- Five protected comparisons join the clock-27 cofactor to `3v+2`.
Their strict prices fit below the raw allowance `2v/3`. -/
theorem triplingClock27_constantComparison {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b v : ℕ} (hres : v % 3486784401 = 1072630999) (hprice : 2 * v ≤ 3 * b)
    (hbelow : TriplingAgreementBelowWith W P b) : P v ↔ P (3 * v + 2) := by
  let j := v / 3486784401
  have hv : v = 1072630999 + 3486784401 * j := by
    rw [← hres]
    exact (Nat.mod_add_div v 3486784401).symm
  have hbudget : (⟨715087332, 2324522934⟩ : EarlySignedAffine).value j ≤ b := by
    change 715087332 + 2324522934 * j ≤ b
    rw [hv] at hprice
    omega
  have ht : 3 * v + 2 = 3217892999 + 10460353203 * j := by rw [hv]; omega
  have he := triplingAgreement_of_fundedAffineCheck hp hW clock27ConstantChecked hbudget hbelow
  change P (1072630999 + 3486784401 * j) ↔ P (3217892999 + 10460353203 * j) at he
  rwa [← hv, ← ht] at he

/-- The clock-27 comparison at depth at least thirteen and phase at least
twenty uses the funded twelve-bit drop and the constant cofactor path. -/
theorem triplingAgreement_of_clockTwentySevenConstantReturn {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {d D u v : ℕ} (hd : 13 ≤ d) (hmin : 20 ≤ D) (hmax : D ≤ 42)
    (hD : D = d + 2 ∨ D = d + 3) (hshape : 3 ^ D * u = 1 + 2 ^ 27 * v) (hv : Odd v)
    (hadm : (2 ^ d * u) % 9 = 1) (hbelow : TriplingAgreementBelowWith W P (2 ^ d * u)) :
    P (2 ^ d * u) ↔ P (9 * (2 ^ d * u) - 1) := by
  have hres : v % 3486784401 = 1072630999 :=
    (triplingUpperCofactorResidue (m := 20) (r := 1072630999) hmin (by decide) hshape hv
      (by decide)).of_dvd (by decide : 3486784401 ∣ 2 * 3 ^ 20)
  have hprice := triplingUpperCofactor_budget_of_topProfile (A := 2) (B := 3) hmax hD hshape (by decide)
  have hconnect := triplingClock27_constantComparison hp hW hres hprice hbelow
  apply triplingAgreement_of_twelveBitScaledClockReturn hp hW hd hmax hD (g := 27)
    (by decide) (k := 0) (E := 1) (A := 2) (by decide) hshape (by decide) (by decide) _ hadm hbelow
  simpa only [pow_zero, Nat.div_one, pow_one, Nat.add_comm 2] using hconnect.symm

def TriplingClockTwentySevenConstantCovered (b : ℕ) : Prop :=
  b % 9 = 1 ∧ ∃ d D u v : ℕ, b = 2 ^ d * u ∧ 13 ≤ d ∧ 20 ≤ D ∧ D ≤ 42 ∧
    (D = d + 2 ∨ D = d + 3) ∧ 3 ^ D * u = 1 + 2 ^ 27 * v ∧ Odd v

theorem triplingAgreement_of_clockTwentySevenConstantCovered {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b : ℕ} (h : TriplingClockTwentySevenConstantCovered b)
    (hbelow : TriplingAgreementBelowWith W P b) : P b ↔ P (9 * b - 1) := by
  obtain ⟨hadm, d, D, u, v, rfl, hd, hmin, hmax, hD, hshape, hv⟩ := h
  exact triplingAgreement_of_clockTwentySevenConstantReturn hp hW hd hmin hmax hD hshape hv hadm hbelow

#print axioms triplingClock27_constantComparison
#print axioms triplingAgreement_of_clockTwentySevenConstantReturn
#print axioms triplingAgreement_of_clockTwentySevenConstantCovered

end CollatzConjecture
