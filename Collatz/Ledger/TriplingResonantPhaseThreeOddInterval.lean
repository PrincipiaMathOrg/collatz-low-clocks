import Collatz.Ledger.TriplingResonantPhaseThreeInterval

namespace CollatzConjecture

open Function

/-- An odd cofactor gives one more even step on the upper arm and a further
positive cycle on the lower arm. -/
theorem triplingOneCenteredOddInterval_replay {m j : ℕ} (hj : Odd j) :
    let c := 1 + 2 ^ (2 * m + 3) * j
    shortcutStep^[2 + 2 * m] c = 1 + 6 * 3 ^ m * j ∧
      shortcutStep^[1 + (2 * m + 3)] (9 * c - 1) = (1 + 9 * 3 ^ m * j) / 2 := by
  dsimp only
  obtain ⟨hl, hr⟩ := triplingOneCenteredInterval_replay m j
  constructor
  · rw [iterate_add_apply, hl,
      show (1 + 8 * 3 ^ m * j : ℕ) = 1 + 2 ^ 2 * (2 * 3 ^ m * j) by ring,
      shortcutIterate_add_pow, show shortcutStep^[2] 1 = 1 by decide,
      show shortcutSlope 2 1 = 3 by decide]
    ring
  · have hx := Nat.odd_iff.mp (((by decide : Odd (3 : ℕ)).pow).mul hj : Odd (3 ^ m * j))
    have heven : Even (1 + 9 * 3 ^ m * j) := by
      rw [mul_assoc, Nat.even_iff]
      omega
    rw [iterate_add_apply, hr, iterate_one, shortcutStep, ite_eq_left heven]

/-- The odd-cofactor correction uses the lower endpoint as the price bound. -/
theorem triplingAgreement_of_oneCenteredOddIntervalPrice {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b m j : ℕ} (hj : Odd j) (hprice : 64 * (1 + 6 * 3 ^ m * j) < W b)
    (hbelow : TriplingAgreementBelowWith W P b) :
    let c := 1 + 2 ^ (2 * m + 3) * j
    P c ↔ P (9 * c - 1) := by
  dsimp only
  obtain ⟨hl, hr⟩ := triplingOneCenteredOddInterval_replay (m := m) hj
  have hjpos : 0 < j := by obtain ⟨k, rfl⟩ := hj; omega
  have hx : 0 < 3 ^ m * j := by positivity
  have hu : 0 < (1 + 9 * 3 ^ m * j) / 2 := by rw [mul_assoc]; omega
  have hle : (1 + 9 * 3 ^ m * j) / 2 ≤ 1 + 6 * 3 ^ m * j := by
    rw [mul_assoc, mul_assoc 6]
    omega
  exact triplingAgreement_of_replayedInterval64 hp hW hl hr
    (by positivity) hu (by rwa [max_eq_left hle]) hbelow

theorem triplingAgreement_of_resonantPhaseThreeOddIntervalWithPrice {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {d m j : ℕ} (hd : d = 0 ∨ d = 1) (hj : Odd j)
    (hprice : 64 * (1 + 54 * 3 ^ m * j) < W (2 ^ d * (3 + 32 * (2 ^ (2 * m + 3) * j))))
    (hbelow : TriplingAgreementBelowWith W P (2 ^ d * (3 + 32 * (2 ^ (2 * m + 3) * j)))) :
    P (2 ^ d * (3 + 32 * (2 ^ (2 * m + 3) * j))) ↔
      P (9 * (2 ^ d * (3 + 32 * (2 ^ (2 * m + 3) * j))) - 1) := by
  obtain ⟨hl, hr⟩ := triplingResonantPhaseThree_labels hp hd (2 ^ (2 * m + 3) * j)
  have h9 : Odd (9 * j) := (by decide : Odd (9 : ℕ)).mul hj
  have hfee : 64 * (1 + 6 * 3 ^ m * (9 * j)) <
      W (2 ^ d * (3 + 32 * (2 ^ (2 * m + 3) * j))) := by
    rw [show 6 * 3 ^ m * (9 * j) = 54 * 3 ^ m * j by ring]
    exact hprice
  have hjoin := triplingAgreement_of_oneCenteredOddIntervalPrice hp hW h9 hfee hbelow
  dsimp only at hjoin
  rw [show 2 ^ (2 * m + 3) * (9 * j) = 9 * (2 ^ (2 * m + 3) * j) by ring] at hjoin
  exact hl.trans (hjoin.trans hr.symm)

private theorem oddInterval_coefficient_extend {d m : ℕ}
    (h : 64 + 64 * (54 * 3 ^ m) ≤ 2 ^ d * (32 * 2 ^ (2 * m + 3))) :
    64 + 64 * (54 * 3 ^ (m + 1)) ≤ 2 ^ d * (32 * 2 ^ (2 * (m + 1) + 3)) := by
  have hL : 64 + 64 * (54 * 3 ^ (m + 1)) ≤ 4 * (64 + 64 * (54 * 3 ^ m)) := by
    rw [pow_succ, show 64 * (54 * (3 ^ m * 3)) = 3 * (64 * (54 * 3 ^ m)) by ring]
    omega
  have hR : 4 * (2 ^ d * (32 * 2 ^ (2 * m + 3))) = 2 ^ d * (32 * 2 ^ (2 * (m + 1) + 3)) := by
    rw [show 2 * (m + 1) + 3 = (2 * m + 3) + 2 by omega, pow_add]
    ring
  rw [← hR]
  exact hL.trans (Nat.mul_le_mul_left 4 h)

private theorem oddInterval_coefficient_of_le {d k m : ℕ} (hm : k ≤ m)
    (h : 64 + 64 * (54 * 3 ^ k) ≤ 2 ^ d * (32 * 2 ^ (2 * k + 3))) :
    64 + 64 * (54 * 3 ^ m) ≤ 2 ^ d * (32 * 2 ^ (2 * m + 3)) := by
  obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le hm
  clear hm
  induction a with
  | zero => simpa using h
  | succ a ha => simpa only [Nat.add_succ] using oddInterval_coefficient_extend ha

private theorem oddInterval_unitPrice {d m j : ℕ} (hj : 0 < j)
    (hs : 64 + 64 * (54 * 3 ^ m) ≤ 2 ^ d * (32 * 2 ^ (2 * m + 3))) :
    64 * (1 + 54 * 3 ^ m * j) < 2 ^ d * (3 + 32 * (2 ^ (2 * m + 3) * j)) := by
  have hpos : 0 < (2 : ℕ) ^ d * 3 := by positivity
  have h64 : 64 ≤ 64 * j := by simpa using Nat.mul_le_mul_left 64 hj
  have hbudget := Nat.mul_le_mul_right j hs
  rw [Nat.add_mul] at hbudget
  rw [show 64 * (1 + 54 * 3 ^ m * j) = 64 + 64 * (54 * 3 ^ m) * j by ring,
    show 2 ^ d * (3 + 32 * (2 ^ (2 * m + 3) * j)) =
      2 ^ d * 3 + (2 ^ d * (32 * 2 ^ (2 * m + 3))) * j by ring]
  omega

/-- Odd exact widths starting at 23 and 17 are payable at the respective raw prices. -/
def TriplingResonantPhaseThreeOddIntervalCovered (b : ℕ) : Prop :=
  ∃ d m j : ℕ, Odd j ∧ b = 2 ^ d * (3 + 32 * (2 ^ (2 * m + 3) * j)) ∧
    ((d = 0 ∧ 10 ≤ m) ∨ (d = 1 ∧ 7 ≤ m))

theorem triplingAgreement_of_resonantPhaseThreeOddIntervalCovered {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b : ℕ} (hcovered : TriplingResonantPhaseThreeOddIntervalCovered b)
    (hbelow : TriplingAgreementBelowWith W P b) : P b ↔ P (9 * b - 1) := by
  obtain ⟨d, m, j, hj, rfl, h⟩ := hcovered
  have hjpos : 0 < j := by obtain ⟨a, rfl⟩ := hj; omega
  have hcoeff : 64 + 64 * (54 * 3 ^ m) ≤ 2 ^ d * (32 * 2 ^ (2 * m + 3)) := by
    rcases h with ⟨rfl, hm⟩ | ⟨rfl, hm⟩
    · exact oddInterval_coefficient_of_le (d := 0) hm (by decide)
    · exact oddInterval_coefficient_of_le (d := 1) hm (by decide)
  have hprice := (oddInterval_unitPrice hjpos hcoeff).trans_le
    ((extendedTriplingWeight_ge _).trans (hW.1 _))
  exact triplingAgreement_of_resonantPhaseThreeOddIntervalWithPrice (d := d) (m := m) (j := j)
    hp hW (h.imp And.left And.left) hj hprice hbelow

#print axioms triplingOneCenteredOddInterval_replay
#print axioms triplingAgreement_of_oneCenteredOddIntervalPrice
#print axioms triplingAgreement_of_resonantPhaseThreeOddIntervalWithPrice
#print axioms triplingAgreement_of_resonantPhaseThreeOddIntervalCovered

end CollatzConjecture
