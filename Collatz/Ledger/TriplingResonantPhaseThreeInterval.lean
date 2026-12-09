import Collatz.Community.Ledger.TriplingInitialInterval64
import Collatz.Ledger.TriplingResonantPhaseThree

namespace CollatzConjecture

open Function

private theorem intervalReplay_label {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {n x y : ℕ} (h : shortcutStep^[n] x = y) : P x ↔ P y := by
  subst y
  induction n with
  | zero => rfl
  | succ n ih => rw [iterate_succ_apply']; exact ih.trans (hp _)

/-- Replay both labels and pay for their interval conclusions at the original parent. -/
theorem triplingAgreement_of_replayedInterval64 {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b x y m n u v : ℕ} (hx : shortcutStep^[m] x = u) (hy : shortcutStep^[n] y = v)
    (hu : 0 < u) (hv : 0 < v) (hcost : 64 * max u v < W b)
    (hbelow : TriplingAgreementBelowWith W P b) : P x ↔ P y := by
  have huCost := (Nat.mul_le_mul_left 64 (le_max_left u v)).trans_lt hcost
  have hvCost := (Nat.mul_le_mul_left 64 (le_max_right u v)).trans_lt hcost
  have huOne := TriplingInitialInterval64.initial_interval hp hW hbelow hu huCost
  have hvOne := TriplingInitialInterval64.initial_interval hp hW hbelow hv hvCost
  exact (intervalReplay_label hp hx).trans
    (huOne.trans (hvOne.symm.trans (intervalReplay_label hp hy).symm))

private theorem intervalReplay_oneCycle (m : ℕ) :
    shortcutStep^[2 * m] 1 = 1 ∧ shortcutSlope (2 * m) 1 = 3 ^ m := by
  induction m with
  | zero => decide
  | succ m ih =>
      constructor
      · rw [show 2 * (m + 1) = 2 * m + 2 by omega, iterate_add_apply,
          show shortcutStep^[2] 1 = 1 by decide, ih.1]
      · rw [show 2 * (m + 1) = 2 + 2 * m by omega, shortcutSlope_add,
          show shortcutStep^[2] 1 = 1 by decide, show shortcutSlope 2 1 = 3 by decide,
          ih.2, pow_succ]
        ring

/-- A shared positive cycle contracts both labels of the comparison at `c`. -/
theorem triplingOneCenteredInterval_replay (m j : ℕ) :
    let c := 1 + 2 ^ (2 * m + 3) * j
    shortcutStep^[2 * m] c = 1 + 8 * 3 ^ m * j ∧
      shortcutStep^[2 * m + 3] (9 * c - 1) = 1 + 9 * 3 ^ m * j := by
  dsimp only
  obtain ⟨hc, hs⟩ := intervalReplay_oneCycle m
  constructor
  · rw [pow_add, show (2 : ℕ) ^ 3 = 8 by decide, mul_assoc,
      shortcutIterate_add_pow, hc, hs]
    ring
  · have hq (z : ℕ) : 9 * (1 + z) - 1 = 8 + 9 * z := by omega
    rw [hq, show 9 * (2 ^ (2 * m + 3) * j) = 2 ^ (2 * m + 3) * (9 * j) by ring,
      iterate_add_apply, pow_add (2 : ℕ) (2 * m) 3]
    rw [show 2 ^ (2 * m) * 2 ^ 3 * (9 * j) = 2 ^ 3 * (2 ^ (2 * m) * (9 * j)) by ring,
      shortcutIterate_add_pow, show shortcutStep^[3] 8 = 1 by decide,
      show shortcutSlope 3 8 = 1 by decide, one_mul, shortcutIterate_add_pow, hc, hs]
    ring

/-- A comparison near the positive cycle can use a different parent's interval budget. -/
theorem triplingAgreement_of_oneCenteredIntervalPrice {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b m j : ℕ} (hprice : 64 * (1 + 9 * 3 ^ m * j) < W b)
    (hbelow : TriplingAgreementBelowWith W P b) :
    let c := 1 + 2 ^ (2 * m + 3) * j
    P c ↔ P (9 * c - 1) := by
  dsimp only
  obtain ⟨hl, hr⟩ := triplingOneCenteredInterval_replay m j
  have hle : 1 + 8 * 3 ^ m * j ≤ 1 + 9 * 3 ^ m * j := by
    exact Nat.add_le_add_left (Nat.mul_le_mul_right j
      (Nat.mul_le_mul_right (3 ^ m) (by decide : 8 ≤ 9))) 1
  exact triplingAgreement_of_replayedInterval64 hp hW hl hr
    (by positivity) (by positivity) (by rwa [max_eq_right hle]) hbelow

/-- Spend the parent budget only at the endpoints of its predecessor's positive replay. -/
theorem triplingAgreement_of_resonantPhaseThreeIntervalWithPrice {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {d m j : ℕ} (hd : d = 0 ∨ d = 1)
    (hprice : 64 * (1 + 81 * 3 ^ m * j) < W (2 ^ d * (3 + 32 * (2 ^ (2 * m + 3) * j))))
    (hbelow : TriplingAgreementBelowWith W P (2 ^ d * (3 + 32 * (2 ^ (2 * m + 3) * j)))) :
    P (2 ^ d * (3 + 32 * (2 ^ (2 * m + 3) * j))) ↔
      P (9 * (2 ^ d * (3 + 32 * (2 ^ (2 * m + 3) * j))) - 1) := by
  obtain ⟨hl, hr⟩ := triplingResonantPhaseThree_labels hp hd (2 ^ (2 * m + 3) * j)
  have hfee : 64 * (1 + 9 * 3 ^ m * (9 * j)) <
      W (2 ^ d * (3 + 32 * (2 ^ (2 * m + 3) * j))) := by
    rw [show 9 * 3 ^ m * (9 * j) = 81 * 3 ^ m * j by ring]
    exact hprice
  have hjoin := triplingAgreement_of_oneCenteredIntervalPrice hp hW hfee hbelow
  dsimp only at hjoin
  rw [show 2 ^ (2 * m + 3) * (9 * j) = 9 * (2 ^ (2 * m + 3) * j) by ring] at hjoin
  exact hl.trans (hjoin.trans hr.symm)

private theorem resonantPhaseThreeInterval_unitPrice {d m j : ℕ} (hj : 0 < j)
    (hs : 64 + 64 * (81 * 3 ^ m) ≤ 2 ^ d * (32 * 2 ^ (2 * m + 3))) :
    64 * (1 + 81 * 3 ^ m * j) < 2 ^ d * (3 + 32 * (2 ^ (2 * m + 3) * j)) := by
  have hpos : 0 < (2 : ℕ) ^ d * 3 := by positivity
  have h64 : 64 ≤ 64 * j := by
    simpa using Nat.mul_le_mul_left 64 hj
  have hbudget := Nat.mul_le_mul_right j hs
  rw [Nat.add_mul] at hbudget
  rw [show 64 * (1 + 81 * 3 ^ m * j) = 64 + 64 * (81 * 3 ^ m) * j by ring,
    show 2 ^ d * (3 + 32 * (2 ^ (2 * m + 3) * j)) =
      2 ^ d * 3 + (2 ^ d * (32 * 2 ^ (2 * m + 3))) * j by ring]
  omega

/-- The interval transplant gives a uniform lower precision in both resonant profiles. -/
def TriplingResonantPhaseThreeIntervalCovered (b : ℕ) : Prop :=
  ∃ d t : ℕ, 0 < t ∧ b = 2 ^ d * (3 + 32 * t) ∧
    ((d = 0 ∧ 2 ^ 25 ∣ t) ∨ (d = 1 ∧ 2 ^ 21 ∣ t))

set_option maxHeartbeats 1000000 in
theorem triplingAgreement_of_resonantPhaseThreeIntervalCovered {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b : ℕ} (hcovered : TriplingResonantPhaseThreeIntervalCovered b)
    (hbelow : TriplingAgreementBelowWith W P b) : P b ↔ P (9 * b - 1) := by
  obtain ⟨d, t, ht, rfl, h⟩ := hcovered
  rcases h with ⟨rfl, j, rfl⟩ | ⟨rfl, j, rfl⟩
  · have hj : 0 < j := by
      rcases Nat.eq_zero_or_pos j with rfl | hj
      · simp at ht
      · exact hj
    have hprice := resonantPhaseThreeInterval_unitPrice (d := 0) (m := 11) hj (by decide)
    exact triplingAgreement_of_resonantPhaseThreeIntervalWithPrice (d := 0) (m := 11) (j := j)
      hp hW (Or.inl rfl)
      (hprice.trans_le ((extendedTriplingWeight_ge _).trans (hW.1 _))) hbelow
  · have hj : 0 < j := by
      rcases Nat.eq_zero_or_pos j with rfl | hj
      · simp at ht
      · exact hj
    have hprice := resonantPhaseThreeInterval_unitPrice (d := 1) (m := 9) hj (by decide)
    exact triplingAgreement_of_resonantPhaseThreeIntervalWithPrice (d := 1) (m := 9) (j := j)
      hp hW (Or.inr rfl)
      (hprice.trans_le ((extendedTriplingWeight_ge _).trans (hW.1 _))) hbelow

#print axioms triplingAgreement_of_replayedInterval64
#print axioms triplingOneCenteredInterval_replay
#print axioms triplingAgreement_of_oneCenteredIntervalPrice
#print axioms triplingAgreement_of_resonantPhaseThreeIntervalWithPrice
#print axioms triplingAgreement_of_resonantPhaseThreeIntervalCovered

end CollatzConjecture
