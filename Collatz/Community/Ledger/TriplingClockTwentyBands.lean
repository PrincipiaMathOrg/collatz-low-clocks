import Collatz.Community.Ledger.TriplingClockTwentyShallowGaps
import Collatz.Community.Ledger.TriplingThirtyEightClockBands
import Collatz.Ledger.TriplingChargedInterval64
import Collatz.Ledger.TriplingShallowAdaptive

/-! The two initial depth bands at clock twenty. The shallow cases use
the factor-38 bands and the three complete lower-route certificates.
The high branch uses the clock-twenty row of Alexander Kolpakov's pruned
clock caps directly. See Principia findings n-86a3b5a06a and n-2be40a4eeb. -/
namespace CollatzConjecture.TriplingClockTwentyBands

open Function TriplingAffineRoute

set_option maxHeartbeats 3000000
set_option maxRecDepth 12000

private def upperWord : List ℕ :=
  "HHOHHHOHOHHOHODDIIIDDDIIIRHHH".toList.map fun c => match c with
    | 'D' => 0 | 'H' => 1 | 'O' => 2 | 'I' => 3 | 'G' => 4 | 'R' => 5 | _ => 6

private theorem upperLight : light (2051092, 11943936) = true := by decide +kernel

private theorem upperInterval :
    checkIntervalRoute 2051092 11943936 1 38 upperWord = true := by decide +kernel

private theorem upperReplay (k : ℕ) :
    shortcutStep^[13] (9 * (2051092 + 11943936 * k) - 1) =
      1642727 + 9565938 * k := by
  rw [show 9 * (2051092 + 11943936 * k) - 1 = 18459827 + 2 ^ 13 * (13122 * k) by omega,
    shortcutIterate_add_pow,
    show shortcutStep^[13] 18459827 = 1642727 by decide +kernel,
    show shortcutSlope 13 18459827 = 729 by decide +kernel]
  ring

private theorem upperCoordinates {v : ℕ} (hv : Odd v)
    (hdiv : 3 ^ 14 ∣ 1 + 2 ^ 20 * v) : ∃ k, v = 1642727 + 9565938 * k := by
  have eqn : Nat.ModEq (3 ^ 14) (1 + 2 ^ 20 * v) (1 + 2 ^ 20 * 1642727) :=
    (Nat.modEq_zero_iff_dvd.mpr hdiv).trans (by decide)
  have cop : Nat.Coprime (3 ^ 14) (2 ^ 20) := by decide
  have ht := Nat.ModEq.cancel_left_of_coprime cop (eqn.add_left_cancel' 1)
  have hp : Nat.ModEq 2 v 1642727 := by
    change v % 2 = 1
    exact Nat.odd_iff.mp hv
  have h := (Nat.modEq_and_modEq_iff_modEq_mul
    ((by decide : Nat.Coprime 2 3).pow_right 14)).mp ⟨hp, ht⟩
  change v % 9565938 = 1642727 at h
  exact ⟨v / 9565938, by rw [← h]; exact (Nat.mod_add_div _ _).symm⟩

private theorem label {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {i a b : ℕ} (h : shortcutStep^[i] a = b) : P a ↔ P b := by
  subst b
  induction i with
  | zero => rfl
  | succ i ih => rw [iterate_succ_apply']; exact ih.trans (hp _)

private theorem highCoefficient {d D : ℕ} (band : (D = d + 2 ∧ d ≤ 28) ∨ (D = d + 3 ∧ d ≤ 25)) :
    5 * 3 ^ D ≤ 4 * 2 ^ (d + 20) := by
  rcases band with ⟨rfl, h⟩ | ⟨rfl, h⟩ <;> interval_cases d <;> decide

private theorem highAgreement {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hw : TriplingRaisedWeightCompatible W)
    {d D u v : ℕ} (hd : 12 ≤ d)
    (band : (D = d + 2 ∧ d ≤ 28) ∨ (D = d + 3 ∧ d ≤ 25))
    (shape : 3 ^ D * u = 1 + 2 ^ 20 * v) (hv : Odd v)
    (below : TriplingAgreementBelowWith W P (2 ^ d * u)) :
    P (2 ^ d * u) ↔ P (9 * (2 ^ d * u) - 1) := by
  let B := (2 : ℕ) ^ d * u
  have hg : 2 ≤ (20 : ℕ) := by decide
  have phase : D = d + 2 ∨ D = d + 3 := band.elim (fun h => Or.inl h.1) (fun h => Or.inr h.1)
  have hprec : 14 ≤ D := by omega
  have hu : 0 < u := by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h, mul_zero] at shape
    omega
  have hdiv : 3 ^ 14 ∣ 1 + 2 ^ 20 * v := by
    rw [← shape]
    exact (Nat.pow_dvd_pow 3 hprec).trans (dvd_mul_right _ _)
  obtain ⟨k, hk⟩ := upperCoordinates hv hdiv
  let c := 2051092 + 11943936 * k
  have hc : 0 < c := by dsimp [c]; omega
  have hc9 : c % 9 = 1 := by
    dsimp [c]
    rw [Nat.add_mod, Nat.mul_mod, show 11943936 % 9 = 0 by decide]
    simp
  have hcost : 4 * c ≤ 5 * v := by rw [hk]; dsimp [c]; omega
  have hcoef := highCoefficient band
  have hshift : 2 ^ 20 * v < 3 ^ D * u := by rw [shape]; omega
  have hraw : 5 * v < 4 * B := by
    suffices h : 3 ^ D * (5 * v) < 3 ^ D * (4 * B) from Nat.lt_of_mul_lt_mul_left h
    calc
      3 ^ D * (5 * v) = (5 * 3 ^ D) * v := by ring
      _ ≤ (4 * 2 ^ (d + 20)) * v := Nat.mul_le_mul_right v hcoef
      _ = (4 * 2 ^ d) * (2 ^ 20 * v) := by rw [pow_add (2 : ℕ) d 20]; ring
      _ < (4 * 2 ^ d) * (3 ^ D * u) := Nat.mul_lt_mul_of_pos_left hshift (by positivity)
      _ = 3 ^ D * (4 * B) := by dsimp [B]; ring
  have hsmall : c < B := Nat.lt_of_mul_lt_mul_left (hcost.trans_lt hraw)
  have rank : B ≤ W B := (extendedTriplingWeight_ge B).trans (hw.1 B)
  have lightC : W c ≤ c := light_sound hw upperLight k
  have compare := below c hc hc9 (lightC.trans_lt (hsmall.trans_le rank))
  have hmeet : shortcutStep^[13] (9 * c - 1) = v := (upperReplay k).trans hk.symm
  obtain ⟨y, hy, hyPrice, hyLabel⟩ := interval_route_sound_of_budget hp hw upperInterval k
    (by simpa only [one_mul, c] using hsmall.le.trans rank) below
  have hyCost : 38 * y < c := by simpa only [one_mul, c] using hyPrice
  have hpay : P y ↔ P 1 :=
    TriplingInitialInterval38.initial_interval hp hw below hy
      (hyCost.trans_le (hsmall.le.trans rank))
  have upper := (label hp hmeet).symm.trans (compare.symm.trans (hyLabel.trans hpay))
  have hdepth : 38 < (2 : ℕ) ^ d :=
    (by decide : 38 < (2 : ℕ) ^ 12).trans_le (Nat.pow_le_pow_right (by decide) hd)
  have lower := TriplingInitialInterval38.initial_interval hp hw below hu
    ((Nat.mul_lt_mul_of_pos_right hdepth hu).trans_le rank)
  exact (label hp (shortcutFork_halvings d u)).trans (lower.trans
    (upper.symm.trans (triplingUpperHalving_upperLabel hp hu hg phase shape).symm))

private theorem small (d D : ℕ) (bound : d < 12) (phase : D = d + 2 ∨ D = d + 3) :
    ((d = 1 ∧ D = 3) ∨ (d = 2 ∧ D = 5)) ∨
      (TriplingThirtyEightClockBands.lowerDonorClockFloor d D ≤ 20 ∧
        38 * 3 ^ D ≤ 2 ^ (d + 20)) := by
  rcases phase with rfl | rfl <;> interval_cases d <;> decide

/-- Both depth bands at arbitrary compatible rank, given the single
depth-zero phase-two comparison. -/
theorem clockTwentyBandsOfZeroSquare {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hw : TriplingRaisedWeightCompatible W)
    {d D u v : ℕ} (band : (D = d + 2 ∧ d ≤ 28) ∨ (D = d + 3 ∧ d ≤ 25))
    (physical : 3 ^ D * u = 1 + 2 ^ 20 * v) (odd : Odd v) (admitted : (2 ^ d * u) % 9 = 1)
    (below : TriplingAgreementBelowWith W P (2 ^ d * u))
    (square : d = 0 → D = 2 → (P (2 ^ d * u) ↔ P (9 * (2 ^ d * u) - 1))) :
    P (2 ^ d * u) ↔ P (9 * (2 ^ d * u) - 1) := by
  have phase : D = d + 2 ∨ D = d + 3 := band.elim (fun h => Or.inl h.1) (fun h => Or.inr h.1)
  by_cases deep : 12 ≤ d
  · exact highAgreement hp hw deep band physical odd below
  by_cases zero : d = 0
  · rcases phase with a | b
    · exact square zero (by omega)
    · exact TriplingClockTwentyShallowGaps.threeShallowProfiles hp hw
        (Or.inl ⟨zero, by omega⟩) rfl physical odd admitted below
  rcases small d D (by omega) phase with rows | ⟨floor, price⟩
  · exact TriplingClockTwentyShallowGaps.threeShallowProfiles hp hw
      (Or.inr rows) rfl physical odd admitted below
  · exact TriplingThirtyEightClockBands.triplingThirtyEightIntervalAgreementAcrossUpperClockBands
      hp hw (by omega) (by decide) phase (Or.inr (Or.inl floor)) price odd physical below

/-- All 54 covered profiles at arbitrary compatible rank. -/
theorem clockTwentyBandsAtCompatibleRank {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hw : TriplingRaisedWeightCompatible W)
    {d D u v : ℕ} (band : (D = d + 2 ∧ d ≤ 28) ∨ (D = d + 3 ∧ d ≤ 25))
    (physical : 3 ^ D * u = 1 + 2 ^ 20 * v) (odd : Odd v) (admitted : (2 ^ d * u) % 9 = 1)
    (hpositiveDepthOrPhaseThree : d ≠ 0 ∨ D ≠ 2)
    (below : TriplingAgreementBelowWith W P (2 ^ d * u)) :
    P (2 ^ d * u) ↔ P (9 * (2 ^ d * u) - 1) := by
  apply clockTwentyBandsOfZeroSquare hp hw band physical odd admitted below
  intro hd hD
  exact False.elim (hpositiveDepthOrPhaseThree.elim (fun h => h hd) (fun h => h hD))

/-- The square row can be paid at the original parent with a factor-256 allowance. -/
theorem clockTwentyBandsOfSquarePrice {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hw : TriplingRaisedWeightCompatible W)
    {d D u v : ℕ} (band : (D = d + 2 ∧ d ≤ 28) ∨ (D = d + 3 ∧ d ≤ 25))
    (physical : 3 ^ D * u = 1 + 2 ^ 20 * v) (odd : Odd v) (admitted : (2 ^ d * u) % 9 = 1)
    (squarePrice : d = 0 → D = 2 → 256 * u ≤ W u)
    (below : TriplingAgreementBelowWith W P (2 ^ d * u)) :
    P (2 ^ d * u) ↔ P (9 * (2 ^ d * u) - 1) := by
  apply clockTwentyBandsOfZeroSquare hp hw band physical odd admitted below
  intro hd hD
  have hu : 0 < u := by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h, mul_zero] at physical
    omega
  have hprice := squarePrice hd hD
  subst d
  simp only [pow_zero, one_mul] at below ⊢
  exact triplingAgreement_of_chargedInterval64 hp hw hu hprice below

/-- All 55 profiles for a compatible rank dominating the shallow-adaptive rank. -/
theorem clockTwentyBands {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hw : TriplingRaisedWeightCompatible W)
    (shallow : ∀ n, shallowAdaptiveTriplingWeight n ≤ W n)
    {d D u v : ℕ} (band : (D = d + 2 ∧ d ≤ 28) ∨ (D = d + 3 ∧ d ≤ 25))
    (physical : 3 ^ D * u = 1 + 2 ^ 20 * v) (odd : Odd v) (admitted : (2 ^ d * u) % 9 = 1)
    (below : TriplingAgreementBelowWith W P (2 ^ d * u)) :
    P (2 ^ d * u) ↔ P (9 * (2 ^ d * u) - 1) := by
  apply clockTwentyBandsOfSquarePrice hp hw band physical odd admitted _ below
  intro _ hD
  subst D
  change 9 * u = 1 + 1048576 * v at physical
  have residue : u % 16 = 9 := by omega
  have price := shallow u
  simp only [shallowAdaptiveTriplingWeight, residue, ↓reduceIte] at price
  omega

#print axioms clockTwentyBandsOfZeroSquare
#print axioms clockTwentyBandsAtCompatibleRank
#print axioms clockTwentyBandsOfSquarePrice
#print axioms clockTwentyBands

end CollatzConjecture.TriplingClockTwentyBands
