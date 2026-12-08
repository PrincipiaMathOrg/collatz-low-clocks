import Collatz.Ledger.TriplingLowerPhaseThirtyFour149PhaseOne
import Collatz.Ledger.TriplingLowerPhaseThirtyFour149FreeNeighbor
import Collatz.Ledger.TriplingRationalSignedReturn

namespace CollatzConjecture

open Function

set_option maxRecDepth 18000
set_option maxHeartbeats 4500000
set_option exponentiation.threshold 700

private theorem singleHalving149Label {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {k x y : ℕ} (he : shortcutStep^[k] x = y) : P x ↔ P y := by
  subst y
  induction k with
  | zero => rfl
  | succ k ih => rw [iterate_succ_apply']; exact ih.trans (hp _)

private def singleHalving149Witness (δ : ℕ) : TriplingLowerAffineForm := ⟨383805482, 3 ^ (112 - δ)⟩

private def singleHalving149Path (δ : ℕ) : List TriplingLowerAffineStep :=
  [⟨⟨1795032190, 2 ^ 26 * 3 ^ (97 - δ)⟩, true, 0, 26, false⟩,
   ⟨⟨2019411208, 2 ^ 23 * 3 ^ (99 - δ)⟩, false, 26, 23, false⟩]

private theorem singleHalving149PathChecked {δ : ℕ} (hδ : δ ≤ 1) :
    triplingLowerAffineCheck (2 ^ (180 - δ)) (singleHalving149Witness δ) 23 0
      ⟨1151416451, 3 ^ (113 - δ)⟩ (singleHalving149Path δ) = true := by
  rcases (show δ = 0 ∨ δ = 1 by omega) with rfl | rfl <;> decide

private theorem singleHalving149SupportedLabel {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b δ t h w : ℕ} (hδ : δ ≤ 1) (ht : 0 < t) (hh : 2 ≤ h) (hw : 0 < w)
    (hR : triplingLowerPhaseThirtyFour149Neighbor δ t = 2 ^ h * w)
    (hbudget : 2 ^ (180 - δ) * t ≤ b) (hbelow : TriplingAgreementBelowWith W P b) :
    P (triplingLowerPhaseThirtyFour149Neighbor δ t) ↔ P (3 ^ (h - 2) * w - 1) := by
  let U := (singleHalving149Witness δ).value t
  have hknown : P (triplingLowerPhaseThirtyFour149Neighbor δ t) ↔ P U :=
    triplingLowerAffinePath_labels hp hW (singleHalving149PathChecked hδ) ht hbudget hbelow
  have hU : 3 * U + 5 = triplingLowerPhaseThirtyFour149Neighbor δ t := by
    dsimp [U, singleHalving149Witness, TriplingLowerAffineForm.value, triplingLowerPhaseThirtyFour149Neighbor]
    rw [show 113 - δ = (112 - δ) + 1 by omega, pow_succ]
    ring
  have hpow₂ : (2 : ℕ) ^ h = 4 * 2 ^ (h - 2) := by
    rw [show (4 : ℕ) = 2 ^ 2 by decide, ← pow_add, Nat.add_sub_of_le hh]
  let y := 2 ^ (h - 2) * w
  have hUy : 3 * U + 5 = 4 * y := by rw [hU, hR, hpow₂, mul_assoc]
  have he : ¬ Even U := by rw [Nat.even_iff]; omega
  have hfst : shortcutStep U = 2 * (y - 1) := by rw [shortcutStep, ite_eq_right he]; omega
  have htwo : shortcutStep^[2] U = y - 1 := by
    rw [iterate_succ_apply', iterate_one, hfst]
    exact shortcutFork_halvings 1 _
  exact hknown.trans ((singleHalving149Label hp htwo).trans
    (singleHalving149Label hp (adaptive_odd_shift (h - 2) w hw)))

private theorem singleHalving149FiveSteps {x r q : ℕ} (hr : 5 ≤ r) (hx : 27 * x + 26 = 2 ^ r * q) :
    shortcutStep^[5] x = 1 + 2 ^ (r - 5) * q := by
  have hshape : (3 : ℤ) ^ 3 * (x : ℤ) + 26 = 2 ^ (5 + (r - 5)) * (q : ℤ) := by
    rw [Nat.add_sub_of_le hr]
    exact_mod_cast hx
  have h := shortcutRational_lift_to_integer (M := 3) (k := 5) (H := r - 5) (e := 0) (z := 1)
    hshape (by decide) (by decide)
  simp only [pow_zero, one_mul] at h
  exact_mod_cast h

/-- The single-halving phase merges into the next negative index. The
same paid support gives the indicated positive lift of its odd cofactor. -/
theorem triplingLowerPhaseThirtyFour149_singleHalvingLifts {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b δ t h w r q : ℕ} (hδ : δ ≤ 1) (ht : 0 < t) (hh : 2 ≤ h) (hw : Odd w)
    (hR : triplingLowerPhaseThirtyFour149Neighbor δ t = 2 ^ h * w)
    (hshape : 3 ^ (h + 1) * w = 1 + 2 ^ r * q) (hr : 5 ≤ r)
    (hbudget : 2 ^ (180 - δ) * t ≤ b) (hbelow : TriplingAgreementBelowWith W P b) :
    (P (triplingLowerPhaseThirtyFour149Neighbor δ t - 1) ↔ P q) ∧
      (P (triplingLowerPhaseThirtyFour149Neighbor δ t) ↔ P (1 + 2 ^ (r - 5) * q)) := by
  have hnext : 3 * (3 ^ h * w) = 3 ^ (h + 1) * w := by rw [pow_succ]; ring
  have hdiv : (4 : ℕ) ∣ 2 ^ r * q :=
    (show 2 ^ 2 ∣ 2 ^ r from pow_dvd_pow 2 (by omega)).trans (dvd_mul_right _ _)
  have hphase : (3 ^ h * w) % 4 = 3 := by
    have he : (3 * (3 ^ h * w)) % 4 = 1 := by
      rw [hnext, hshape, Nat.add_mod, Nat.mod_eq_zero_of_dvd hdiv]
    rw [Nat.mul_mod, show (3 : ℕ) % 4 = 3 by decide] at he
    omega
  have hfree := adaptive_free_phase hp hphase
  rw [hnext] at hfree
  have hleft : P (triplingLowerPhaseThirtyFour149Neighbor δ t - 1) ↔ P (3 ^ h * w - 1) := by
    rw [hR]
    exact singleHalving149Label hp (adaptive_odd_shift h w hw.pos)
  have hq : P (3 ^ (h + 1) * w - 1) ↔ P q := by
    rw [hshape, Nat.add_comm 1, Nat.add_sub_cancel]
    exact singleHalving149Label hp (shortcutFork_halvings r q)
  refine ⟨hleft.trans (hfree.trans hq), ?_⟩
  let x := 3 ^ (h - 2) * w - 1
  have hx : 27 * x + 26 = 2 ^ r * q := by
    have hpos : 1 ≤ 3 ^ (h - 2) * w := Nat.succ_le_of_lt (by have := hw.pos; positivity)
    have hx' : 27 * (x + 1) = 1 + 2 ^ r * q := by
      rw [← hshape, show x + 1 = 3 ^ (h - 2) * w by exact Nat.sub_add_cancel hpos,
        ← mul_assoc, show (27 : ℕ) = 3 ^ 3 by decide, ← pow_add, show 3 + (h - 2) = h + 1 by omega]
    omega
  exact (singleHalving149SupportedLabel hp hW hδ ht hh hw.pos hR hbudget hbelow).trans
    (singleHalving149Label hp (singleHalving149FiveSteps hr hx))

private theorem singleHalving149Seven {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {q : ℕ} (hq : Odd q) : P q ↔ P (1 + 2 ^ (7 - 5) * q) := by
  have htwo : shortcutStep^[2] (1 + 2 ^ (7 - 5) * q) = 1 + 3 * q := by
    rw [show 7 - 5 = 2 by decide, shortcutIterate_add_pow,
      show shortcutStep^[2] 1 = 1 by decide, show shortcutSlope 2 1 = 3 by decide]
  have hodd : ¬ Even q := by rw [Nat.even_iff, Nat.odd_iff.mp hq]; decide
  have heven : Even (1 + 3 * q) := by
    rw [Nat.even_iff]
    have hq2 := Nat.odd_iff.mp hq
    omega
  have hthree : shortcutStep^[3] (1 + 2 ^ (7 - 5) * q) = shortcutStep q := by
    rw [show (3 : ℕ) = 2 + 1 by decide, iterate_succ_apply', htwo]
    simp only [shortcutStep, heven, hodd, ite_eq_left, ite_false]
    rw [Nat.add_comm 1]
  exact (hp q).trans (singleHalving149Label hp hthree).symm

/-- The positive lift after the secondary split uses a free merger, or
the exact ninefold and positive-phase budgets at the original base. -/
def TriplingLowerPhaseThirtyFour149SingleHalvingTerminal (W : ℕ → ℕ) (b r q : ℕ) : Prop :=
  r = 7 ∨ (∃ j z : ℕ, q + 1 = 2 ^ j * z ∧ Odd z ∧ TriplingLowerPhaseThirtyFour149NeighborPhase r j z) ∨
    (11 ≤ r ∧ 2 ^ 33 * q ≤ b ∧ 1048576 * triplingPositiveSmallPhaseBase q (r - 8) < W b)

private theorem singleHalving149Unit {h r q w : ℕ} (hshape : 3 ^ (h + 1) * w = 1 + 2 ^ r * q) :
    q % 3 ≠ 0 := by
  have hdiv : (3 : ℕ) ∣ 3 ^ (h + 1) * w :=
    (show 3 ^ 1 ∣ 3 ^ (h + 1) from pow_dvd_pow 3 (by omega)).trans (dvd_mul_right _ _)
  have hm := Nat.mod_eq_zero_of_dvd hdiv
  intro he
  rw [hshape, Nat.add_mod, Nat.mul_mod, he, mul_zero, Nat.zero_mod] at hm
  contradiction

theorem triplingLowerPhaseThirtyFour149_singleHalving {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b δ t h w r q : ℕ} (hδ : δ ≤ 1) (ht : 0 < t) (hh : 2 ≤ h) (hw : Odd w) (hq : Odd q)
    (hR : triplingLowerPhaseThirtyFour149Neighbor δ t = 2 ^ h * w)
    (hshape : 3 ^ (h + 1) * w = 1 + 2 ^ r * q) (hc : TriplingLowerPhaseThirtyFour149SingleHalvingTerminal W b r q)
    (hbudget : 2 ^ (180 - δ) * t ≤ b) (hbelow : TriplingAgreementBelowWith W P b) :
    P (triplingLowerPhaseThirtyFour149Neighbor δ t - 1) ↔ P (triplingLowerPhaseThirtyFour149Neighbor δ t) := by
  have hterminal : 5 ≤ r ∧ (P q ↔ P (1 + 2 ^ (r - 5) * q)) := by
    rcases hc with rfl | ⟨j, z, hqr, hz, hg⟩ | ⟨hr, hnine, hprice⟩
    · exact ⟨by decide, singleHalving149Seven hp hq⟩
    · have hr : 5 ≤ r := by rcases hg with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> decide
      exact ⟨hr, triplingLowerPhaseThirtyFour149_freeNeighborLift hp hqr hz hg⟩
    · refine ⟨by omega, triplingAgreement_of_pricedPositiveHalvingTail hp hW (n := r - 5)
        (by omega) hq (singleHalving149Unit hshape) hnine ?_ hbelow⟩
      rwa [show r - 5 - 3 = r - 8 by omega]
  obtain ⟨hl, hr⟩ := triplingLowerPhaseThirtyFour149_singleHalvingLifts hp hW hδ ht hh hw hR hshape
    hterminal.1 hbudget hbelow
  exact hl.trans (hterminal.2.trans hr.symm)

def TriplingLowerPhaseThirtyFour149SingleHalvingCovered (W : ℕ → ℕ) (b : ℕ) : Prop :=
  ∃ d D δ u t h w r q : ℕ, δ ≤ 1 ∧ D + δ = 34 ∧ (D = d + 2 ∨ D = d + 3) ∧ b = 2 ^ d * u ∧
    u = 3 ^ δ + 2 ^ 149 * t ∧ Odd t ∧ 2 ≤ h ∧ triplingLowerPhaseThirtyFour149Neighbor δ t = 2 ^ h * w ∧
    Odd w ∧ 3 ^ (h + 1) * w = 1 + 2 ^ r * q ∧ Odd q ∧
    TriplingLowerPhaseThirtyFour149SingleHalvingTerminal W b r q

theorem triplingAgreement_of_lowerPhaseThirtyFour149SingleHalvingCovered {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b : ℕ} (hc : TriplingLowerPhaseThirtyFour149SingleHalvingCovered W b)
    (hbelow : TriplingAgreementBelowWith W P b) : P b ↔ P (9 * b - 1) := by
  obtain ⟨d, D, δ, u, t, h, w, r, q, hδ, hM, hd, rfl, hu, ht, hh, hR, hw, hshape, hq, hc⟩ := hc
  exact triplingAgreement_of_lowerPhaseThirtyFour149OfCheckpoint hp hW hδ hM hd hu ht
    (fun hbudget => triplingLowerPhaseThirtyFour149_singleHalving hp hW hδ ht.pos hh hw hq
      hR hshape hc hbudget hbelow) hbelow

#print axioms triplingLowerPhaseThirtyFour149_singleHalvingLifts
#print axioms triplingLowerPhaseThirtyFour149_singleHalving
#print axioms triplingAgreement_of_lowerPhaseThirtyFour149SingleHalvingCovered

end CollatzConjecture
