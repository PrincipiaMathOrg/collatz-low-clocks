import Collatz.Ledger.TriplingTwoOddRationalBridge

namespace CollatzConjecture

open Function

set_option maxRecDepth 10000

private theorem depthThreeAdjacentLabel {P : ℕ → Prop} (hp : ∀ x, P x ↔ P (shortcutStep x))
    {k u v : ℕ} (h : shortcutStep^[k] u = v) : P u ↔ P v := by
  subst v
  induction k with
  | zero => rfl
  | succ k ih => rw [iterate_succ_apply']; exact ih.trans (hp _)

/-- At phase three and first upper depth five the two residual labels are adjacent. -/
theorem triplingDepthThree_adjacent_iff {P : ℕ → Prop} (hp : ∀ x, P x ↔ P (shortcutStep x))
    {d u v : ℕ} (hphase : 3 = d + 2 ∨ 3 = d + 3) (h : 27 * u = 1 + 32 * v) :
    (P (2 ^ d * u) ↔ P (9 * (2 ^ d * u) - 1)) ↔ (P v ↔ P (v + 1)) := by
  have hu : 0 < u := by omega
  let p : TriplingUpperHalvingLanding 3 5 0 :=
    ⟨19, 16, by decide, by decide, by decide, by decide⟩
  have hleft : shortcutStep^[5] u = v + 1 := by
    have hh : (3 : ℕ) ^ 3 * u = 1 + 2 ^ (5 + 0) * v := h
    simpa [Nat.add_comm] using (triplingUpperHalving_lift p hh)
  have hl := (depthThreeAdjacentLabel hp (shortcutFork_halvings d u)).trans
    (depthThreeAdjacentLabel hp hleft)
  have hr := triplingUpperHalving_upperLabel hp hu (g := 5) (by decide) hphase h
  constructor
  · intro hP
    exact hr.symm.trans (hP.symm.trans hl)
  · intro hP
    exact hl.trans (hP.symm.trans hr.symm)

/-- A certified positive anchor records its first chosen landing at one and its exact affine slope. -/
structure TriplingPositiveOneAnchor (anchor : ℕ) where
  clock : ℕ
  odds : ℕ
  destination : shortcutStep^[clock] anchor = 1
  slope : shortcutSlope clock anchor = 3 ^ odds

private theorem positiveOneAnchorReplay {P : ℕ → Prop} (hp : ∀ x, P x ↔ P (shortcutStep x))
    {a H t i : ℕ} (p : TriplingPositiveOneAnchor a) (hclock : p.clock ≤ H)
    (ht : Odd t) (hi : (H - p.clock) / 2 + p.odds = i + 1) :
    P (a + 2 ^ H * t) ↔ P (triplingMixedPhaseLabel t i ((H - p.clock) % 2)) := by
  have hlanding : shortcutStep^[p.clock] (a + 2 ^ H * t) =
      1 + 2 ^ (H - p.clock) * (3 ^ p.odds * t) := by
    calc
      _ = shortcutStep^[p.clock] (a + 2 ^ p.clock * (2 ^ (H - p.clock) * t)) := by
        rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le hclock]
      _ = _ := by rw [shortcutIterate_add_pow, p.destination, p.slope]; ring
  exact (depthThreeAdjacentLabel hp hlanding).trans (triplingRationalBridgePhase hp ht hi)

/-- A common dyadic lift of any two certified positive anchors shares one paid phase window. -/
theorem triplingPositive_commonLift {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ x, P x ↔ P (shortcutStep x)) (hW : TriplingRaisedWeightCompatible W)
    {a z b H t i j : ℕ} (p : TriplingPositiveOneAnchor a) (q : TriplingPositiveOneAnchor z)
    (hleft : p.clock ≤ H) (hright : q.clock ≤ H) (ht : Odd t)
    (hi : (H - p.clock) / 2 + p.odds = i + 1)
    (hj : (H - q.clock) / 2 + q.odds = j + 1)
    (hminI : 13 ≤ i) (hminJ : 13 ≤ j) (hprice : triplingPositiveMixedProxy (max i j) t < b)
    (hbelow : TriplingAgreementBelowWith W P b) :
    P (a + 2 ^ H * t) ↔ P (z + 2 ^ H * t) := by
  have hwindow := triplingPositive_protectedPhaseWindow hp hW
    (e := (H - p.clock) % 2) (f := (H - q.clock) % 2)
    hminI hminJ (by omega) (by omega) ht hprice hbelow
  exact (positiveOneAnchorReplay hp p hleft ht hi).trans
    (hwindow.trans (positiveOneAnchorReplay hp q hright ht hj).symm)

private theorem positiveOneScaledPrice {A k t : ℕ} (ht : 0 < t) :
    172 + A * (3 ^ k * t) ≤ (172 + A) * (4 ^ k * t) := by
  have hpos : 0 < (4 : ℕ) ^ k * t := by positivity
  have hs := Nat.mul_le_mul_right t (Nat.pow_le_pow_left (by decide : (3 : ℕ) ≤ 4) k)
  have h172 : 172 ≤ 172 * (4 ^ k * t) := by
    simpa only [Nat.mul_one] using Nat.mul_le_mul_left 172 hpos
  rw [Nat.add_mul]
  exact Nat.add_le_add h172 (Nat.mul_le_mul_left _ hs)

private theorem positiveOnePowFour (H : ℕ) : (4 : ℕ) ^ (H / 2) ≤ 2 ^ H := by
  rw [show (4 : ℕ) = 2 ^ 2 by decide, ← pow_mul]
  exact Nat.pow_le_pow_right (by decide) (by omega)

/-- Every sufficiently long actual excess above one pays the positive adjacent comparison. -/
theorem triplingPositive_adjacentOne_of_long {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ x, P x ↔ P (shortcutStep x)) (hW : TriplingRaisedWeightCompatible W)
    {b H t : ℕ} (hH : 40 ≤ H) (ht : Odd t) (hb : 2 ^ H * t < b)
    (hbelow : TriplingAgreementBelowWith W P b) :
    P (1 + 2 ^ H * t) ↔ P (1 + 2 ^ H * t + 1) := by
  let p : TriplingPositiveOneAnchor 1 := ⟨0, 0, by decide, by decide⟩
  let q : TriplingPositiveOneAnchor 2 := ⟨1, 0, by decide, by decide⟩
  let i := H / 2 - 1
  let j := (H - 1) / 2 - 1
  have hprice : triplingPositiveMixedProxy (max i j) t < b := by
    have hij : j ≤ i := by dsimp [i, j]; omega
    rw [max_eq_left hij]
    unfold triplingPositiveMixedProxy
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (show 20 ≤ H / 2 by omega)
    have hi9 : i - 9 = 10 + k := by dsimp [i]; omega
    rw [hi9, pow_add, show 2 ^ 24 * (3 ^ 10 * 3 ^ k * t) =
      (2 ^ 24 * 3 ^ 10) * (3 ^ k * t) by ring]
    calc
      _ ≤ (172 + 2 ^ 24 * 3 ^ 10) * (4 ^ k * t) := positiveOneScaledPrice ht.pos
      _ < 4 ^ 20 * (4 ^ k * t) := Nat.mul_lt_mul_of_pos_right (by decide)
        (Nat.mul_pos (by positivity) ht.pos)
      _ = 4 ^ (H / 2) * t := by rw [hk, pow_add]; ring
      _ ≤ 2 ^ H * t := Nat.mul_le_mul_right _ (positiveOnePowFour H)
      _ < _ := hb
  have h := triplingPositive_commonLift hp hW p q (H := H) (i := i) (j := j)
    (by dsimp [p]; omega) (by dsimp [q]; omega) ht
    (by dsimp [p, i]; omega) (by dsimp [q, j]; omega)
    (by dsimp [i]; omega) (by dsimp [j]; omega) hprice hbelow
  simpa [show 1 + 2 ^ H * t + 1 = 2 + 2 ^ H * t by omega] using h

private theorem depthThree205Price {m : ℕ} (hm : 64 ≤ m) :
    triplingPositiveMixedProxy ((m - 62) / 2 + 30) 27 < 2 ^ m + 243 := by
  let k := (m - 64) / 2
  have hmain : (m - 62) / 2 + 30 - 9 = 22 + k := by dsimp [k]; omega
  unfold triplingPositiveMixedProxy
  rw [hmain, pow_add, show 2 ^ 24 * (3 ^ 22 * 3 ^ k * 27) =
    (2 ^ 24 * 3 ^ 22 * 27) * (3 ^ k * 1) by ring]
  calc
    _ ≤ (172 + 2 ^ 24 * 3 ^ 22 * 27) * (4 ^ k * 1) := positiveOneScaledPrice (by decide)
    _ < 2 ^ 64 * (4 ^ k * 1) := Nat.mul_lt_mul_of_pos_right (by decide) (by positivity)
    _ = 2 ^ (64 + 2 * k) := by rw [pow_add, pow_mul, Nat.mul_one]; rfl
    _ ≤ 2 ^ m := Nat.pow_le_pow_right (by decide) (by dsimp [k]; omega)
    _ < _ := by omega

/-- The adjacent positive anchors 205 and 206 replay the entire long ray above 243. -/
theorem triplingAgreement_of_depthThree205Ray {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ x, P x ↔ P (shortcutStep x)) (hW : TriplingRaisedWeightCompatible W)
    {m : ℕ} (hm : 64 ≤ m) (hbelow : TriplingAgreementBelowWith W P (2 ^ m + 243)) :
    P (2 ^ m + 243) ↔ P (9 * (2 ^ m + 243) - 1) := by
  let p : TriplingPositiveOneAnchor 205 := ⟨19, 7, by decide, by decide⟩
  let q : TriplingPositiveOneAnchor 206 := ⟨57, 31, by decide, by decide⟩
  let H := m - 5
  let i := (m - 24) / 2 + 6
  let j := (m - 62) / 2 + 30
  let v := 205 + 2 ^ H * 27
  have hshape : 27 * (2 ^ m + 243) = 1 + 32 * v := by
    dsimp [v, H]
    conv_lhs => rw [show (2 : ℕ) ^ m = 2 ^ 5 * 2 ^ (m - 5) by rw [← pow_add, Nat.add_sub_of_le (by omega)]]
    ring
  have hprice : triplingPositiveMixedProxy (max i j) 27 < 2 ^ m + 243 := by
    rw [max_eq_right (show i ≤ j by dsimp [i, j]; omega)]
    exact depthThree205Price hm
  have h := triplingPositive_commonLift hp hW (H := H) p q
    (by dsimp [p, H]; omega) (by dsimp [q, H]; omega) (by decide : Odd 27)
    (by dsimp [p, H, i]; omega) (by dsimp [q, H, j]; omega)
    (by dsimp [i]; omega) (by dsimp [j]; omega) hprice hbelow
  have h' : P v ↔ P (v + 1) := by
    dsimp [v]
    simpa [show 205 + 2 ^ H * 27 + 1 = 206 + 2 ^ H * 27 by omega] using h
  simpa using (triplingDepthThree_adjacent_iff hp (d := 0) (Or.inr rfl) hshape).mpr h'

/-- Whole strips of the phase-three first-depth-five band with positive anchors. -/
def TriplingDepthThreePositiveCovered (b : ℕ) : Prop :=
  (∃ d u H t : ℕ, (d = 0 ∨ d = 1) ∧ b = 2 ^ d * u ∧ 40 ≤ H ∧ Odd t ∧
    27 * u = 1 + 32 * (1 + 2 ^ H * t)) ∨ ∃ m : ℕ, 64 ≤ m ∧ b = 2 ^ m + 243

theorem triplingAgreement_of_depthThreePositiveCovered {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ x, P x ↔ P (shortcutStep x)) (hW : TriplingRaisedWeightCompatible W)
    {b : ℕ} (hc : TriplingDepthThreePositiveCovered b) (hbelow : TriplingAgreementBelowWith W P b) :
    P b ↔ P (9 * b - 1) := by
  rcases hc with ⟨d, u, H, t, hd, rfl, hH, ht, hshape⟩ | ⟨m, hm, rfl⟩
  · have hphase : 3 = d + 2 ∨ 3 = d + 3 := by omega
    have hb : 2 ^ H * t < 2 ^ d * u := by
      have hu : 2 ^ H * t < u := by omega
      have hpow : 0 < (2 : ℕ) ^ d := by positivity
      exact hu.trans_le (by simpa only [Nat.one_mul] using Nat.mul_le_mul_right u hpow)
    exact (triplingDepthThree_adjacent_iff hp hphase hshape).mpr
      (triplingPositive_adjacentOne_of_long hp hW hH ht hb hbelow)
  · exact triplingAgreement_of_depthThree205Ray hp hW hm hbelow

#print axioms triplingDepthThree_adjacent_iff
#print axioms triplingPositive_commonLift
#print axioms triplingPositive_adjacentOne_of_long
#print axioms triplingAgreement_of_depthThree205Ray
#print axioms triplingAgreement_of_depthThreePositiveCovered

end CollatzConjecture
