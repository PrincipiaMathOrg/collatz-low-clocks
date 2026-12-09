import Collatz.Ledger.TriplingPhaseSixSignedDrop
import Collatz.Ledger.TriplingSignedThreeBasin
import Collatz.Community.Ledger.TriplingInitialInterval38

namespace CollatzConjecture

open Function

private theorem signedIntervalAnchor_label {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {i a b : ℕ} (h : shortcutStep^[i] a = b) : P a ↔ P b := by
  subst b
  induction i with
  | zero => rfl
  | succ i ih => rw [iterate_succ_apply']; exact ih.trans (hp _)

/-- A signed word reaching minus one supplies an ordinary visitor. Extra
ternary factors in the lift can also be transferred into its inverse odd run. -/
theorem triplingAgreement_of_signedIntervalVisitors {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b x i j k A L o p t : ℕ}
    (hleft : shortcutStep^[i] b = shortcutStep^[j] x)
    (hright : shortcutStep^[k] (9 * b - 1) = 2 ^ L * (3 ^ p * t) - A)
    (hpos : A < 2 ^ L * (3 ^ p * t)) (hword : TriplingSignedClock A 1 L o)
    (hx : 0 < x) (ht : 0 < t) (hy : 0 < 2 ^ (o + p) * t - 1)
    (hxPrice : 38 * x < W b) (hyPrice : 38 * (2 ^ (o + p) * t - 1) < W b)
    (hbelow : TriplingAgreementBelowWith W P b) : P b ↔ P (9 * b - 1) := by
  have hupper := triplingSignedClock_replay hword hpos
  have hdonor : shortcutStep^[o + p] (2 ^ (o + p) * t - 1) = 3 ^ o * (3 ^ p * t) - 1 := by
    rw [adaptive_odd_shift (o + p) t ht, pow_add, mul_assoc]
  have hl := (signedIntervalAnchor_label hp hleft).trans
    ((signedIntervalAnchor_label hp (rfl : shortcutStep^[j] x = shortcutStep^[j] x)).symm.trans
      (TriplingInitialInterval38.initial_interval hp hW hbelow hx hxPrice))
  have hr := (signedIntervalAnchor_label hp hright).trans ((signedIntervalAnchor_label hp hupper).trans
    ((signedIntervalAnchor_label hp hdonor).symm.trans
      (TriplingInitialInterval38.initial_interval hp hW hbelow hy hyPrice)))
  exact hl.trans hr.symm

/-- A pair of affine interval visitors under the original parent budget. -/
structure TriplingSignedIntervalProgression where
  base : ℕ
  baseStride : ℕ
  lower : ℕ
  lowerStride : ℕ
  lift : ℕ
  liftStride : ℕ
  lowerClock : ℕ
  lowerVisitorClock : ℕ
  upperClock : ℕ
  offset : ℕ
  signedClock : ℕ
  signedOdds : ℕ
  extraOdds : ℕ

namespace TriplingSignedIntervalProgression

def certified (r : TriplingSignedIntervalProgression) : Prop :=
  let dyad := 2 ^ r.signedClock * 3 ^ r.extraOdds
  let visits := 2 ^ (r.signedOdds + r.extraOdds)
  0 < r.base ∧ 0 < r.lower ∧ 0 < r.lift ∧ r.offset < dyad * r.lift ∧ 1 < visits * r.lift ∧
    2 ^ r.lowerClock ∣ r.baseStride ∧ 2 ^ r.lowerVisitorClock ∣ r.lowerStride ∧
    2 ^ r.upperClock ∣ 9 * r.baseStride ∧
    shortcutStep^[r.lowerClock] r.base = shortcutStep^[r.lowerVisitorClock] r.lower ∧
    shortcutSlope r.lowerClock r.base * (r.baseStride / 2 ^ r.lowerClock) =
      shortcutSlope r.lowerVisitorClock r.lower * (r.lowerStride / 2 ^ r.lowerVisitorClock) ∧
    shortcutStep^[r.upperClock] (9 * r.base - 1) = dyad * r.lift - r.offset ∧
    shortcutSlope r.upperClock (9 * r.base - 1) * (9 * r.baseStride / 2 ^ r.upperClock) = dyad * r.liftStride ∧
    TriplingSignedClock r.offset 1 r.signedClock r.signedOdds ∧
    38 * r.lower < r.base ∧ 38 * r.lowerStride ≤ r.baseStride ∧
    38 * (visits * r.lift - 1) < r.base ∧ 38 * (visits * r.liftStride) ≤ r.baseStride

instance (r : TriplingSignedIntervalProgression) : Decidable r.certified := by
  unfold certified
  infer_instance

private theorem affine {clock x stride : ℕ} (h : 2 ^ clock ∣ stride) (j : ℕ) :
    shortcutStep^[clock] (x + stride * j) =
      shortcutStep^[clock] x + (shortcutSlope clock x * (stride / 2 ^ clock)) * j := by
  have hs : stride = 2 ^ clock * (stride / 2 ^ clock) := (Nat.mul_div_cancel' h).symm
  conv_lhs => rw [hs, mul_assoc, shortcutIterate_add_pow, ← mul_assoc]

set_option maxHeartbeats 1200000 in
theorem agreement {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {r : TriplingSignedIntervalProgression} (hc : r.certified) (j : ℕ)
    (hbelow : TriplingAgreementBelowWith W P (r.base + r.baseStride * j)) :
    P (r.base + r.baseStride * j) ↔ P (9 * (r.base + r.baseStride * j) - 1) := by
  let b := r.base + r.baseStride * j
  let x := r.lower + r.lowerStride * j
  let t := r.lift + r.liftStride * j
  let dyad := 2 ^ r.signedClock * 3 ^ r.extraOdds
  let visits := 2 ^ (r.signedOdds + r.extraOdds)
  obtain ⟨hb, hx, ht, ho, hy, hd₁, hd₂, hd₃, hseed, hslope, hupper, hus, hw, hxp, hxs, hyp, hys⟩ := hc
  change r.offset < dyad * r.lift at ho
  change 1 < visits * r.lift at hy
  change shortcutStep^[r.upperClock] (9 * r.base - 1) = dyad * r.lift - r.offset at hupper
  change shortcutSlope r.upperClock (9 * r.base - 1) * (9 * r.baseStride / 2 ^ r.upperClock) =
    dyad * r.liftStride at hus
  change 38 * (visits * r.lift - 1) < r.base at hyp
  change 38 * (visits * r.liftStride) ≤ r.baseStride at hys
  have hL : shortcutStep^[r.lowerClock] b = shortcutStep^[r.lowerVisitorClock] x := by
    simp only [b, x, affine hd₁, affine hd₂, hseed, hslope]
  have hQ : 9 * b - 1 = (9 * r.base - 1) + (9 * r.baseStride) * j := by
    dsimp only [b]
    rw [mul_add, ← mul_assoc]
    omega
  have hR : shortcutStep^[r.upperClock] (9 * b - 1) = dyad * t - r.offset := by
    rw [hQ, affine hd₃, hupper, hus]
    dsimp only [t]
    rw [mul_add, ← mul_assoc]
    omega
  have htx : r.offset < dyad * t := by
    dsimp only [t]
    rw [mul_add]
    omega
  have hty : 0 < visits * t - 1 := by dsimp only [t]; rw [mul_add]; omega
  have hbound : b ≤ W b := (extendedTriplingWeight_ge b).trans (hW.1 b)
  have px : 38 * x < W b := by
    refine Nat.lt_of_lt_of_le ?_ hbound
    dsimp only [x, b]
    rw [mul_add, ← mul_assoc]
    have hs := Nat.mul_le_mul_right j hxs
    omega
  have py : 38 * (visits * t - 1) < W b := by
    refine Nat.lt_of_lt_of_le ?_ hbound
    dsimp only [t, b]
    rw [mul_add, ← mul_assoc]
    have hlin : visits * r.lift + (visits * r.liftStride) * j - 1 =
        (visits * r.lift - 1) + (visits * r.liftStride) * j := by omega
    rw [hlin, mul_add, ← mul_assoc]
    have hs := Nat.mul_le_mul_right j hys
    omega
  exact triplingAgreement_of_signedIntervalVisitors hp hW hL (by simpa only [dyad, mul_assoc] using hR)
    (by simpa only [dyad, mul_assoc] using htx) hw
    (by dsimp only [x]; omega) (by dsimp only [t]; omega) hty px py hbelow

end TriplingSignedIntervalProgression

def triplingPhaseSixAnchorRows : List TriplingSignedIntervalProgression := [
  ⟨16510600, 18874368, 386967, 442368, 17218, 19683, 10, 3, 10, 79, 11, 3, 0⟩,
  ⟨16243984, 37748736, 190359, 442368, 8470, 19683, 11, 3, 11, 79, 11, 3, 0⟩,
  ⟨3575944, 9437184, 23572, 62208, 22375, 59049, 12, 0, 12, 29, 8, 2, 0⟩,
  ⟨9249040, 18874368, 30484, 62208, 28936, 59049, 13, 0, 13, 29, 8, 2, 0⟩
]

set_option maxRecDepth 5000 in
set_option maxHeartbeats 800000 in
private theorem triplingPhaseSixAnchorRows_certified :
    ∀ r ∈ triplingPhaseSixAnchorRows, r.certified := by
  decide

def TriplingPhaseSixAnchoredIntervalCovered (b : ℕ) : Prop :=
  ∃ r ∈ triplingPhaseSixAnchorRows, ∃ j, b = r.base + r.baseStride * j

theorem triplingAgreement_of_phaseSixAnchoredIntervalCovered {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b : ℕ} (h : TriplingPhaseSixAnchoredIntervalCovered b) (hbelow : TriplingAgreementBelowWith W P b) :
    P b ↔ P (9 * b - 1) := by
  obtain ⟨r, hr, j, rfl⟩ := h
  exact TriplingSignedIntervalProgression.agreement hp hW (triplingPhaseSixAnchorRows_certified r hr) j hbelow

#print axioms triplingAgreement_of_signedIntervalVisitors
#print axioms TriplingSignedIntervalProgression.agreement
#print axioms triplingAgreement_of_phaseSixAnchoredIntervalCovered

end CollatzConjecture
