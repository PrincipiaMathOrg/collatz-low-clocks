import Collatz.Ledger.TriplingClockTwentySevenEarlyShallow
import Collatz.Ledger.TriplingClockTwentyNineDeep

namespace CollatzConjecture

open Function

set_option maxRecDepth 12000
set_option maxHeartbeats 1800000

private theorem highOddLabel {P : ℕ → Prop} (hp : ∀ x, P x ↔ P (shortcutStep x))
    {k x y : ℕ} (he : shortcutStep^[k] x = y) : P x ↔ P y := by
  subst y
  induction k with
  | zero => rfl
  | succ k ih => rw [iterate_succ_apply']; exact ih.trans (hp _)

/-- Data for a paid comparison whose signed lower reference reaches 1 and
whose signed upper reference reaches -1. The lifted helper has numerator
`2 ^ (h + shift) * t - offset` and denominator `3 ^ exponent`. -/
structure TriplingRationalPositiveExitProfile where
  exponent : ℕ
  shift : ℕ
  offset : ℕ
  lowerClock : ℕ
  lowerExcess : ℕ
  upperClock : ℕ
  upperExcess : ℕ

def TriplingRationalPositiveExitProfile.Certified (r : TriplingRationalPositiveExitProfile) : Prop :=
  let m := r.exponent
  let q : ℤ := 3 ^ m
  let q' : ℤ := 3 ^ (m - 2)
  let a : ℤ := -(r.offset : ℤ)
  2 ≤ m ∧
    ((shortcutRationalNumeratorStep q)^[r.lowerClock] a = q ∧
      shortcutRationalOddCount q r.lowerClock a = m + r.lowerExcess) ∧
    ((shortcutRationalNumeratorStep q')^[r.upperClock] (a - q') = -q' ∧
      shortcutRationalOddCount q' r.upperClock (a - q') = m - 2 + r.upperExcess)

def TriplingRationalPositiveExitProfile.lowerDepth (r : TriplingRationalPositiveExitProfile) (h : ℕ) : ℕ :=
  h + r.shift - r.lowerClock

def TriplingRationalPositiveExitProfile.lowerIndex (r : TriplingRationalPositiveExitProfile) (h : ℕ) : ℕ :=
  r.lowerDepth h + 2 * r.lowerExcess - 2

def TriplingRationalPositiveExitProfile.upperIndex (r : TriplingRationalPositiveExitProfile) (h : ℕ) : ℕ :=
  h + r.shift - r.upperClock + r.upperExcess

/-- Replay the signed references of one paid comparison. The remaining upper
bits form an odd run, with the corresponding power of three explicit. -/
theorem triplingAgreement_of_rationalPositiveExitHelper {P : ℕ → Prop}
    (hp : ∀ x, P x ↔ P (shortcutStep x)) {h t c : ℕ} (ht : 0 < t)
    (r : TriplingRationalPositiveExitProfile) (hr : r.Certified)
    (hc : 0 < c) (hl : r.lowerClock ≤ h + r.shift) (hu : r.upperClock ≤ h + r.shift)
    (hshape : 3 ^ r.exponent * c + r.offset = 2 ^ (h + r.shift) * t)
    (hpaid : P c ↔ P (9 * c - 1)) :
    P (1 + 2 ^ r.lowerDepth h * (3 ^ r.lowerExcess * t)) ↔ P (3 ^ r.upperIndex h * t - 1) := by
  obtain ⟨hm, ⟨hlref, hlodds⟩, ⟨huref, huodds⟩⟩ := hr
  let q : ℤ := 3 ^ r.exponent
  let q' : ℤ := 3 ^ (r.exponent - 2)
  let l := r.lowerDepth h
  let u := h + r.shift - r.upperClock
  have hcast : q * (c : ℤ) + (r.offset : ℤ) = 2 ^ (h + r.shift) * (t : ℤ) := by
    dsimp only [q]
    exact_mod_cast hshape
  have hlpow : r.lowerClock + l = h + r.shift := by dsimp only [l, TriplingRationalPositiveExitProfile.lowerDepth]; omega
  have hupow : r.upperClock + u = h + r.shift := by dsimp only [u]; omega
  have hlshape : q * (c : ℤ) = -(r.offset : ℤ) + 2 ^ (r.lowerClock + l) * (t : ℤ) := by
    rw [hlpow]
    linarith only [hcast]
  have hmul : q' * 9 = q := by
    dsimp only [q, q']
    rw [show (9 : ℤ) = 3 ^ (2 : ℕ) by decide, ← pow_add, Nat.sub_add_cancel hm]
  have h9c : 1 ≤ 9 * c := by omega
  have hqcast : ((9 * c - 1 : ℕ) : ℤ) = 9 * (c : ℤ) - 1 := by
    rw [Nat.cast_sub h9c, Nat.cast_mul]
    norm_num
  have hushape : q' * ((9 * c - 1 : ℕ) : ℤ) =
      -(r.offset : ℤ) - q' + 2 ^ (r.upperClock + u) * (t : ℤ) := by
    rw [hqcast, mul_sub, ← mul_assoc, mul_one, hmul, hupow]
    linarith only [hcast]
  have h3odd (n : ℕ) : (3 : ℤ) ^ n % 2 = 1 := Int.odd_iff.mp ((by decide : Odd (3 : ℤ)).pow)
  have hlift := shortcutRational_lift_numerator (h3odd r.exponent) hlshape hlref hlodds
  have hulift := shortcutRational_lift_numerator (h3odd (r.exponent - 2)) hushape huref huodds
  have hlift' : (shortcutStep^[r.lowerClock] c : ℤ) =
      1 + 2 ^ l * (3 ^ r.lowerExcess * (t : ℤ)) := by
    apply mul_left_cancel₀ (by dsimp only [q]; positivity : q ≠ 0)
    rw [hlift, pow_add]
    dsimp only [q]
    ring
  have hulift' : (shortcutStep^[r.upperClock] (9 * c - 1) : ℤ) =
      -1 + 2 ^ u * (3 ^ r.upperExcess * (t : ℤ)) := by
    apply mul_left_cancel₀ (by dsimp only [q']; positivity : q' ≠ 0)
    rw [hulift, pow_add]
    dsimp only [q']
    ring
  have hleft : shortcutStep^[r.lowerClock] c = 1 + 2 ^ l * (3 ^ r.lowerExcess * t) := by
    exact_mod_cast hlift'
  have hright : shortcutStep^[r.upperClock] (9 * c - 1) = 2 ^ u * (3 ^ r.upperExcess * t) - 1 := by
    have he : (shortcutStep^[r.upperClock] (9 * c - 1) : ℤ) + 1 =
        2 ^ u * (3 ^ r.upperExcess * (t : ℤ)) := by linarith only [hulift']
    have hn : shortcutStep^[r.upperClock] (9 * c - 1) + 1 = 2 ^ u * (3 ^ r.upperExcess * t) := by
      exact_mod_cast he
    omega
  have hrun := adaptive_odd_shift u (3 ^ r.upperExcess * t) (by positivity)
  have hindex : 3 ^ u * (3 ^ r.upperExcess * t) = 3 ^ r.upperIndex h * t := by
    change 3 ^ u * (3 ^ r.upperExcess * t) = 3 ^ (u + r.upperExcess) * t
    rw [pow_add, mul_assoc]
  rw [hindex] at hrun
  exact (highOddLabel hp hleft).symm.trans
    (hpaid.trans ((highOddLabel hp hright).trans (highOddLabel hp hrun)))

/-- Compare two negative phase indices by paying two signed helpers into
one positive window. The clocks, exponents and last-edge price are inputs. -/
theorem triplingAgreement_of_rationalPositiveExitPairByWindow {P : ℕ → Prop}
    (hp : ∀ x, P x ↔ P (shortcutStep x)) {h t c c' : ℕ} (ht : Odd t)
    (r s : TriplingRationalPositiveExitProfile) (hr : r.Certified) (hs : s.Certified)
    (hc : 0 < c) (hc' : 0 < c')
    (hl : r.lowerClock ≤ h + r.shift) (hu : r.upperClock ≤ h + r.shift)
    (hl' : s.lowerClock ≤ h + s.shift) (hu' : s.upperClock ≤ h + s.shift)
    (hshape : 3 ^ r.exponent * c + r.offset = 2 ^ (h + r.shift) * t)
    (hshape' : 3 ^ s.exponent * c' + s.offset = 2 ^ (h + s.shift) * t)
    (hpaid : P c ↔ P (9 * c - 1)) (hpaid' : P c' ↔ P (9 * c' - 1))
    (hfirst : 4 ≤ r.lowerIndex h) (hsecond : 4 ≤ s.lowerIndex h)
    (hwindow : P (triplingMixedPhaseLabel t (r.lowerIndex h / 2) (r.lowerIndex h % 2)) ↔
      P (triplingMixedPhaseLabel t (s.lowerIndex h / 2) (s.lowerIndex h % 2))) :
    P (3 ^ r.upperIndex h * t - 1) ↔ P (3 ^ s.upperIndex h * t - 1) := by
  have hphase (x : TriplingRationalPositiveExitProfile) (hx : 4 ≤ x.lowerIndex h) :
      P (1 + 2 ^ x.lowerDepth h * (3 ^ x.lowerExcess * t)) ↔
        P (triplingMixedPhaseLabel t (x.lowerIndex h / 2) (x.lowerIndex h % 2)) := by
    have hindex : x.lowerIndex h / 2 + 1 = x.lowerDepth h / 2 + x.lowerExcess := by
      dsimp only [TriplingRationalPositiveExitProfile.lowerIndex] at hx ⊢
      omega
    have hparity : x.lowerIndex h % 2 = x.lowerDepth h % 2 := by
      dsimp only [TriplingRationalPositiveExitProfile.lowerIndex] at hx ⊢
      omega
    rw [hparity]
    exact triplingRationalBridgePhase hp ht hindex.symm
  have hleft := triplingAgreement_of_rationalPositiveExitHelper hp ht.pos r hr hc hl hu hshape hpaid
  have hright := triplingAgreement_of_rationalPositiveExitHelper hp ht.pos s hs hc' hl' hu' hshape' hpaid'
  exact hleft.symm.trans ((hphase r hfirst).trans
    (hwindow.trans ((hphase s hsecond).symm.trans hright)))

/-- The two-helper comparison with a full-cap bound on the positive window. -/
theorem triplingAgreement_of_rationalPositiveExitPair {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ x, P x ↔ P (shortcutStep x)) (hcap : ∀ c, W c ≤ 1048576 * c)
    {b h t c c' : ℕ} (ht : Odd t)
    (r s : TriplingRationalPositiveExitProfile) (hr : r.Certified) (hs : s.Certified)
    (hc : 0 < c) (hc' : 0 < c')
    (hl : r.lowerClock ≤ h + r.shift) (hu : r.upperClock ≤ h + r.shift)
    (hl' : s.lowerClock ≤ h + s.shift) (hu' : s.upperClock ≤ h + s.shift)
    (hshape : 3 ^ r.exponent * c + r.offset = 2 ^ (h + r.shift) * t)
    (hshape' : 3 ^ s.exponent * c' + s.offset = 2 ^ (h + s.shift) * t)
    (hpaid : P c ↔ P (9 * c - 1)) (hpaid' : P c' ↔ P (9 * c' - 1))
    (hfirst : 4 ≤ r.lowerIndex h) (horder : r.lowerIndex h < s.lowerIndex h)
    (hwindow : 1048576 * triplingPositiveSmallPhaseBase t (s.lowerIndex h - 1) < W b)
    (hbelow : TriplingAgreementBelowWith W P b) :
    P (3 ^ r.upperIndex h * t - 1) ↔ P (3 ^ s.upperIndex h * t - 1) :=
  triplingAgreement_of_rationalPositiveExitPairByWindow hp ht r s hr hs hc hc' hl hu hl' hu'
    hshape hshape' hpaid hpaid' hfirst (by omega)
    (triplingPositive_smallPhaseCapWindow hp hcap ht hfirst horder hwindow hbelow)

def triplingClockTwentySevenHighOddFirst : TriplingRationalPositiveExitProfile :=
  ⟨5, 7, 175, 8, 0, 7, 0⟩

def triplingClockTwentySevenHighOddSecond : TriplingRationalPositiveExitProfile :=
  ⟨16, 24, 22158056, 42, 2, 24, 1⟩

private theorem clock27HighFirstCertified : triplingClockTwentySevenHighOddFirst.Certified := by
  unfold TriplingRationalPositiveExitProfile.Certified
  decide

private theorem clock27HighSecondCertified : triplingClockTwentySevenHighOddSecond.Certified := by
  unfold TriplingRationalPositiveExitProfile.Certified
  decide

private def clock27HighFirst : EarlySignedAffine :=
  ⟨35800743598507, 216905884017408⟩

private def clock27HighSecond : EarlySignedAffine :=
  ⟨26489159087896, 160489808068608⟩

private def clock27HighPrice : EarlySignedAffine :=
  ⟨45310316116860, 274521509459532⟩

private theorem clock27HighFirstCheck :
    triplingFundedAffineCheck clock27HighPrice ⟨322206692386562, 1952152956156672⟩ (0, 0)
      clock27HighFirst [⟨clock27HighFirst, false, false, 0, 0⟩] = true := by decide

private theorem clock27HighSecondCheck :
    triplingFundedAffineCheck clock27HighPrice ⟨238402431791063, 1444408272617472⟩ (0, 0)
      clock27HighSecond [⟨clock27HighSecond, false, false, 0, 0⟩] = true := by decide

private theorem clock27PositivePriceStep (k : ℕ) (hk : 2 ≤ k) :
    triplingPositiveSmallPhaseBase 1 (k + 2) ≤ 3 * triplingPositiveSmallPhaseBase 1 k := by
  unfold triplingPositiveSmallPhaseBase
  rw [show (k + 2) % 2 = k % 2 by omega, show (k + 2) / 2 - 1 = k / 2 - 1 + 1 by omega, pow_succ]
  simp only [mul_one]
  calc
    _ ≤ 3 + (if k % 2 = 0 then 12 else 24) * (3 ^ (k / 2 - 1) * 3) :=
      Nat.add_le_add_right (by decide) _
    _ = _ := by ring

private theorem clock27PositivePriceCoefficient (n : ℕ) :
    3 * 1048576 * triplingPositiveSmallPhaseBase 1 (90 + n) + 2 < 2 ^ (95 + n) := by
  induction n using Nat.twoStepInduction with
  | zero => decide
  | one => decide
  | more n ih _ =>
    rw [show 90 + (n + 2) = (90 + n) + 2 by omega, show 95 + (n + 2) = (95 + n) + 2 by omega,
      pow_add, show (2 : ℕ) ^ 2 = 4 by decide]
    calc
      _ ≤ 3 * 1048576 * (3 * triplingPositiveSmallPhaseBase 1 (90 + n)) + 2 :=
        Nat.add_le_add_right (Nat.mul_le_mul_left _ (clock27PositivePriceStep _ (by omega))) _
      _ ≤ 3 * (3 * 1048576 * triplingPositiveSmallPhaseBase 1 (90 + n) + 2) := by
        ring_nf
        omega
      _ < 3 * 2 ^ (95 + n) := Nat.mul_lt_mul_of_pos_left ih (by decide)
      _ ≤ _ := by rw [mul_comm 3]; exact Nat.mul_le_mul_left _ (by decide)

/-- Both parity classes of the long odd run pay the last positive comparison.
The coefficient inequality propagates whenever the odd run gains two bits. -/
theorem triplingClockTwentySevenHighOdd_windowBudget {b h t v : ℕ} (hh : 94 ≤ h) (ht : 0 < t)
    (hshape : v + 1 = 2 ^ h * t) (hraw : 2 * v ≤ 3 * b) :
    1048576 * triplingPositiveSmallPhaseBase t (h - 4) < b := by
  have hcoef := clock27PositivePriceCoefficient (h - 94)
  rw [show 90 + (h - 94) = h - 4 by omega, show 95 + (h - 94) = h + 1 by omega] at hcoef
  have hscale (k : ℕ) : triplingPositiveSmallPhaseBase t k ≤ triplingPositiveSmallPhaseBase 1 k * t := by
    unfold triplingPositiveSmallPhaseBase
    rw [add_mul, one_mul, mul_one, mul_assoc]
    exact Nat.add_le_add_right ht _
  have hm : 3 * 1048576 * triplingPositiveSmallPhaseBase t (h - 4) + 2 < 2 ^ (h + 1) * t := by
    calc
      _ ≤ 3 * 1048576 * (triplingPositiveSmallPhaseBase 1 (h - 4) * t) + 2 * t :=
        Nat.add_le_add (Nat.mul_le_mul_left _ (hscale _)) (by omega)
      _ = (3 * 1048576 * triplingPositiveSmallPhaseBase 1 (h - 4) + 2) * t := by ring
      _ < _ := Nat.mul_lt_mul_of_pos_right hcoef ht
  rw [show (2 : ℕ) ^ (h + 1) * t = 2 * (2 ^ h * t) by rw [pow_succ]; ring, ← hshape] at hm
  omega

theorem triplingAgreement_of_clockTwentySevenHighOddCofactorByWindow {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ x, P x ↔ P (shortcutStep x)) (hW : TriplingRaisedWeightCompatible W)
    {b h t v : ℕ} (hh : 20 ≤ h) (ht : Odd t)
    (hres : v % 411782264189298 = 67965474175291)
    (hshape : v + 1 = 2 ^ h * t) (hraw : 2 * v ≤ 3 * b)
    (hwindow : P (triplingMixedPhaseLabel t ((h - 16) / 2) ((h - 16) % 2)) ↔
      P (triplingMixedPhaseLabel t ((h - 3) / 2) ((h - 3) % 2)))
    (hbelow : TriplingAgreementBelowWith W P b) : P v ↔ P (3 * v + 2) := by
  let j := v / 411782264189298
  have hv : v = 67965474175291 + 411782264189298 * j := by
    rw [← hres]
    exact (Nat.mod_add_div _ _).symm
  have hb : clock27HighPrice.value j ≤ b := by
    change 45310316116860 + 274521509459532 * j ≤ b
    rw [hv] at hraw
    omega
  let c := clock27HighFirst.value j
  let c' := clock27HighSecond.value j
  have hc : 0 < c := by change 0 < 35800743598507 + 216905884017408 * j; positivity
  have hc' : 0 < c' := by change 0 < 26489159087896 + 160489808068608 * j; positivity
  have ha := triplingAgreement_of_fundedAffineCheck hp hW clock27HighFirstCheck hb hbelow
  have ha' := triplingAgreement_of_fundedAffineCheck hp hW clock27HighSecondCheck hb hbelow
  have hpaid : P c ↔ P (9 * c - 1) := by
    convert ha using 2
    change 9 * (35800743598507 + 216905884017408 * j) - 1 = 322206692386562 + 1952152956156672 * j
    omega
  have hpaid' : P c' ↔ P (9 * c' - 1) := by
    convert ha' using 2
    change 9 * (26489159087896 + 160489808068608 * j) - 1 = 238402431791063 + 1444408272617472 * j
    omega
  have hhelper : 3 ^ triplingClockTwentySevenHighOddFirst.exponent * c +
      triplingClockTwentySevenHighOddFirst.offset = 2 ^ (h + triplingClockTwentySevenHighOddFirst.shift) * t := by
    change 243 * (35800743598507 + 216905884017408 * j) + 175 = 2 ^ (h + 7) * t
    rw [show (2 : ℕ) ^ (h + 7) * t = 128 * (2 ^ h * t) by rw [pow_add]; ring,
      ← hshape, hv]
    ring
  have hhelper' : 3 ^ triplingClockTwentySevenHighOddSecond.exponent * c' +
      triplingClockTwentySevenHighOddSecond.offset = 2 ^ (h + triplingClockTwentySevenHighOddSecond.shift) * t := by
    change 43046721 * (26489159087896 + 160489808068608 * j) + 22158056 = 2 ^ (h + 24) * t
    rw [show (2 : ℕ) ^ (h + 24) * t = 16777216 * (2 ^ h * t) by rw [pow_add]; ring,
      ← hshape, hv]
    ring
  have hi : triplingClockTwentySevenHighOddFirst.lowerIndex h = h - 3 := by
    change h + 7 - 8 + 2 * 0 - 2 = h - 3
    omega
  have hi' : triplingClockTwentySevenHighOddSecond.lowerIndex h = h - 16 := by
    change h + 24 - 42 + 2 * 2 - 2 = h - 16
    omega
  have hwin : P (triplingMixedPhaseLabel t (triplingClockTwentySevenHighOddSecond.lowerIndex h / 2)
      (triplingClockTwentySevenHighOddSecond.lowerIndex h % 2)) ↔
      P (triplingMixedPhaseLabel t (triplingClockTwentySevenHighOddFirst.lowerIndex h / 2)
        (triplingClockTwentySevenHighOddFirst.lowerIndex h % 2)) := by
    simpa only [hi, hi'] using hwindow
  have hbridge := triplingAgreement_of_rationalPositiveExitPairByWindow hp ht
    triplingClockTwentySevenHighOddSecond triplingClockTwentySevenHighOddFirst
    clock27HighSecondCertified clock27HighFirstCertified hc' hc
    (by change 42 ≤ h + 24; omega) (by change 24 ≤ h + 24; omega)
    (by change 8 ≤ h + 7; omega) (by change 7 ≤ h + 7; omega)
    hhelper' hhelper hpaid' hpaid (by rw [hi']; omega) (by rw [hi]; omega) hwin
  have hupper : triplingClockTwentySevenHighOddFirst.upperIndex h = h := by
    change h + 7 - 7 + 0 = h
    omega
  have hupper' : triplingClockTwentySevenHighOddSecond.upperIndex h = h + 1 := by
    change h + 24 - 24 + 1 = h + 1
    omega
  rw [hupper, hupper'] at hbridge
  have he : v = 2 ^ h * t - 1 := by omega
  have he' : 3 * v + 2 = 2 ^ h * (3 * t) - 1 := by
    rw [← mul_left_comm 3, ← hshape]
    omega
  have hl : P v ↔ P (3 ^ h * t - 1) := by
    nth_rw 1 [he]
    exact highOddLabel hp (adaptive_odd_shift h t ht.pos)
  have hr : P (3 * v + 2) ↔ P (3 ^ (h + 1) * t - 1) := by
    rw [he']
    have he'' := adaptive_odd_shift h (3 * t) (Nat.mul_pos (by decide) ht.pos)
    rw [show (3 : ℕ) ^ h * (3 * t) = 3 ^ (h + 1) * t by rw [pow_succ, mul_assoc]] at he''
    exact highOddLabel hp he''
  exact hl.trans (hbridge.symm.trans hr.symm)

/-- At clock 27 an arbitrarily long odd run is funded by two exact light
comparisons and a positive window of length thirteen. -/
theorem triplingAgreement_of_clockTwentySevenHighOddCofactor {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ x, P x ↔ P (shortcutStep x)) (hW : TriplingRaisedWeightCompatible W)
    {b h t v : ℕ} (hh : 94 ≤ h) (ht : Odd t)
    (hres : v % 411782264189298 = 67965474175291)
    (hshape : v + 1 = 2 ^ h * t) (hraw : 2 * v ≤ 3 * b)
    (hbelow : TriplingAgreementBelowWith W P b) : P v ↔ P (3 * v + 2) := by
  have hprice : 1048576 * triplingPositiveSmallPhaseBase t (h - 3 - 1) < W b := by
    rw [show h - 3 - 1 = h - 4 by omega]
    exact (triplingClockTwentySevenHighOdd_windowBudget hh ht.pos hshape hraw).trans_le
      ((extendedTriplingWeight_ge b).trans (hW.1 b))
  have hw := triplingPositive_smallPhaseCapWindow hp hW.2.1 ht
    (a := h - 16) (z := h - 3) (by omega) (by omega) hprice hbelow
  exact triplingAgreement_of_clockTwentySevenHighOddCofactorByWindow hp hW (by omega) ht hres hshape hraw hw hbelow

theorem triplingClockTwentySevenTopRawBudget {d D u v : ℕ}
    (hdeep : (d = 38 ∧ D = 41) ∨ (d = 39 ∧ D = 42))
    (hshape : 3 ^ D * u = 1 + 2 ^ 27 * v) : 2 * v ≤ 3 * (2 ^ d * u) := by
  have hcoef : 2 * 3 ^ D ≤ 3 * 2 ^ (d + 27) := by
    rcases hdeep with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> decide
  apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < (3 : ℕ) ^ D)
  calc
    _ = (2 * 3 ^ D) * v := by ring
    _ ≤ (3 * 2 ^ (d + 27)) * v := Nat.mul_le_mul_right _ hcoef
    _ ≤ 3 * (2 ^ d * (3 ^ D * u)) := by
      rw [hshape, show 3 * (2 ^ d * (1 + 2 ^ 27 * v)) = 3 * 2 ^ d + (3 * 2 ^ (d + 27)) * v by
        rw [pow_add]
        ring]
      exact Nat.le_add_left _ _
    _ = _ := by ring

theorem triplingAgreement_of_clockTwentySevenTopReturnWith {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ x, P x ↔ P (shortcutStep x)) (hW : TriplingRaisedWeightCompatible W)
    {d D u v : ℕ} (hdeep : (d = 38 ∧ D = 41) ∨ (d = 39 ∧ D = 42))
    (hshape : 3 ^ D * u = 1 + 2 ^ 27 * v) (hv : Odd v) (hadm : (2 ^ d * u) % 9 = 1)
    (hconnect : v % 411782264189298 = 67965474175291 → 2 * v ≤ 3 * (2 ^ d * u) →
      (P v ↔ P (3 * v + 2)))
    (hbelow : TriplingAgreementBelowWith W P (2 ^ d * u)) : P (2 ^ d * u) ↔ P (9 * (2 ^ d * u) - 1) := by
  have hd : 13 ≤ d := by rcases hdeep with h | h <;> omega
  have hDlo : 30 ≤ D := by rcases hdeep with h | h <;> omega
  have hDhi : D ≤ 42 := by rcases hdeep with h | h <;> omega
  have hD : D = d + 2 ∨ D = d + 3 := by rcases hdeep with h | h <;> omega
  have hres : v % 411782264189298 = 67965474175291 :=
    triplingUpperCofactorResidue (m := 30) (r := 67965474175291) hDlo (by decide) hshape hv (by decide)
  have hcmp := hconnect hres (triplingClockTwentySevenTopRawBudget hdeep hshape)
  apply triplingAgreement_of_twelveBitScaledClockReturn hp hW hd hDhi hD
    (by decide) (k := 0) (E := 1) (A := 2) (by decide) hshape (by decide) (by decide) _ hadm hbelow
  simpa only [pow_zero, Nat.div_one, pow_one, Nat.add_comm 2] using hcmp.symm

/-- The two phase-3 profiles that can lack the direct raw clock-27 budget
have the common long odd-run exit under the existing rank. -/
theorem triplingAgreement_of_clockTwentySevenHighOddReturn {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ x, P x ↔ P (shortcutStep x)) (hW : TriplingRaisedWeightCompatible W)
    {d D u v h t : ℕ} (hdeep : (d = 38 ∧ D = 41) ∨ (d = 39 ∧ D = 42))
    (hshape : 3 ^ D * u = 1 + 2 ^ 27 * v) (hv : Odd v) (hadm : (2 ^ d * u) % 9 = 1)
    (hh : 94 ≤ h) (ht : Odd t) (hrun : v + 1 = 2 ^ h * t)
    (hbelow : TriplingAgreementBelowWith W P (2 ^ d * u)) : P (2 ^ d * u) ↔ P (9 * (2 ^ d * u) - 1) :=
  triplingAgreement_of_clockTwentySevenTopReturnWith hp hW hdeep hshape hv hadm
    (fun hr hprice => triplingAgreement_of_clockTwentySevenHighOddCofactor hp hW hh ht hr hrun hprice hbelow) hbelow

#print axioms triplingAgreement_of_rationalPositiveExitHelper
#print axioms triplingAgreement_of_rationalPositiveExitPairByWindow
#print axioms triplingAgreement_of_rationalPositiveExitPair
#print axioms triplingClockTwentySevenHighOdd_windowBudget
#print axioms triplingAgreement_of_clockTwentySevenHighOddCofactor
#print axioms triplingAgreement_of_clockTwentySevenHighOddCofactorByWindow
#print axioms triplingAgreement_of_clockTwentySevenTopReturnWith
#print axioms triplingAgreement_of_clockTwentySevenHighOddReturn

end CollatzConjecture
