import Collatz.Community.Ledger.PureScaledOffsetRelay

namespace CollatzConjecture.PureDeepHalvingCrossedExits
open Function TriplingNineStackedThree ScaledSignedPeriodicPump
open private liftedSignedValue from Collatz.Community.Ledger.PureScaledOffsetRelay
open private parentExits boundedOffset from Collatz.Community.Ledger.PureDyadicShiftedDonor
open private callerShape row from Collatz.Community.Ledger.PureDyadicBetweenGrades24

set_option exponentiation.threshold 20000
set_option maxRecDepth 16000
set_option maxHeartbeats 20000000

structure Row where
  power : ℕ
  phase : ℕ
  offset : ℕ
  factor : ℕ

def rows : Fin 8 → Row := ![
  ⟨21, 8846036619, 185746432868, 4⟩,
  ⟨21, 9329647929, 186970872932, 4⟩,
  ⟨21, 1770962586, 194317513316, 4⟩,
  ⟨21, 5639853066, 204113033828, 4⟩,
  ⟨22, 10725743436, 530076985900, 7⟩,
  ⟨22, 11451160401, 533750306092, 7⟩,
  ⟨22, 15803662191, 555790227244, 7⟩,
  ⟨22, 21606997911, 585176788780, 7⟩
]

def Row.scale (s : Row) : ℕ := 3^s.power
def Row.slip (s : Row) : ℕ := 12+s.power
def Row.exponent (s : Row) (t : ℕ) : ℕ := 822+s.power+66*t
def Row.grade (s : Row) (v : ℕ) : ℕ := s.phase+s.scale*v
def Row.donor (s : Row) (t : ℕ) : ℕ :=
  244+576*(2^(s.exponent t)/(576*s.scale)-(s.offset+s.scale*244)/(576*s.scale))

abbrev parent := PureScaledOffsetRelay.parent

private structure Verified (s : Row) : Prop where
  oddScale : 2*(s.scale/2)+1=s.scale
  offsetPos : 0<s.offset
  phaseBound : s.phase<s.scale
  base : Nat.powMod 2 (s.exponent s.phase) (576*s.scale) = (s.offset+s.scale*244)%(576*s.scale)
  loop : ((s.offset+s.scale*244)%(576*s.scale) *
      Nat.powMod 2 (66*s.scale) (576*s.scale))%(576*s.scale) = (s.offset+s.scale*244)%(576*s.scale)
  rowOffset : s.offset+s.scale*244 ≤ (2:ℕ)^(s.exponent 0)
  factorPos : 1 ≤ s.factor
  factorSlope : s.factor*2^(s.exponent 0) ≤ s.scale*2^812
  factorOffset : 12*s.scale<s.factor*s.offset
  windowLow : s.scale*2^809+s.offset≤2^(s.exponent 0)
  windowHigh : 2^(s.exponent 0) ≤ s.scale*2^810
  cStart : (step (s.scale:ℤ))^[19+s.power] (-(s.offset:ℤ)) = -(17*(s.scale:ℤ))
  cStartSlope : slope (s.scale:ℤ) (19+s.power) (-(s.offset:ℤ)) = (3:ℤ)^(6+s.power)
  cCycle : (step (s.scale:ℤ))^[11] (-(17*(s.scale:ℤ))) = -(17*(s.scale:ℤ))
  cCycleSlope : slope (s.scale:ℤ) 11 (-(17*(s.scale:ℤ))) = (3:ℤ)^7
  highStart : (step (s.scale:ℤ))^[15+s.power] (-(9*(s.offset:ℤ)+(s.scale:ℤ))) = -(s.scale:ℤ)
  highStartSlope : slope (s.scale:ℤ) (15+s.power) (-(9*(s.offset:ℤ)+(s.scale:ℤ))) = (3:ℤ)^(s.power-1)
  highCycle : (step (s.scale:ℤ))^[1] (-(s.scale:ℤ)) = -(s.scale:ℤ)
  highCycleSlope : slope (s.scale:ℤ) 1 (-(s.scale:ℤ)) = 3
  powerPos : 1 ≤ s.power

private theorem verified (i : Fin 8) : Verified (rows i) := by
  fin_cases i <;> constructor <;> decide +kernel

private theorem slopeAdd (d x : ℤ) (n m : ℕ) :
    slope d (n+m) x = slope d n x * slope d m ((step d)^[n] x) := by
  induction n generalizing x with
  | zero => simp [ScaledSignedPeriodicPump.slope]
  | succ n ih =>
    rw [Nat.succ_add]
    simp only [ScaledSignedPeriodicPump.slope, iterate_succ_apply, ih, mul_assoc]

private theorem repeatedCycle (d y : ℤ) (clock odds repeats : ℕ)
    (cycle : (step d)^[clock] y = y) (weight : slope d clock y = (3:ℤ)^odds) :
    (step d)^[clock*repeats] y = y ∧ slope d (clock*repeats) y = (3:ℤ)^(odds*repeats) := by
  induction repeats with
  | zero => simp [ScaledSignedPeriodicPump.slope]
  | succ n ih =>
    constructor
    · rw [Nat.mul_succ, iterate_add_apply, cycle, ih.1]
    · rw [Nat.mul_succ, slopeAdd, ih.1, ih.2, weight, Nat.mul_succ, pow_add]

private theorem trace (d x y : ℤ) (pre clock repeats a b : ℕ)
    (seed : (step d)^[pre] x = y) (seedWeight : slope d pre x = (3:ℤ)^a)
    (cycle : (step d)^[clock] y = y) (cycleWeight : slope d clock y = (3:ℤ)^b) :
    (step d)^[pre+clock*repeats] x = y ∧ slope d (pre+clock*repeats) x = (3:ℤ)^(a+b*repeats) := by
  have h := repeatedCycle d y clock b repeats cycle cycleWeight
  constructor
  · rw [Nat.add_comm pre (clock*repeats), iterate_add_apply, seed, h.1]
  · rw [slopeAdd, seed, seedWeight, h.2, pow_add]

private theorem rowResidue {s : Row} (valid : Verified s) (v : ℕ) :
    (2:ℕ)^(s.exponent (s.grade v))%(576*s.scale)=(s.offset+s.scale*244)%(576*s.scale) := by
  induction v with
  | zero => simpa [Row.grade, Nat.powMod_def] using valid.base
  | succ v ih =>
    have period : s.exponent (s.grade (v+1)) = s.exponent (s.grade v)+66*s.scale := by
      unfold Row.exponent Row.grade
      ring
    change (2:ℕ)^(s.exponent (s.grade (v+1)))%(576*s.scale)=_
    rw [period,pow_add,Nat.mul_mod,ih]
    simpa only [Nat.powMod_def] using valid.loop

private theorem exactDonor {s : Row} (valid : Verified s) (v : ℕ) :
    s.scale*s.donor (s.grade v)+s.offset=2^(s.exponent (s.grade v)) := by
  let t := s.grade v
  let d := s.offset+s.scale*244
  let m := 576*s.scale
  let x : ℕ := 2^(s.exponent t)
  have small : d≤x :=
    valid.rowOffset.trans (Nat.pow_le_pow_right (by decide) (by unfold Row.exponent; omega))
  have quot : d/m≤x/m := Nat.div_le_div_right small
  have hx := Nat.mod_add_div x m
  have hd := Nat.mod_add_div d m
  have rem : x%m=d%m := rowResidue valid v
  rw [rem] at hx
  calc
    _ = d+m*(x/m-d/m) := by unfold Row.donor d m x t; ring
    _ = (d%m+m*(d/m))+m*(x/m-d/m) := by rw [hd]
    _ = d%m+m*((x/m-d/m)+d/m) := by ring
    _ = _ := by rw [Nat.sub_add_cancel quot]; exact hx

private theorem unscale {s : Row} (valid : Verified s) (n x y : ℕ)
    (eq : (step (s.scale:ℤ))^[n] ((s.scale:ℤ)*(x:ℤ)) = (s.scale:ℤ)*(y:ℤ)) :
    shortcutStep^[n] x=y := by
  have odd : 2*((s.scale/2:ℕ):ℤ)+1=(s.scale:ℤ) := by exact_mod_cast valid.oddScale
  have iterate := physicalIterate (s.scale/2) n x
  rw [odd,eq] at iterate
  have pos : (s.scale:ℤ)≠0 := by unfold Row.scale; positivity
  exact_mod_cast (mul_left_cancel₀ pos iterate).symm

private theorem exitsFor {s : Row} (valid : Verified s) (v : ℕ) :
    let t := s.grade v
    shortcutStep^[s.exponent t] (s.donor t)=3^(517+42*t)-17 ∧
      shortcutStep^[s.exponent t] (9*s.donor t-1)=3^(808+66*t)-1 := by
  let t := s.grade v
  have exactZ : (s.scale:ℤ)*(s.donor t:ℤ)+(s.offset:ℤ)=(2:ℤ)^s.exponent t := by
    exact_mod_cast exactDonor valid v
  have positive : 1 ≤ s.donor t := by unfold Row.donor; omega
  have highPositive : 1≤9*s.donor t := by omega
  have cInput : (s.scale:ℤ)*(s.donor t:ℤ)=-(s.offset:ℤ)+(2:ℤ)^s.exponent t*1 := by
    linarith only [exactZ]
  have hInput : (s.scale:ℤ)*((9*s.donor t-1:ℕ):ℤ)=
      -(9*(s.offset:ℤ)+(s.scale:ℤ))+(2:ℤ)^s.exponent t*9 := by
    rw [Nat.cast_sub highPositive]
    push_cast at *
    linear_combination 9*exactZ
  have scaleZ : (s.scale:ℤ)=(3:ℤ)^s.power := by simp [Row.scale]
  have cPrep := trace _ _ _ _ _ 73 _ _ valid.cStart valid.cStartSlope valid.cCycle valid.cCycleSlope
  have hPrep := trace _ _ _ _ 1 807 (s.power-1) 1 valid.highStart valid.highStartSlope
    valid.highCycle (by simpa only [pow_one] using valid.highCycleSlope)
  have cClock : 19+s.power+11*73=822+s.power := by omega
  have hClock : 15+s.power+1*807=822+s.power := by omega
  have cOdds : 6+s.power+7*73=s.power+517 := by omega
  have hOdds : s.power-1+1*807=s.power+806 := by have := valid.powerPos; omega
  rw [cClock,cOdds] at cPrep
  rw [hClock,hOdds] at hPrep
  have cCycle := repeatedCycle _ _ _ _ 6 valid.cCycle valid.cCycleSlope
  have hCycle := repeatedCycle _ _ 1 1 66 valid.highCycle
    (by simpa only [pow_one] using valid.highCycleSlope)
  have cOut := liftedSignedValue _ _ _ 1 (822+s.power) t 42 cPrep.1 cCycle.1 cCycle.2
  have hOut := liftedSignedValue _ _ _ 9 (822+s.power) t 66 hPrep.1 hCycle.1 hCycle.2
  have cBound : 17≤(3:ℕ)^(517+42*t) := boundedOffset _ _ (by decide) (by omega)
  have hBound : 1≤(3:ℕ)^(808+66*t) := boundedOffset _ _ (by decide) (by omega)
  have gain : slope (s.scale:ℤ) (822+s.power) (-(9*(s.offset:ℤ)+(s.scale:ℤ)))*9 =
      (3:ℤ)^(s.power+808) := by
    rw [hPrep.2,show s.power+808=s.power+806+2 by omega,pow_add (3:ℤ) (s.power+806) 2]
    rfl
  have exp : s.exponent t = 822+s.power+66*t := rfl
  refine ⟨unscale valid _ _ _ ?_,unscale valid _ _ _ ?_⟩
  · rw [cInput, exp, Nat.cast_sub cBound]
    push_cast
    rw [cOut,cPrep.2,mul_one,pow_add,mul_assoc,←pow_add,←scaleZ]
    ring
  · rw [hInput, exp, Nat.cast_sub hBound]
    push_cast
    rw [hOut,mul_right_comm (slope _ _ _) _ 9,gain,pow_add,mul_assoc,←pow_add,←scaleZ]
    ring

theorem contacts (i : Fin 8) (v : ℕ) :
    let s := rows i
    let t := s.grade v
    shortcutStep^[s.slip+(810+66*t)] (s.donor t)=
      shortcutStep^[PureDyadicShiftedDonor.clock t] (9*parent t-1) ∧
    shortcutStep^[s.slip+(810+66*t)] (9*s.donor t-1)=
      shortcutStep^[PureDyadicShiftedDonor.clock t] (parent t) := by
  let s := rows i
  let t := s.grade v
  have clock : s.slip+(810+66*t)=s.exponent t := by unfold Row.slip Row.exponent; omega
  have ⟨u,l⟩ := exitsFor (verified i) v
  have ⟨lo,hi⟩ := parentExits t
  change shortcutStep^[s.slip+(810+66*t)] (s.donor t)=_ ∧
    shortcutStep^[s.slip+(810+66*t)] (9*s.donor t-1)=_
  rw [clock]
  exact ⟨u.trans hi.symm,l.trans lo.symm⟩

theorem sizeAndWindow (i : Fin 8) (v : ℕ) :
    let s := rows i
    let t := s.grade v
    s.factor*s.donor t < parent t ∧ 2^(809+66*t) ≤ s.donor t ∧ s.donor t<2^(810+66*t) := by
  let s := rows i
  let t := s.grade v
  let x := s.donor t
  have valid := verified i
  have exactC : s.scale*x+s.offset=2^(s.exponent t) := exactDonor valid v
  have base : parent t+12=2^(812+66*t) := by
    unfold parent PureScaledOffsetRelay.parent
    rw [callerShape t 0]
    simp only [Nat.mul_zero,Nat.add_zero,Nat.mul_one]
    have b : (12:ℕ)≤2^(812+66*t) := Nat.le_trans (show (12:ℕ)≤2^4 by decide)
      (Nat.pow_le_pow_right (by decide) (by omega))
    omega
  have scalePos : 0<s.scale := by unfold Row.scale; positivity
  have offsetPos : 0 < s.offset := valid.offsetPos
  have por : (1:ℕ)≤2^(66*t) := Nat.succ_le_of_lt (Nat.two_pow_pos _)
  have off : s.offset ≤ s.offset*2^(66*t) := by simpa using Nat.mul_le_mul_left s.offset por
  have exp : s.exponent t=s.exponent 0+66*t := by unfold Row.exponent; omega
  have factor : s.scale*(s.factor*x+12)<s.scale*(parent t+12) := by
    calc
      _ = s.factor*(s.scale*x)+12*s.scale := by ring
      _ < s.factor*(s.scale*x)+s.factor*s.offset := Nat.add_lt_add_left valid.factorOffset _
      _ = (s.factor*2^(s.exponent 0))*2^(66*t) := by rw [←Nat.mul_add,exactC,exp,pow_add,Nat.mul_assoc]
      _ ≤ (s.scale*2^812)*2^(66*t) := Nat.mul_le_mul_right _ valid.factorSlope
      _ = _ := by rw [base,pow_add,Nat.mul_assoc]
  have lo : s.scale*2^(809+66*t)+s.offset ≤ s.scale*x+s.offset := by
    calc
      _ ≤ s.scale*2^(809+66*t)+s.offset*2^(66*t) := Nat.add_le_add_left off _
      _ = (s.scale*2^809+s.offset)*2^(66*t) := by rw [pow_add]; ring
      _ ≤ 2^(s.exponent 0)*2^(66*t) := Nat.mul_le_mul_right _ valid.windowLow
      _ = _ := by rw [exactC,exp,pow_add]
  have hi : s.scale*x<s.scale*2^(810+66*t) := by
    calc
      _ < s.scale*x+s.offset := by omega
      _ = 2^(s.exponent 0)*2^(66*t) := by rw [exactC,exp,pow_add]
      _ ≤ (s.scale*2^810)*2^(66*t) := Nat.mul_le_mul_right _ valid.windowHigh
      _ = _ := by rw [pow_add,Nat.mul_assoc]
  have reduced : s.factor*x+12<parent t+12 := by
    by_contra h
    exact (not_le_of_gt factor) (Nat.mul_le_mul_left _ (by omega))
  have reducedLo : 2^(809+66*t)≤x := by
    apply le_of_not_gt
    intro g
    exact (not_lt_of_ge lo) (Nat.add_lt_add_right (Nat.mul_lt_mul_of_pos_left g scalePos) _)
  have reducedHi : x<2^(810+66*t) := by
    apply lt_of_not_ge
    intro g
    exact (not_le_of_gt hi) (Nat.mul_le_mul_left _ g)
  change s.factor*x<parent t ∧ 2^(809+66*t)≤x ∧ x<2^(810+66*t)
  exact ⟨by omega,reducedLo,reducedHi⟩

private theorem iterateLabel {P : ℕ → Prop} (inv : ∀ x, P x ↔ P (shortcutStep x))
    (n x : ℕ) : P x ↔ P ((shortcutStep^[n]) x) := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    rw [iterate_succ_apply]
    exact (inv x).trans (ih (shortcutStep x))

theorem purchases (i : Fin 8) (v : ℕ) {P : ℕ → Prop}
    (inv : ∀ x, P x ↔ P (shortcutStep x)) :
    let s := rows i
    let t := s.grade v
    let C := s.donor t
    let B := parent t
    s.factor*C<B ∧
    (TriplingAgreementBelowWith EvenCoverActualParent.W P B → (P B ↔ P (9*B-1))) ∧
    (TriplingAgreementBelowWith ThreeHeightSixRank.W P B → (P B ↔ P (9*B-1))) := by
  let s := rows i
  let t := s.grade v
  let C := s.donor t
  let B := parent t
  have hs := (sizeAndWindow i v).1
  have pos : 0<C := by unfold C Row.donor; omega
  have unit : C%9=1 := by unfold C Row.donor; omega
  have less : C<B :=
    (show C ≤ s.factor*C by simpa using Nat.mul_le_mul_right C (verified i).factorPos).trans_lt hs
  have origB : EvenCoverActualParent.W B=81000*B := by
    unfold B parent PureScaledOffsetRelay.parent
    rw [row t 0]
    exact HeightThreeNormalForm.price _
  have succB : ThreeHeightSixRank.W B=4617*B := by
    unfold B parent PureScaledOffsetRelay.parent
    rw [row t 0]
    exact SuccessorExactEvenGate.callerPrice _
  have ⟨c,u⟩ := contacts i v
  have labels {a b l r : ℕ} (contact : shortcutStep^[l] a=shortcutStep^[r] b) : P a ↔ P b := by
    have h := iterateLabel inv l a
    rw [contact] at h
    exact h.trans (iterateLabel inv r b).symm
  have transport (agree : P C ↔ P (9*C-1)) : P B ↔ P (9*B-1) :=
    (labels u).symm.trans (agree.symm.trans (labels c))
  refine ⟨hs,?_,?_⟩
  · intro below
    apply transport
    apply below _ pos unit
    have origC : EvenCoverActualParent.W C=81000*C := HeightThreeNormalForm.price _
    rw [origC,origB]
    exact Nat.mul_lt_mul_of_pos_left less (by decide)
  · intro below
    apply transport
    apply below _ pos unit
    have succC : ThreeHeightSixRank.W C=4617*C := SuccessorExactEvenGate.callerPrice _
    rw [succC,succB]
    exact Nat.mul_lt_mul_of_pos_left less (by decide)

#print axioms contacts
#print axioms sizeAndWindow
#print axioms purchases
end CollatzConjecture.PureDeepHalvingCrossedExits
