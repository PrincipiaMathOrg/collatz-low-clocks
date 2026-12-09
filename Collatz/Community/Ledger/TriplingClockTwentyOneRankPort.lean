import Collatz.Community.Ledger.TriplingWholeClockTwentyOne
import Collatz.Community.Ledger.TriplingClockThirteenJointRank

namespace CollatzConjecture.TriplingClockTwentyOneRankPort
open TriplingClockTwentyOneShallowDonors TriplingWholeClockTwentyOne
open private EarlySignedStep.helper EarlySignedStep.entry EarlySignedStep.exit
  EarlySignedStep.multiplier EarlySignedStep.Paid EarlySignedAffine.Light EarlySignedAffine.Avoid
  EarlySignedAffine.upper EarlySignedAffine.upper_value EarlySignedAffine.light_price
  EarlySignedAffine.avoid_value EarlySignedAffine.mod_value EarlySignedAffine.join_label
  from Collatz.Ledger.TriplingEarlySignedCutoff
open private Tree Tree.link Tree.paid Tree.two Tree.rec Row Row.seed Row.tree
  certificateRow treeCheck restrictParity restrictValue base upper shape good allRowsGood
  from Collatz.Community.Ledger.TriplingWholeClockTwentyOne

/-- The four supplemental price classes on which a signed comparison could have a new cost. -/
def Off (c : ℕ) : Prop :=
  c%2097152≠0 ∧ c%147456≠96787 ∧ c%18432≠13726 ∧ c%73728≠32158

private def safe (s : EarlySignedStep) : Bool :=
  let f := EarlySignedStep.helper s 0
  let misses := fun m r => decide (f.seed % Nat.gcd f.stride m ≠ r % Nat.gcd f.stride m)
  !s.cap && (misses 2097152 0 && (misses 147456 96787 && (misses 18432 13726 && misses 73728 32158)))

private noncomputable def audit : Tree → Bool :=
  Tree.rec (fun p _ => p.all safe) (fun a b => a.path.all safe && b.path.all safe)
    (fun _ _ l r => l && r)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem audited : ∀ i : Fin 80, audit (Row.tree (certificateRow i))=true := by decide +kernel

private theorem stepLabel {W V : ℕ→ℕ} {P : ℕ→Prop} (hw : TriplingRaisedWeightCompatible W)
    (cap : ∀ c, extendedTriplingWeight c=c → Off c → V c≤W c)
    {s : EarlySignedStep} {b : EarlySignedAffine} {B j : ℕ}
    (hs : safe s=true) (paid : EarlySignedStep.Paid s b 0)
    (fund : b.value j≤V B) (below : TriplingAgreementBelowWith V P B) :
    P ((EarlySignedStep.entry s 0).value j) ↔ P ((EarlySignedStep.exit s 0).value j) := by
  let f := EarlySignedStep.helper s 0
  simp only [safe,Bool.and_eq_true,Bool.not_eq_true',decide_eq_true_eq] at hs
  obtain ⟨hc,h₁,h₂,h₃,h₄⟩ := hs
  obtain ⟨pos,ad,dvd,seed,stride,guard⟩ := paid
  have light : EarlySignedAffine.Light f := guard.resolve_left (by simp [hc])
  have raw := EarlySignedAffine.light_price hw light j
  have eq := le_antisymm ((hw.1 _).trans raw) (extendedTriplingWeight_ge _)
  have off : Off (f.value j) :=
    ⟨EarlySignedAffine.avoid_value (a:=f) (m:=2097152) (r:=0) h₁ j,
     EarlySignedAffine.avoid_value (a:=f) (m:=147456) (r:=96787) h₂ j,
     EarlySignedAffine.avoid_value (a:=f) (m:=18432) (r:=13726) h₃ j,
     EarlySignedAffine.avoid_value (a:=f) (m:=73728) (r:=32158) h₄ j⟩
  simp only [EarlySignedStep.multiplier,hc,Bool.false_eq_true,ite_false,one_mul] at seed stride
  have lt : f.value j < b.value j := Nat.add_lt_add_of_lt_of_le seed (Nat.mul_le_mul_right j stride)
  have price := ((cap _ eq off).trans raw).trans_lt (lt.trans_le fund)
  have g := below (f.value j) (pos.trans_le (Nat.le_add_right _ _))
    ((EarlySignedAffine.mod_value f dvd j).trans ad) price
  rw [←EarlySignedAffine.upper_value (a:=f) pos j] at g
  cases rev : s.reverse
  · simpa [EarlySignedStep.entry,EarlySignedStep.exit,rev,f] using g
  · simpa [EarlySignedStep.entry,EarlySignedStep.exit,rev,f] using g.symm

private theorem pathLabel {W V : ℕ→ℕ} {P : ℕ→Prop} (hp : ∀ n,P n ↔ P (shortcutStep n))
    (hw : TriplingRaisedWeightCompatible W)
    (cap : ∀ c, extendedTriplingWeight c=c → Off c → V c≤W c)
    (p : List EarlySignedStep) {b a z : EarlySignedAffine} {cl : ℕ×ℕ} {j B : ℕ}
    (ha : p.all safe=true) (valid : earlySignedCheck b z 0 cl a p=true)
    (fund : b.value j≤V B) (below : TriplingAgreementBelowWith V P B) :
    P (a.value j) ↔ P (z.value j) := by
  induction p generalizing a with
  | nil => exact EarlySignedAffine.join_label hp (of_decide_eq_true valid) j
  | cons s p ih =>
    obtain ⟨hs,hp'⟩ := Bool.and_eq_true_iff.mp ha
    obtain ⟨head,tail⟩ := Bool.and_eq_true_iff.mp valid
    obtain ⟨join,paid⟩ := of_decide_eq_true head
    exact (EarlySignedAffine.join_label hp join j).trans
      ((stepLabel hw cap hs paid fund below).trans (ih hp' tail))

private theorem donorLabel {W V : ℕ→ℕ} {P : ℕ→Prop} (hp : ∀ n,P n ↔ P (shortcutStep n))
    (hw : TriplingRaisedWeightCompatible W)
    (cap : ∀ c, extendedTriplingWeight c=c → Off c → V c≤W c)
    {b a : EarlySignedAffine} {j B : ℕ} {d : DonorRoute}
    (ha : d.path.all safe=true) (valid : checkDonorRoute b a 0 d=true)
    (fund : b.value j≤V B) (below : TriplingAgreementBelowWith V P B)
    (interval : ∀ n,0<n → 38*n<V B → (P n ↔ P 1)) : P (a.value j) ↔ P 1 := by
  obtain ⟨price,chain⟩ := Bool.and_eq_true_iff.mp valid
  obtain ⟨pos,seed,stride⟩ := of_decide_eq_true price
  have small : 38*d.donor.value j < b.value j := by
    simp only [EarlySignedAffine.value,Nat.mul_add,←Nat.mul_assoc]
    exact Nat.add_lt_add_of_lt_of_le seed (Nat.mul_le_mul_right j stride)
  exact (pathLabel hp hw cap d.path ha chain fund below).trans
    (interval _ (pos.trans_le (Nat.le_add_right _ _)) (small.trans_le fund))

private theorem checkedTree {W V : ℕ→ℕ} {P : ℕ→Prop} (hp : ∀ n,P n ↔ P (shortcutStep n))
    (hw : TriplingRaisedWeightCompatible W)
    (cap : ∀ c, extendedTriplingWeight c=c → Off c → V c≤W c)
    (t : Tree) {b a z : EarlySignedAffine} {j B : ℕ}
    (ha : audit t=true) (hv : treeCheck t b a z=true) (fund : b.value j≤V B)
    (below : TriplingAgreementBelowWith V P B)
    (interval : ∀ n,0<n → 38*n<V B → (P n ↔ P 1)) : P (a.value j) ↔ P (z.value j) := by
  induction t using Tree.rec generalizing a b z j with
  | link p cl => exact pathLabel hp hw cap p ha hv fund below
  | paid l r =>
    obtain ⟨lcheck,rcheck⟩ := Bool.and_eq_true_iff.mp hv
    obtain ⟨lpass,rpass⟩ := Bool.and_eq_true_iff.mp ha
    exact (donorLabel hp hw cap lpass lcheck fund below interval).trans
      (donorLabel hp hw cap rpass rcheck fund below interval).symm
  | two l r il ir =>
    obtain ⟨lcheck,rcheck⟩ := Bool.and_eq_true_iff.mp hv
    obtain ⟨lpass,rpass⟩ := Bool.and_eq_true_iff.mp ha
    have split (x : EarlySignedAffine) : x.value j=(restrictParity x (j%2)).value (j/2) := by
      rw [restrictValue,Nat.mod_add_div]
    rw [split a,split z]
    rw [split b] at fund
    rcases Nat.mod_two_eq_zero_or_one j with hz|ho
    · rw [hz] at fund ⊢
      exact il lpass lcheck fund
    · rw [ho] at fund ⊢
      exact ir rpass rcheck fund

/-- Clock 21 using only the usual factor-38 interval and four price exclusions.
The ambient induction parent may also be a different parent funding this row. -/
theorem wholeAt {W V : ℕ→ℕ} {P : ℕ→Prop} (hp : ∀ n,P n ↔ P (shortcutStep n))
    (hw : TriplingRaisedWeightCompatible W)
    (cap : ∀ c, extendedTriplingWeight c=c → Off c → V c≤W c)
    {d D u v B : ℕ} (hd : d≤39) (phase : D=d+2 ∨ D=d+3)
    (adm : (2^d*u)%9=1) (hv : Odd v) (physical : 3^D*u=1+2^21*v)
    (fund : 2^d*u≤V B) (below : TriplingAgreementBelowWith V P B)
    (interval : ∀ n,0<n → 38*n<V B → (P n ↔ P 1)) :
    P (2^d*u) ↔ P (9*(2^d*u)-1) := by
  let i : Fin 80 := ⟨2*d+(D-(d+2)), by omega⟩
  have idd : i.val/2=d := by dsimp [i]; omega
  have idD : i.val/2+2+i.val%2=D := by dsimp [i]; omega
  let seed := Row.seed (certificateRow i)
  obtain ⟨shapeOK,treeOK⟩ := allRowsGood i
  obtain ⟨pos,small,dy,gcdTwo,ter,gcdNine⟩ := shapeOK
  rw [idD] at dy gcdTwo
  rw [idd] at ter gcdNine
  obtain ⟨w,ew⟩ := hv
  have x : 3^D*u ≡ 3^D*seed [MOD 4194304] := by
    change (3^D*u)%4194304=(3^D*Row.seed (certificateRow i))%4194304
    rw [dy,physical]
    change (1+2097152*v)%4194304=2097153
    omega
  have y : 2^d*u ≡ 2^d*seed [MOD 9] := adm.trans ter.symm
  have two := Nat.ModEq.cancel_left_div_gcd (by decide : 0<4194304) x
  have nine := Nat.ModEq.cancel_left_div_gcd (by decide : 0<9) y
  rw [gcdTwo,Nat.div_one] at two
  rw [gcdNine,Nat.div_one] at nine
  have res := (Nat.modEq_and_modEq_iff_modEq_mul
    (by decide : Nat.Coprime 9 4194304)).mp ⟨nine,two⟩
  change u%37748736=Row.seed (certificateRow i)%37748736 at res
  rw [Nat.mod_eq_of_lt small] at res
  have rep : Row.seed (certificateRow i)+37748736*(u/37748736)=u := by
    rw [←res,Nat.mod_add_div]
  have low : (base i).value (u/37748736)=2^d*u := by
    simp only [base,EarlySignedAffine.value,idd,Nat.mul_assoc,←Nat.mul_add,rep]
  have pos' : 0<(base i).seed := Nat.mul_pos (Nat.pow_pos (by decide)) pos
  have high : (upper i).value (u/37748736)=9*(2^d*u)-1 := by
    rw [←low]
    simp only [upper,EarlySignedAffine.value,Nat.mul_add,Nat.mul_assoc]
    omega
  have e := checkedTree hp hw cap _ (audited i) treeOK (low.le.trans fund) below interval
  rwa [low,high] at e

/-- Every admitted physical clock-21 row under the joint clock-13 rank's own Below. -/
theorem wholeJoint {W : ℕ→ℕ} {P : ℕ→Prop} (hp : ∀ n,P n ↔ P (shortcutStep n))
    (hw : TriplingRaisedWeightCompatible W)
    {d D u v : ℕ} (hd : d≤39) (phase : D=d+2 ∨ D=d+3)
    (adm : (2^d*u)%9=1) (hv : Odd v) (physical : 3^D*u=1+2^21*v)
    (below : TriplingAgreementBelowWith (TriplingClockThirteenJointRank.rank W) P (2^d*u)) :
    P (2^d*u) ↔ P (9*(2^d*u)-1) := by
  apply wholeAt hp hw ?_ hd phase adm hv physical (TriplingClockThirteenJointRank.floor hw _) below
    (fun _ hn hs => TriplingClockThirteenJointRank.initial_interval hp hw below hn hs)
  intro c _ off
  have floor := (extendedTriplingWeight_ge c).trans (hw.1 c)
  simp [TriplingClockThirteenJointRank.rank,TriplingClockThirteenJointRank.multiplier,
    off.1,off.2.1,floor]

#print axioms wholeAt
#print axioms wholeJoint
end CollatzConjecture.TriplingClockTwentyOneRankPort
