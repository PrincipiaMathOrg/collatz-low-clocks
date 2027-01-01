import Collatz.Community.Ledger.Zero81RankPurchases
import Collatz.Community.Ledger.SuccessorExactEvenGate

namespace CollatzConjecture.PureBelowQuarterZeroPrefix
open Function Zero81RankPurchases Zero81HeightThreeCells Original54HeightOneBook TriplingNineStackedThree
open private lift from Collatz.Community.Ledger.Original54HeightOneBook

set_option maxRecDepth 18000
set_option maxHeartbeats 1600000

def first : ℕ := 18685944250697781
def period : ℕ := 50031545098999707
def parent (q : ℕ) : ℕ := 43160262120950873716 + 57636339954047662464*q
def donor (q : ℕ) : ℕ := 7770159407250187291 + 10376293541461622784*q

private theorem power_phase (m x b d u : ℕ) (small : x < m)
    (initial : Nat.powMod 2 b m=x)
    (step : (x*Nat.powMod 2 d m)%m=x) :
    (2^(b+d*u))%m=x := by
  have xi : x%m=x := Nat.mod_eq_of_lt small
  have base : 2^b ≡ x [MOD m] := by
    change (2^b)%m=x%m
    exact (Nat.powMod_def ..).symm.trans (initial.trans xi.symm)
  have jump : x*2^d ≡ x [MOD m] := by
    have modpow : 2^d ≡ Nat.powMod 2 d m [MOD m] := by
      rw [Nat.powMod_def]
      exact (Nat.mod_modEq ..).symm
    have h : (x*Nat.powMod 2 d m)%m=x%m := step.trans xi.symm
    exact (modpow.mul_left x).trans h
  have phase : 2^(b+d*u) ≡ x [MOD m] := by
    induction u with
    | zero => simpa only [Nat.mul_zero,Nat.add_zero] using base
    | succ u ih =>
      rw [show b+d*(u+1)=(b+d*u)+d by ring,pow_add]
      exact (ih.mul_right _).trans jump
  change (2^(b+d*u))%m=x%m at phase
  exact phase.trans xi

private theorem initial_phase :
    Nat.powMod 2 (812+66*first) 57636339954047662464=43160262120950873728 := by
  decide +kernel

private theorem step_phase :
    (43160262120950873728*Nat.powMod 2 (66*period) 57636339954047662464)
      %57636339954047662464=43160262120950873728 := by
  decide +kernel

theorem physical (u : ℕ) :
    ∃ q, 2^(812+66*(first+period*u))-12=parent q := by
  let m : ℕ := 57636339954047662464
  let y := (2 : ℕ)^(812+66*(first+period*u))
  have hr : y%m=43160262120950873728 := by
    change 2^(812+66*(first+period*u))%m=_
    rw [show 812+66*(first+period*u)=812+66*first+(66*period)*u by ring]
    exact power_phase m 43160262120950873728 (812+66*first) (66*period) u
      (by decide +kernel) initial_phase step_phase
  have eq := Nat.mod_add_div y m
  rw [hr] at eq
  refine ⟨y/m,?_⟩
  change y-12=parent (y/m)
  change 43160262120950873728+57636339954047662464*(y/m)=y at eq
  unfold parent
  omega

theorem contacts (q : ℕ) :
    shortcutStep^[57] (donor q)=shortcutStep^[4] (9*parent q-1) ∧
    shortcutStep^[59] (9*donor q-1)=shortcutStep^[6] (parent q) := by
  have low : pair 57 4 7770159407250187291 (9*43160262120950873716-1)
      10376293541461622784 (9*57636339954047662464) := by decide +kernel
  have high : pair 59 6 (9*7770159407250187291-1) 43160262120950873716
      (9*10376293541461622784) 57636339954047662464 := by decide +kernel
  have mult (b d : ℕ) (bp : 0<b) :
      9*(b+d*q)-1=(9*b-1)+(9*d)*q := by rw [Nat.mul_add,Nat.mul_assoc];omega
  unfold donor parent
  rw [mult _ _ (by decide : 0<(43160262120950873716:ℕ)),
      mult _ _ (by decide : 0<(7770159407250187291:ℕ))]
  exact ⟨lift low q,lift high q⟩

theorem fifth (q : ℕ) : 0<donor q ∧ 5*donor q<parent q := by
  unfold donor parent
  omega

theorem smaller (q : ℕ) : 0<donor q ∧ 4*donor q<parent q := by
  obtain ⟨pos,lt⟩:=fifth q
  exact ⟨pos,by omega⟩

theorem parent_shape (q : ℕ) :
    parent q=244+576*(74931010626650822+100063090197999414*q) := by
  unfold parent
  omega

private theorem donor_mod (m q : ℕ) (hm : 10376293541461622784%m=0) :
    donor q%m=7770159407250187291%m := by
  unfold donor
  rw [Nat.add_mod, Nat.mul_mod, hm]
  simp

theorem donor_phase (q : ℕ) : donor q%1152=667 := by
  exact (donor_mod 1152 q (by decide +kernel)).trans (by decide +kernel)

theorem safe (q : ℕ) : Safe (donor q) := by
  constructor
  · intro mark
    have residue : donor q%9216=4123 := by
      exact (donor_mod 9216 q (by decide +kernel)).trans (by decide +kernel)
    have rem := congrArg (fun n : ℕ => n%9216) mark
    rw [Nat.mod_mod_of_dvd _ (by decide : 9216∣82944),residue] at rem
    omega
  · intro h
    change donor q%248832 ∈ [1819,11035,57115,66331,93979,158491,167707,176923,241435] at h
    have residue : donor q%1024=27 := by
      exact (donor_mod 1024 q (by decide +kernel)).trans (by decide +kernel)
    simp at h
    rcases h with h|h|h|h|h|h|h|h|h <;>
      have rem := congrArg (fun n : ℕ => n%1024) h <;>
      rw [Nat.mod_mod_of_dvd _ (by decide : 1024∣248832),residue] at rem <;>
      omega

theorem successor_budget (q : ℕ) :
    316*ThreeHeightSixRank.W (donor q)<ThreeHeightSixRank.W (parent q) ∧
    ThreeHeightSixRank.W (parent q)<317*ThreeHeightSixRank.W (donor q) := by
  have price : ThreeHeightSixRank.W (parent q)=4617*parent q := by
    rw [parent_shape]
    exact SuccessorExactEvenGate.callerPrice _
  rw [successorPrice _ (Or.inr (donor_phase q)) (safe q),price]
  unfold donor parent
  omega

private theorem transfer {P : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (q : ℕ)
    (paid : P (donor q)↔P (9*donor q-1)) : P (parent q)↔P (9*parent q-1) := by
  obtain ⟨upper,lower⟩:=contacts q
  have up:=OriginalGate54Contacts.labels inv 57 (donor q)
  have lo:=OriginalGate54Contacts.labels inv 59 (9*donor q-1)
  rw [upper] at up
  rw [lower] at lo
  exact ((OriginalGate54Contacts.labels inv 6 (parent q)).trans lo.symm).trans
    (paid.symm.trans (up.trans (OriginalGate54Contacts.labels inv 4 (9*parent q-1)).symm))

theorem successor {P : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (q : ℕ)
    (below : TriplingAgreementBelowWith ThreeHeightSixRank.W P (parent q)) :
    P (parent q)↔P (9*parent q-1) := by
  apply transfer inv q
  obtain ⟨_,unit⟩:=donorRow (donor q) (Or.inr (donor_phase q))
  apply below _ (smaller q).1 unit
  exact (Nat.le_mul_of_pos_left _ (by decide : 0<316)).trans_lt (successor_budget q).1

theorem original {P : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (q : ℕ)
    (below : TriplingAgreementBelowWith EvenCoverActualParent.W P (parent q)) :
    P (parent q)↔P (9*parent q-1) := by
  apply transfer inv q
  obtain ⟨row,unit⟩:=donorRow (donor q) (Or.inr (donor_phase q))
  apply below _ (smaller q).1 unit
  have p : MersenneFiveWords.normal (parent q) := by rw [parent_shape];exact (height _).1
  rw [MersenneAdjacentPrice.exact_fee row,MersenneAdjacentPrice.exact_fee p]
  exact Nat.mul_lt_mul_of_pos_left (show donor q<parent q from by have h:=(smaller q).2;omega)
    (by decide : 0<81000)

theorem donor_formula (q : ℕ) :
    period*donor q+193860616233334439=2^53*(parent q+12) := by
  unfold period donor parent
  norm_num
  ring

theorem pure_successor {P : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (u : ℕ)
    (below : TriplingAgreementBelowWith ThreeHeightSixRank.W P
      (2^(812+66*(first+period*u))-12)) :
    P (2^(812+66*(first+period*u))-12) ↔ P (9*(2^(812+66*(first+period*u))-12)-1) := by
  obtain ⟨q,eq⟩:=physical u
  rw [eq] at below ⊢
  exact successor inv q below

theorem pure_original {P : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (u : ℕ)
    (below : TriplingAgreementBelowWith EvenCoverActualParent.W P
      (2^(812+66*(first+period*u))-12)) :
    P (2^(812+66*(first+period*u))-12) ↔ P (9*(2^(812+66*(first+period*u))-12)-1) := by
  obtain ⟨q,eq⟩:=physical u
  rw [eq] at below ⊢
  exact original inv q below

#print axioms pure_original
#print axioms pure_successor
#print axioms donor_formula
#print axioms successor_budget
#print axioms physical
#print axioms successor
#print axioms original
end CollatzConjecture.PureBelowQuarterZeroPrefix
