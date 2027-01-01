import Collatz.Community.Ledger.PureDyadicZeroGrade
import Collatz.Community.Ledger.PureLaterRankTransfer

namespace CollatzConjecture.PureDyadicAdjacentRelay
open Function MixedLateSquare TriplingNineStackedThree
open private stepShape from Collatz.Community.Ledger.PureDyadicZeroGrade
open private label from Collatz.Community.Ledger.HeightThreeCurrentWallet

set_option exponentiation.threshold 40000
set_option maxRecDepth 160000
set_option maxHeartbeats 22000000

private theorem stride (m n j : ℕ) (bound : m≤n+3) :
    ∃ v, (3:ℕ)^(6*(2^n*j))=1+2^m*v := by
  obtain ⟨q,hq⟩ := stepShape n
  let Q : ℕ := 2^(n+3)
  have mod₀ : Nat.ModEq Q 1 (3^(6*2^n)) := by
    change 1%Q=3^(6*2^n)%Q
    rw [hq]
    change 1%Q=(1+Q*(2*q+1))%Q
    rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd (dvd_mul_right Q _), Nat.add_zero, Nat.mod_mod]
  have mod₁ := mod₀.pow j
  rw [one_pow, ←pow_mul, Nat.mul_assoc] at mod₁
  have dvd : (2:ℕ)^m∣Q := by
    refine ⟨2^(n+3-m),?_⟩
    dsimp [Q]
    rw [←pow_add, Nat.add_sub_of_le bound]
  have atM := mod₁.of_dvd dvd
  have pos : 1≤(3:ℕ)^(6*(2^n*j)) := Nat.succ_le_of_lt (by positivity)
  obtain ⟨v,hv⟩ := (Nat.modEq_iff_dvd' pos).1 atM
  exact ⟨v,by omega⟩

private theorem affineContact (m A Z c v : ℕ) (ha : c≤A) (hz : c≤Z)
    (meet : shortcutStep^[m] (A-c)=shortcutStep^[m] (Z-c))
    (slope : shortcutSlope m (A-c)*A = shortcutSlope m (Z-c)*Z) :
    shortcutStep^[m] (A*(1+2^m*v)-c)=shortcutStep^[m] (Z*(1+2^m*v)-c) := by
  have shape (a : ℕ) (hc : c≤a) : a*(1+2^m*v)-c=(a-c)+2^m*(a*v) := by
    rw [Nat.mul_add, Nat.mul_one, Nat.mul_left_comm a (2^m)]
    omega
  rw [shape A ha, shape Z hz, shortcutIterate_add_pow, shortcutIterate_add_pow, meet,
    ←Nat.mul_assoc, ←Nat.mul_assoc, slope]

abbrev shift (v : ℕ) : ℕ := 2^1888*v
abbrev donorGrade (v : ℕ) : ℕ := 200+shift v
abbrev parentGrade (v : ℕ) : ℕ := 201+shift v

theorem lowerRelay (v : ℕ) :
    shortcutStep^[1783] (PureSuccessorLower5120.lowerExit (donorGrade v)) =
    shortcutStep^[1783] (PureSuccessorLower5120.lowerExit (parentGrade v)) := by
  let A : ℕ := 3^14008
  let Z : ℕ := 3^14074
  obtain ⟨q,hq⟩ := stride 1783 1888 (11*v) (by decide)
  have eq (s : ℕ) :
      PureSuccessorLower5120.lowerExit (s+shift v) =
        3^(808+66*s)*(1+2^1783*q)-1 := by
    unfold PureSuccessorLower5120.lowerExit MixedLateSquare.grade shift
    rw [show 11*(73+6*(s+2^1888*v))+5=(808+66*s)+6*(2^1888*(11*v)) by ring,
      pow_add, hq]
  rw [eq 200,eq 201]
  change shortcutStep^[1783] (A*(1+2^1783*q)-1) =
    shortcutStep^[1783] (Z*(1+2^1783*q)-1)
  exact affineContact 1783 A Z 1 q
    (by unfold A; decide +kernel) (by unfold Z; decide +kernel)
    (by unfold A Z; decide +kernel) (by unfold A Z; decide +kernel)

theorem upperRelay (v : ℕ) :
    shortcutStep^[1891] (PureExitSandwich.U (grade (donorGrade v))) =
    shortcutStep^[1891] (PureExitSandwich.U (grade (parentGrade v))) := by
  let A : ℕ := 3^8917
  let Z : ℕ := 3^8959
  obtain ⟨q,hq⟩ := stride 1891 1888 (7*v) (by decide)
  have eq (s : ℕ) :
      PureExitSandwich.U (grade (s+shift v)) =
        3^(517+42*s)*(1+2^1891*q)-17 := by
    unfold PureExitSandwich.U MixedLateSquare.grade shift
    rw [show 7*(73+6*(s+2^1888*v))+6=(517+42*s)+6*(2^1888*(7*v)) by ring,
      pow_add, hq]
  rw [eq 200,eq 201]
  change shortcutStep^[1891] (A*(1+2^1891*q)-17) =
    shortcutStep^[1891] (Z*(1+2^1891*q)-17)
  exact affineContact 1891 A Z 17 q
    (by unfold A; decide +kernel) (by unfold Z; decide +kernel)
    (by unfold A Z; decide +kernel) (by unfold A Z; decide +kernel)

theorem parentContacts (v : ℕ) :
    shortcutStep^[1783+exponent (donorGrade v)] (source (donorGrade v)) =
      shortcutStep^[1783+exponent (parentGrade v)] (source (parentGrade v)) ∧
    shortcutStep^[1891+exponent (donorGrade v)] (9*source (donorGrade v)-1) =
      shortcutStep^[1891+exponent (parentGrade v)] (9*source (parentGrade v)-1) := by
  have ds := MixedLateMargins.exit (grade (donorGrade v))
  have ps := MixedLateMargins.exit (grade (parentGrade v))
  change shortcutStep^[exponent (donorGrade v)] (source (donorGrade v)) =
    PureSuccessorLower5120.lowerExit (donorGrade v) ∧
    shortcutStep^[exponent (donorGrade v)] (9*source (donorGrade v)-1) =
      PureExitSandwich.U (grade (donorGrade v)) at ds
  change shortcutStep^[exponent (parentGrade v)] (source (parentGrade v)) =
    PureSuccessorLower5120.lowerExit (parentGrade v) ∧
    shortcutStep^[exponent (parentGrade v)] (9*source (parentGrade v)-1) =
      PureExitSandwich.U (grade (parentGrade v)) at ps
  simp only [iterate_add_apply, ds.1, ds.2, ps.1, ps.2]
  exact ⟨lowerRelay v,upperRelay v⟩

private theorem sourceShape (t : ℕ) : source t=2^(812+66*t)-12 := by
  unfold source MixedBundleTrajectory.B MixedBundleTrajectory.a MixedLateSquare.grade
  rw [Nat.mul_one, show 11*(73+6*t)+9=812+66*t by ring]

theorem size (v : ℕ) : (2:ℕ)^66*source (donorGrade v)<source (parentGrade v) := by
  rw [sourceShape,sourceShape]
  have exp : 812+66*parentGrade v=66+(812+66*donorGrade v) := by
    unfold parentGrade donorGrade
    ring
  have expand : (2:ℕ)^(66+(812+66*donorGrade v))=2^66*2^(812+66*donorGrade v) := pow_add ..
  rw [exp,expand,Nat.mul_sub,show (2:ℕ)^66*12=885443715538058477568 by decide +kernel]
  have b : (12:ℕ)<2^(812+66*donorGrade v) := by
    exact (show (12:ℕ)<2^812 by decide +kernel).trans_le
      (Nat.pow_le_pow_right (by decide) (by omega))
  have mono : (2:ℕ)^(812+66*donorGrade v)≤2^66*2^(812+66*donorGrade v) := by
    simpa only [Nat.one_mul] using
      Nat.mul_le_mul_right (2^(812+66*donorGrade v)) (show (1:ℕ)≤2^66 by decide +kernel)
  have b' := b.trans_le mono
  omega


private theorem transfer {P : ℕ → Prop} (inv : ∀ x, P x ↔ P (shortcutStep x))
    (v : ℕ) (paid : P (source (donorGrade v)) ↔ P (9*source (donorGrade v)-1)) :
    P (source (parentGrade v)) ↔ P (9*source (parentGrade v)-1) := by
  have contacts := parentContacts v
  have dl := label inv (1783+exponent (donorGrade v)) (source (donorGrade v))
  have du := label inv (1891+exponent (donorGrade v)) (9*source (donorGrade v)-1)
  have pl := label inv (1783+exponent (parentGrade v)) (source (parentGrade v))
  have pu := label inv (1891+exponent (parentGrade v)) (9*source (parentGrade v)-1)
  rw [contacts.1] at dl
  rw [contacts.2] at du
  exact pl.trans (dl.symm.trans (paid.trans (du.trans pu.symm)))

theorem purchases (v : ℕ) {P : ℕ → Prop} (inv : ∀ x, P x ↔ P (shortcutStep x)) :
    (TriplingAgreementBelowWith EvenCoverActualParent.W P (source (parentGrade v)) →
      (P (source (parentGrade v)) ↔ P (9*source (parentGrade v)-1))) ∧
    (TriplingAgreementBelowWith ThreeHeightSixRank.W P (source (parentGrade v)) →
      (P (source (parentGrade v)) ↔ P (9*source (parentGrade v)-1))) := by
  have shape := PureCurrentIndices.shape (donorGrade v)
  have positive : 0<source (donorGrade v) := by omega
  have unit : source (donorGrade v)%9=1 := by omega
  have mono : source (donorGrade v)≤(2:ℕ)^66*source (donorGrade v) := by
    simpa only [Nat.one_mul] using
      Nat.mul_le_mul_right (source (donorGrade v)) (show (1:ℕ)≤2^66 by decide +kernel)
  have small := mono.trans_lt (size v)
  have original (t : ℕ) : EvenCoverActualParent.W (source t)=81000*source t := by
    rw [PureCurrentIndices.shape t]
    exact HeightThreeNormalForm.price (PureCurrentIndices.centre t)
  have successor (t : ℕ) : ThreeHeightSixRank.W (source t)=4617*source t := by
    rw [PureCurrentIndices.shape t]
    exact SuccessorExactEvenGate.callerPrice (PureCurrentIndices.centre t)
  constructor
  · intro below
    apply transfer inv v
    apply below _ positive unit
    rw [original,original]
    omega
  · intro below
    apply transfer inv v
    apply below _ positive unit
    rw [successor,successor]
    omega

#print axioms purchases

#print axioms lowerRelay
#print axioms upperRelay
#print axioms parentContacts
#print axioms size
end CollatzConjecture.PureDyadicAdjacentRelay
