import Collatz.Community.Ledger.TriplingLowerFirstSmallGap
import Collatz.Community.Ledger.TriplingLowerFirstShortOddDoubling

namespace CollatzConjecture.TriplingLowerFirstShortJointDoubling
open Function TriplingAffineRoute
open private link from Collatz.Community.Ledger.TriplingLowerFirstShortCofactor
open private label from Collatz.Community.Ledger.TriplingLowerFirstEvenFour

private theorem second_lower {P : ℕ→Prop} (hp : ∀ n,P n↔P (shortcutStep n))
    {c d : ℕ} (coord : 16*d=9*c+2) (low : P (18*c-5)↔P 1) : P (16*d-5)↔P 1 := by
  obtain ⟨n,rfl⟩ : ∃ n,d=n+1 := ⟨d-1,by clear * -coord;omega⟩
  have eq := link hp (23,32) (11,16) 5 4 (by decide +kernel) n
  have le : 18*c-5=value (23,32) n := by unfold value;clear * -coord;omega
  have ri : 16*(n+1)-5=value (11,16) n := by unfold value;clear * -coord;omega
  exact ((congrArg P ri).to_iff.trans (eq.symm.trans (congrArg P le.symm).to_iff)).trans low

private theorem first_upper {P : ℕ→Prop} (hp : ∀ n,P n↔P (shortcutStep n))
    {c d : ℕ} (coord : 8*d=3*c+1) : P (32*d-5)↔P (18*c-1) := by
  obtain ⟨n,rfl⟩ : ∃ n,d=n+1 := ⟨d-1,by clear * -coord;omega⟩
  have eq := link hp (27,32) (41,48) 1 0 (by decide +kernel) n
  have le : 32*(n+1)-5=value (27,32) n := by unfold value;clear * -coord;omega
  have ri : 18*c-1=value (41,48) n := by unfold value;clear * -coord;omega
  exact (congrArg P le).to_iff.trans (eq.trans (congrArg P ri.symm).to_iff)

/-- Both odd gap-base coordinates lead to the same two signed sites at the original parent. -/
theorem transfer {P : ℕ→Prop} {W : ℕ→ℕ} (hp : ∀ n,P n↔P (shortcutStep n))
    (hw : TriplingRaisedWeightCompatible W) {k v B c d : ℕ}
    (physical : v=935833603+1549681956*k) (parent : 2048*(2^40*v)=81*B+509)
    (shape : 512*c=3^31*v+35) (coord : 8*d=3*c+1 ∨ 16*d=9*c+2)
    (below : TriplingAgreementBelowWith W P B) :
    (P (16*d-5)↔P 1) ∧ ((P B↔P (9*B-1)) ↔ (P (16*d-5)↔P (32*d-5))) := by
  obtain ⟨_,_,fund,_,_,base⟩:=TriplingLowerFirstSmallGap.transfer hp hw physical parent shape below
  have both : (P (16*d-5)↔P 1) ∧ (P (32*d-5)↔P (18*c-1)) := by
    rcases coord with zero|one
    · exact ⟨TriplingLowerFirstShortOddDoubling.lower hp hw physical parent shape zero below,
        first_upper hp zero⟩
    · exact ⟨second_lower hp one fund, (congrArg P (by clear * -one;omega : 32*d-5=18*c-1)).to_iff⟩
  exact ⟨both.1,base.trans (iff_congr (fund.trans both.1.symm) both.2.symm)⟩

set_option maxHeartbeats 1500000 in
/-- In the second coordinate, every fourth parameter identifies the target crest with its paid neighbor. -/
theorem agreement_of_four {P : ℕ→Prop} {W : ℕ→ℕ} (hp : ∀ n,P n↔P (shortcutStep n))
    (hw : TriplingRaisedWeightCompatible W) {k v B c d : ℕ}
    (physical : v=935833603+1549681956*k) (parent : 2048*(2^40*v)=81*B+509)
    (shape : 512*c=3^31*v+35) (coord : 16*d=9*c+2) (four : 4∣d)
    (below : TriplingAgreementBelowWith W P B) : P B↔P (9*B-1) := by
  have lift : 8192*d=3^33*v+1339 := by linarith only [shape,coord]
  obtain ⟨a,ha⟩:=four
  have zero : 3^33*v+1339 ≡ 0 [MOD 32768] := by
    rw [←lift,ha]; exact Nat.modEq_zero_iff_dvd.mpr ⟨a,by ring⟩
  have vr:=Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 32768 (3^33)=1)
    (Nat.ModEq.add_right_cancel' 1339 (zero.trans
      (show 0 ≡ 3^33*13847+1339 [MOD 32768] by decide)))
  let j:=v/32768
  have vf : v=13847+32768*j := by
    change v%32768=13847 at vr;rw [←vr];exact (Nat.mod_add_div _ _).symm
  have merge : P (3^42*v-1) ↔ P (3^41*v-1) := by
    have hit:=link hp (3^42*13847-1,3^42*32768) (3^41*13847-1,3^41*32768)
      15 15 (by decide +kernel) j
    have e (n : ℕ) : 3^n*v-1=value (3^n*13847-1,3^n*32768) j := by
      unfold value;rw [vf,Nat.mul_add];have pos : 0<3^n := by positivity
      rw [Nat.mul_assoc];clear * -pos;omega
    rwa [←e 42,←e 41] at hit
  let C:=2^40*v
  let s:=1411467665517159063+2337302235907620864*k
  have fac : C=1+729*s := by dsimp [C,s];rw [physical];ring
  have bb : B=19+18432*s := by dsimp [s];rw [physical] at parent;linarith only [parent]
  obtain ⟨cp,upper⟩:=TriplingTiedDeepBridge.fundedPair hp hw (n:=243*s)
    (show 81∣243*s from ⟨3*s,by ring⟩)
    (show 128∣1+3*(243*s) by dsimp [s];clear * -k;omega)
    (show 10+64*(243*s)<B by clear * -bb;omega) below
  have eqc : 1+3*(243*s)=C := by clear * -fac;omega
  rw [eqc] at upper cp
  have vp : 0<v := by rw [physical];positivity
  have hi : P (2*C-1)↔P (3^41*v-1) := by
    rw [show 2*C=2^41*v by dsimp [C];ring]
    exact label hp (adaptive_odd_shift 41 v vp)
  have lo : P (9*C-1)↔P (3^42*v-1) := by
    rw [show 9*C=2^40*(9*v) by dsimp [C];ring,
      show 3^42*v=3^40*(9*v) by ring]
    exact label hp (adaptive_odd_shift 40 (9*v) (by positivity))
  have lb : shortcutStep^[11] B=9*C-1 := by
    rw [show B=19+2^11*(9*s) by clear * -bb;omega,shortcutIterate_add_pow,
      show shortcutStep^[11] 19=8 by decide,show shortcutSlope 11 19=729 by decide,fac];clear * -s;omega
  have rb : shortcutStep^[11] (9*B-1)=C := by
    rw [show 9*B-1=170+2^11*(81*s) by clear * -bb;omega,shortcutIterate_add_pow,
      show shortcutStep^[11] 170=1 by decide,show shortcutSlope 11 170=9 by decide,fac];ring
  exact (label hp lb).trans (lo.trans (merge.trans (hi.symm.trans (upper.trans (cp.symm.trans (label hp rb).symm)))))

#print axioms transfer
#print axioms agreement_of_four
end CollatzConjecture.TriplingLowerFirstShortJointDoubling
