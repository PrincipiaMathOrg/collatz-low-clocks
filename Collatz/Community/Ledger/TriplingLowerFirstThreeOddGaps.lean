import Collatz.Community.Ledger.TriplingLowerFirstShortJointDoubling
import Collatz.Community.Ledger.TriplingLowerFirstShortCrest

/-! The three odd normalized gap bases share the signed pair 16d−5 and 32d−5.
For the third coordinate 32d=27c+4, the admitted gate 12c−2 funds the
lower member and the upper member is one ordinary step from 18c−1. -/

namespace CollatzConjecture.TriplingLowerFirstThreeOddGaps
open Function TriplingAffineRoute
open private residue from Collatz.Community.Ledger.TriplingLowerFirstShortCrest
open private link buy upper from Collatz.Community.Ledger.TriplingLowerFirstShortCofactor

private theorem third {P : ℕ→Prop} {W : ℕ→ℕ} (hp : ∀ x,P x↔P (shortcutStep x))
    (hw : TriplingRaisedWeightCompatible W) {k v B c d : ℕ}
    (physical : v=935833603+1549681956*k) (parent : 2048*(2^40*v)=81*B+509)
    (cv : 512*c=3^31*v+35) (coord : 32*d=27*c+4)
    (below : TriplingAgreementBelowWith W P B) :
    (P (16*d-5)↔P 1) ∧ ((P B↔P (9*B-1)) ↔ (P (16*d-5)↔P (32*d-5))) := by
  have line : 6461081889226673298932241*k+3901766759471157291480275=4096*d := by linarith only [physical,cv,coord]
  have km : k%4096=2909 := residue (r:=2909) (by decide) line (by decide)
  let n:=k/4096
  have kk : k=2909+4096*n := by rw [←km];exact (Nat.mod_add_div _ _).symm
  clear_value n
  have bb : B=value (125349095520843932204955667,176460410110973000766455808) n := by dsimp only [value];linarith only [parent,physical,kk]
  have cc : c=5439580145405053178207572+7657578535379760946882656*n := by linarith only [cv,physical,kk]
  have dd : d=4589645747685513619112639+6461081889226673298932241*n := by linarith only [coord,cc]
  let m:=77362917623538534090063245+108907783614289933466775552*n
  let w:=174066564652961701702642301+245042513132152350300244992*n
  let z:=7252773527206737570943429+10210104713839681262510208*n
  have inner : 3^29*v=1+4*m := by dsimp only [m];rw [physical,kk];ring
  have stage : 9*m=1+4*w := by dsimp only [m,w];ring
  have diff : w+1=6*(1+4*z) := by dsimp only [w,z];ring
  have last : z%4=1 := by dsimp only [z];clear * -n;omega
  have prior:=((TriplingLowerFirstShortCofactor.residual hp hw physical parent inner stage diff below).2 last).2.2.1
  have dc : (3*z+1)/4=c := by dsimp only [z];clear * -cc;omega
  rw [dc] at prior
  obtain ⟨_,_,oldPaid,_,_,original⟩:=TriplingLowerFirstSmallGap.transfer hp hw physical parent cv below
  rw [bb] at below
  let gate : Form := (65274961744860638138490862,91890942424557131362591872)
  have paidGate:=buy hw (125349095520843932204955667,176460410110973000766455808) gate (by decide) n below
  have ca : 4*c-1=value (21758320581620212712830287,30630314141519043787530624) n := by dsimp only [value];clear * -cc;omega
  have low : 16*d-5=value (73434331962968217905802219,103377310227626772782915856) n := by dsimp only [value];clear * -dd;omega
  have high : 32*d-5=value (146868663925936435811604443,206754620455253545565831712) n := by dsimp only [value];clear * -dd;omega
  have old : 18*c-1=value (97912442617290957207736295,137836413636835697043887808) n := by dsimp only [value];clear * -cc;omega
  have fund : P (16*d-5)↔P 1 := by
    rw [low]
    rw [ca] at prior
    exact (link hp (73434331962968217905802219,103377310227626772782915856) (upper gate) 4 7 (by decide +kernel) n).trans
      (paidGate.symm.trans ((link hp gate (21758320581620212712830287,30630314141519043787530624) 2 2 (by decide +kernel) n).trans prior))
  have top : P (32*d-5)↔P (18*c-1) := by
    rw [high,old]
    exact link hp _ _ 0 1 (by decide +kernel) n
  exact ⟨fund,original.trans (iff_congr (oldPaid.trans fund.symm) top.symm)⟩

/-- At each of the three short cofactor valuations with odd normalized gap base
6d−1, the lower signed site is paid and the original comparison is equivalent
to agreement of the same two signed sites. -/
theorem transfer {P : ℕ→Prop} {W : ℕ→ℕ} (hp : ∀ x,P x↔P (shortcutStep x))
    (hw : TriplingRaisedWeightCompatible W) {k v B c d : ℕ}
    (physical : v=935833603+1549681956*k) (parent : 2048*(2^40*v)=81*B+509)
    (cv : 512*c=3^31*v+35) (coord : 8*d=3*c+1 ∨ 16*d=9*c+2 ∨ 32*d=27*c+4)
    (below : TriplingAgreementBelowWith W P B) :
    (P (16*d-5)↔P 1) ∧ ((P B↔P (9*B-1)) ↔ (P (16*d-5)↔P (32*d-5))) := by
  rcases coord with first|second|last
  · exact TriplingLowerFirstShortJointDoubling.transfer hp hw physical parent cv (Or.inl first) below
  · exact TriplingLowerFirstShortJointDoubling.transfer hp hw physical parent cv (Or.inr second) below
  · exact third hp hw physical parent cv last below

#print axioms transfer
end CollatzConjecture.TriplingLowerFirstThreeOddGaps
