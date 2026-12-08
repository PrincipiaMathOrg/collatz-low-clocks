import Collatz.Community.Ledger.TriplingLowerFirstHeightOneSandwich
import Collatz.Community.Ledger.TriplingLowerFirstSynchronizedGapFive

namespace CollatzConjecture.TriplingLowerFirstThirdHeightFortyFour
open TriplingAffineRoute
open private link buy upper terminal from Collatz.Community.Ledger.TriplingLowerFirstShortCofactor
open private residue from Collatz.Community.Ledger.TriplingLowerFirstShortCrest
open private twoGates from Collatz.Community.Ledger.TriplingLowerFirstSynchronizedGapFive

/-- Three funded labels suffice to select one of two target representatives.
On the even branch the outer grades have the same label. -/
theorem selector {P : ℕ→Prop} (hp : ∀ n,P n↔P (shortcutStep n)) {z : ℕ}
    (pz : P z↔P 1) (p3 : P (3*z+8)↔P 1) (p9 : P (9*z+29)↔P 1) :
    (P (3*z+1)↔P 1) ∨ (P (9*z+28)↔P 1) := by
  let n:=z/2
  have cases : z=1+2*n ∨ z=2*n := by dsimp [n];omega
  clear_value n
  rcases cases with odd|even
  · left
    have eq:=link hp (1,2) (4,6) 1 1 (by decide) n
    change P (1+2*n)↔P (4+6*n) at eq
    rw [odd,show 3*(1+2*n)+1=4+6*n by ring]
    exact eq.symm.trans (odd ▸ pz)
  · right
    let a:=3*n+5
    have lc:=link hp (8,6) (4,3) 1 0 (by decide) n
    have rc:=link hp (29,18) (44,27) 1 0 (by decide) n
    have mc:=link hp (28,18) (14,9) 1 0 (by decide) n
    dsimp only [value] at lc rc mc
    have l : P (a-1)↔P 1 := by
      rw [show a-1=4+3*n by dsimp [a];omega]
      rw [show 3*z+8=8+6*n by clear * -even;omega] at p3
      exact lc.symm.trans p3
    have h : P (9*a-1)↔P 1 := by
      rw [show 9*a-1=44+27*n by dsimp [a];omega]
      rw [show 9*z+29=29+18*n by clear * -even;omega] at p9
      exact rc.symm.trans p9
    have target : P (9*z+28)↔P (3*a-1) := by
      rw [show 9*z+28=28+18*n by omega,show 3*a-1=14+9*n by dsimp [a];omega]
      exact mc
    obtain free|free:=TriplingLowerFirstHeightOneSandwich.neighbors hp (show 0<a by dsimp [a];omega)
    · exact target.trans (free.symm.trans l)
    · exact target.trans (free.symm.trans h)

private abbrev budget : Form := (76391681081151750870593506929895176211,6208648728292366491901219874318378336256)
private abbrev upperB : Form := (687525129730365757835341562369056585898,55877838554631298427110978868865405026304)
private abbrev cofactor : Form := (2747902424526179308247575,223332706546700204095045632)
private abbrev lowerFive : Form := (11188297858099949432888898526965137403,909316437147859568223532050513603330048)
private abbrev middleFive : Form := (44753191432399797731555594107860549627,3637265748591438272894128202054413320192)
private abbrev targetFive : Form := (89506382864799595463111188215721099259,7274531497182876545788256404108826640384)
private abbrev newFive : Form := (134259574297199393194666782323581648891,10911797245774314818682384606163239960576)
private abbrev gateA : Form := (67129787148599696597333391161790824446,5455898622887157409341192303081619980288)
private abbrev gateB : Form := (70721092633915729748631062293903090774,5747777973082766653462326047690924752896)
private abbrev seed : Form := (158995275371864145098597,12922163778453346597864482)
private abbrev lam : Form := (49103575866020360404850936116861661176,3990838394187339929534246675572349035227)
private abbrev xt : Form := (147310727598061081214552808350584983529,11972515182562019788602740026717047105681)
private abbrev xm : Form := (441932182794183243643658425051754950612,35917545547686059365808220080151141317043)
private abbrev pt : Form := (147310727598061081214552808350584983536,11972515182562019788602740026717047105681)
private abbrev pm : Form := (441932182794183243643658425051754950613,35917545547686059365808220080151141317043)

private theorem newDonor {P : ℕ→Prop} {W : ℕ→ℕ} (hp : ∀ n,P n↔P (shortcutStep n))
    (hw : TriplingRaisedWeightCompatible W) (n : ℕ)
    (below : TriplingAgreementBelowWith W P (value budget n)) : P (value newFive n)↔P 1 :=
  (link hp newFive (upper gateA) 4 3 (by decide) n).trans
    ((buy hw budget gateA (by decide) n below).symm.trans
    ((link hp gateA (upper gateB) 0 8 (by decide) n).trans
    ((buy hw budget gateB (by decide) n below).symm.trans
    ((link hp gateB seed 55 0 (by decide +kernel) n).trans
    (terminal hp hw budget seed (by decide) n below)))))

set_option maxHeartbeats 2200000 in
/-- At height forty-four on the third physical chart the original weighted
parent comparison holds for every odd cofactor. -/
theorem agreement {P : ℕ→Prop} {W : ℕ→ℕ} (hp : ∀ n,P n↔P (shortcutStep n))
    (hw : TriplingRaisedWeightCompatible W) {k v B c d w : ℕ}
    (physical : v=935833603+1549681956*k) (parent : 2048*(2^40*v)=81*B+509)
    (shape : 512*c=3^31*v+35) (chart : 32*d=27*c+4) (fac : d=2^44*w) (odd : Odd w)
    (below : TriplingAgreementBelowWith W P B) : P B↔P (9*B-1) := by
  obtain ⟨middle,goal⟩:=TriplingLowerFirstThreeOddGaps.transfer hp hw physical parent shape
    (Or.inr (Or.inr chart)) below
  have axis : 2^14*d=3^34*v+2993 := by linarith only [shape,chart]
  obtain ⟨a,ha⟩:=odd
  have row : 6461081889226673298932241*k+3901766759471157291480275=72057594037927936+144115188075855872*a := by linarith only [fac,ha,axis,physical]
  have kr : k%144115188075855872=1773204117068637 := by
    have rem : 6461081889226673298932241*k+3901766687413563253552339=144115188075855872*a := by linarith only [row]
    exact residue (r:=1773204117068637) (by decide) rem (by decide)
  let n:=k/144115188075855872
  have kk : k=1773204117068637+144115188075855872*n := by rw [←kr];exact (Nat.mod_add_div _ _).symm
  clear_value n
  have dd : d=2797074464524987358222224631741284352+227329109286964892055883012628400832512*n := by linarith only [axis,physical,kk]
  have bb : B=value budget n := by dsimp only [budget,value];linarith only [parent,physical,kk]
  have qb : 9*B-1=value upperB n := by dsimp only [budget,upperB,value] at bb ⊢;clear * -bb;omega
  have dv : 65536∣d := fac ▸ dvd_mul_of_dvd_left (by decide : 65536∣2^44) w
  have trit : d%81=44 := by rw [dd,Nat.add_mod,Nat.mul_mod];norm_num
  obtain ⟨lower,_⟩:=twoGates hp hw (show 0<d by clear * -dd;omega) dv
    (Or.inr (Or.inr trit)) (by linarith only [parent,axis,physical,Nat.zero_le k] : 16*d≤B) below
  have lf : 4*d-5=value lowerFive n := by dsimp only [value,lowerFive];clear * -dd;omega
  have mf : 16*d-5=value middleFive n := by dsimp only [value,middleFive];clear * -dd;omega
  have tf : 32*d-5=value targetFive n := by dsimp only [value,targetFive];clear * -dd;omega
  rw [lf] at lower
  have mid : P (value middleFive n)↔P 1 := mf ▸ middle
  have budgetBelow : TriplingAgreementBelowWith W P (value budget n) := bb ▸ below
  have pz:=(link hp lowerFive lam 47 0 (by decide +kernel) n).symm.trans lower
  have p3:=(link hp middleFive pt 49 0 (by decide +kernel) n).symm.trans mid
  have p9:=(link hp newFive pm 49 0 (by decide +kernel) n).symm.trans (newDonor hp hw n budgetBelow)
  have h3 : value pt n=3*value lam n+8 := by dsimp only [value,pt,lam];ring
  have h9 : value pm n=9*value lam n+29 := by dsimp only [value,pm,lam];ring
  rw [h3] at p3
  rw [h9] at p9
  obtain left|right:=selector hp pz p3 p9
  · have hl : value xt n=3*value lam n+1 := by dsimp only [value,xt,lam];ring
    rw [←hl] at left
    rw [qb,bb]
    exact ((link hp budget xt 110 0 (by decide +kernel) n).trans left).trans
      ((link hp upperB cofactor 51 0 (by decide +kernel) n).trans
      (terminal hp hw budget cofactor (by decide) n budgetBelow)).symm
  · have hr : value xm n=9*value lam n+28 := by dsimp only [value,xm,lam];ring
    rw [←hr] at right
    apply goal.mpr
    rw [tf]
    exact middle.trans ((link hp targetFive xm 50 0 (by decide +kernel) n).trans right).symm

#print axioms selector
#print axioms agreement
end CollatzConjecture.TriplingLowerFirstThirdHeightFortyFour
