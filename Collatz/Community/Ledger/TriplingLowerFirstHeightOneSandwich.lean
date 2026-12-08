import Collatz.Community.Ledger.TriplingLowerFirstShortTwoAxis
import Collatz.Community.Ledger.TriplingLowerFirstTernaryReturn

/-! A paid middle grade between two representatives of the original comparison. -/

namespace CollatzConjecture.TriplingLowerFirstHeightOneSandwich
open TriplingAffineRoute
open private label from Collatz.Community.Ledger.TriplingLowerFirstEvenFour
open private join from Collatz.Community.Ledger.TriplingLowerFirstShortTwo
open private buy terminal from Collatz.Community.Ledger.TriplingLowerFirstShortCofactor
open private residue from Collatz.Community.Ledger.TriplingLowerFirstShortCrest
open private geometry from Collatz.Community.Ledger.TriplingLowerFirstTernaryReturn

/-- At least one neighbor shares the invariant label of the middle grade. -/
theorem neighbors {P : ℕ→Prop} (hp : ∀ n,P n↔P (shortcutStep n)) {z : ℕ} (pos : 0<z) :
    (P (z-1)↔P (3*z-1)) ∨ (P (9*z-1)↔P (3*z-1)) := by
  obtain ⟨h,v,fac,odd⟩:=adaptive_exists_odd_part z pos
  let a:=3^h*v
  have oa : Odd a := ((by decide : Odd (3:ℕ)).pow).mul odd
  have shift (k : ℕ) (kp : 0<k) : P (k*z-1)↔P (k*a-1) := by
    rw [show k*z=2^h*(k*v) by rw [fac];ring,show k*a=3^h*(k*v) by dsimp [a];ring]
    exact label hp (adaptive_odd_shift h (k*v) (Nat.mul_pos kp odd.pos))
  have l:=shift 1 (by decide)
  simp only [one_mul] at l
  by_cases f : a%4=3
  · exact Or.inl (l.trans ((adaptive_free_phase hp f).trans (shift 3 (by decide)).symm))
  · have f' : (3*a)%4=3 := by have o:=Nat.odd_iff.mp oa;clear * -o f;omega
    have e:=adaptive_free_phase hp f'
    rw [show 3*(3*a)=9*a by ring] at e
    exact Or.inr ((shift 9 (by decide)).trans (e.symm.trans (shift 3 (by decide)).symm))

private abbrev row_b : Form := (4901023034190627228047217206276848204019731, 6357656297771383287706849151302019416326144)
private abbrev row_s : Form := (6728257786406163727432814250945552818911136, 8727963568087712425891397479476727340041449)
private abbrev row_l : Form := (6728257786406163727432814250945552818911135, 8727963568087712425891397479476727340041449)
private abbrev row_m : Form := (20184773359218491182298442752836658456733407, 26183890704263137277674192438430182020124347)
private abbrev row_r : Form := (60554320077655473546895328258509975370200223, 78551672112789411833022577315290546060373041)
private abbrev row_a : Form := (15700982484045266232039937544132031770787823, 20367472153163108276681951797701440132087808)
private abbrev row_g : Form := (4845163858082369743417944283986819305963518, 6285195213566005335561053533150026217291776)
private abbrev row_u : Form := (43606474722741327690761498555881373753671661, 56566756922094048020049481798350235955625984)
private abbrev row_h : Form := (3828277616262613130601832520680943649156359, 4966080168743510388591449705204958986502144)
private abbrev row_d : Form := (1514369452550662252318666815599154298879, 1964455261686256585328120350858549395456)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 1600000 in
/-- The complete surviving sign at height 51 satisfies original parent agreement. -/
theorem agreement {P : ℕ→Prop} {W : ℕ→ℕ} (hp : ∀ n,P n↔P (shortcutStep n))
    (hw : TriplingRaisedWeightCompatible W) {k v B c Y u : ℕ}
    (physical : v=935833603+1549681956*k) (parent : 2048*(2^40*v)=81*B+509)
    (cv : 512*c=3^31*v+35) (axis : 65536*Y=3^36*v+18745)
    (fac : Y=2^51*u) (phase : (3^51*u)%4=3)
    (below : TriplingAgreementBelowWith W P B) : P B↔P (9*B-1) := by
  have ur : u%4=1 := by rw [Nat.mul_mod] at phase;norm_num at phase;clear * -phase;omega
  have up : u=1+4*(u/4) := by rw [←ur];exact (Nat.mod_add_div _ _).symm
  have lin : 58149737003040059690390169*k+35115863941752268204217195=147573952589676412928*(u/4) := by
    linarith only [physical,axis,fac,up]
  have kr : k%147573952589676412928=113762573346736726877 := residue (r:=113762573346736726877) (by decide) lin (by decide)
  let n:=k/147573952589676412928
  have kk : k=113762573346736726877+147573952589676412928*n := by rw [←kr];exact (Nat.mod_add_div _ _).symm
  clear_value n
  have bb : B=value row_b n := by dsimp [row_b,value];linarith only [physical,parent,kk]
  have vv : v=176295807183564437124722965015+228692691503821008993326727168*n := by linarith only [physical,kk]
  have cc : c=212682089792367396144546251148941313842020+275893342707972799366191650289164388139008*n := by linarith only [physical,cv,kk]
  have budget : TriplingAgreementBelowWith W P (value row_b n) := bb ▸ below
  let z:=value row_s n
  have zp : 0<z := by dsimp [z,row_s,value];clear * -n;omega
  have le : z-1=value row_l n := by dsimp [z,row_s,row_l,value];clear * -n;omega
  have me : 3*z-1=value row_m n := by dsimp [z,row_s,row_m,value];clear * -n;omega
  have re : 9*z-1=value row_r n := by dsimp [z,row_s,row_r,value];clear * -n;omega
  have ab : 81*(2^40*v)-17=value row_a n := by rw [vv];dsimp [row_a,value];clear * -n;omega
  have hi : 18*c-1=value row_h n := by rw [cc];dsimp [row_h,value];clear * -n;omega
  have lower:=join hp row_a row_l 109 0 (by decide) n
  have middle:=join hp row_m row_d 0 102 (by decide) n
  have gateBase:=join hp row_h row_g 6 0 (by decide) n
  have upper:=join hp row_u row_r 55 0 (by decide) n
  have midPaid:=middle.trans (terminal hp hw row_b row_d (by decide) n budget)
  obtain left|right:=neighbors hp zp
  · rw [le,me] at left
    have tr : (2^40*v)%729=1 := by rw [physical,Nat.mul_add,←Nat.mul_assoc,Nat.add_mod,Nat.mul_mod (2^40*1549681956)];norm_num
    apply (geometry hp hw tr (show 16∣2^40*v from ⟨2^36*v,by ring⟩) parent (le_refl B) below).mpr
    rw [ab];exact lower.trans (left.trans midPaid)
  · rw [re,me] at right
    obtain ⟨_,_,low,_,_,base⟩:=TriplingLowerFirstSmallGap.transfer hp hw physical parent cv below
    apply base.mpr
    apply low.trans
    rw [hi]
    have gate:=buy hw row_b row_g (by decide) n budget
    change P (value row_g n) ↔ P (value row_u n) at gate
    exact (gateBase.trans (gate.trans (upper.trans (right.trans midPaid)))).symm

#print axioms neighbors
#print axioms agreement
end CollatzConjecture.TriplingLowerFirstHeightOneSandwich
