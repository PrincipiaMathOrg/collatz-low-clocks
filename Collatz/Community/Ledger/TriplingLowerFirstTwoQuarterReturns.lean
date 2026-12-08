import Collatz.Community.Ledger.TriplingLowerFirstTwoHeightOne
import Collatz.Community.Ledger.TriplingLowerFirstShortTwoQuarter

/-! The remaining residue of the height-two gap for the second short cofactor.
The two gates given by 729a+2842=16384Y and 27d=128Y+1 pay the
signed grade 27Y−1 at the original parent. -/

namespace CollatzConjecture.TriplingLowerFirstTwoQuarterReturns
open Function TriplingAffineRoute
open private residue from Collatz.Community.Ledger.TriplingLowerFirstShortCrest
open private link buy terminal upper from Collatz.Community.Ledger.TriplingLowerFirstShortCofactor
open private phase from Collatz.Community.Ledger.TriplingLowerFirstTwoHeightOne

private abbrev bound : Form := (16447937030785846503102117907,22586932494204544098106343424)
private abbrev axis : Form := (677519685563796892991638048,930395792048640955046242704)
private abbrev first : Form := (15226999352918036069650202710,20910294453943667225620905984)
private abbrev second : Form := (3211945176006148233441839635,4410765236378742305404409856)
private abbrev bridge : Form := (8130236226765562715899656574,11164749504583691460554912448)
private abbrev lower : Form := (12847780704024592933767358531,17643060945514969221617639424)
private abbrev higher : Form := (12847780704024592933767358535,17643060945514969221617639424)
private abbrev two : Form := (1355039371127593785983276095,1860791584097281910092485408)
private abbrev four : Form := (2710078742255187571966552191,3721583168194563820184970816)
private abbrev last : Form := (18293031510222516110774227295,25120686385313305786248553008)
private abbrev signed : Form := (16260472453531125431799313147,22329499009167382921109824896)
private abbrev small : Form := (42344980347737305811977378,58149737003040059690390169)

/-- All physical parents on the height-two exceptional residue agree under the
original comparison hypothesis, for every valuation of (3q+1)/4. -/
private theorem exceptional {P : ℕ→Prop} {W : ℕ→ℕ} (hp : ∀ n,P n↔P (shortcutStep n))
    (hw : TriplingRaisedWeightCompatible W) {k v B c q : ℕ}
    (physical : v=935833603+1549681956*k) (parent : 2048*(2^40*v)=81*B+509)
    (cv : 512*c=3^31*v+35) (gap : 81*c=64*q+4) (q21 : q%64=21)
    (below : TriplingAgreementBelowWith W P B) : P B↔P (9*B-1) := by
  let Y:=(3*q+1)/4
  have ys : 3*q+1=4*Y := by dsimp only [Y];clear * -q21;omega
  have y16 : 16∣Y := by clear * -ys q21;omega
  obtain ⟨t,yt⟩:=y16
  have eqn : 58149737003040059690390169*k+35115900835240415623324523=524288*t := by linarith only [physical,cv,gap,ys,yt]
  have kr : k%524288=381789 := residue (r:=381789) (by decide) eqn (by decide)
  let n:=k/524288
  have kk : k=381789+524288*n := by rw [←kr];exact (Nat.mod_add_div _ _).symm
  clear_value n
  have bb : B=value bound n := by dsimp only [bound,value];linarith only [physical,parent,kk]
  have cc : c=713765594668032940764853252+980170052528609401200979968*n := by linarith only [cv,physical,kk]
  have yy : Y=677519685563796892991638048+930395792048640955046242704*n := by linarith only [gap,cc,ys]
  have blo : 18*c-5=value lower n := by dsimp only [lower,value];clear * -cc;omega
  have bhi : 18*c-1=value higher n := by dsimp only [higher,value];clear * -cc;omega
  have ytwo : 2*Y-1=value two n := by dsimp only [two,value];clear * -yy;omega
  have yfour : 4*Y-1=value four n := by dsimp only [four,value];clear * -yy;omega
  have ylast : 27*Y-1=value last n := by dsimp only [last,value];clear * -yy;omega
  obtain ⟨_,_,low,_,_,original⟩:=TriplingLowerFirstSmallGap.transfer hp hw physical parent cv below
  apply original.mpr
  refine low.trans (Iff.symm ?_)
  rw [blo] at low
  rw [bhi]
  rw [bb] at below
  have lowerPaid : P (2*Y-1)↔P 1 := by
    rw [ytwo]
    exact (link hp lower two 9 1 (by decide +kernel) n).symm.trans low
  have lastPaid : P (27*Y-1)↔P 1 := by
    rw [ylast]
    exact (link hp last (upper first) 0 14 (by decide +kernel) n).trans
      ((buy hw bound first (by decide) n below).symm.trans
      ((link hp first second 11 4 (by decide +kernel) n).trans
      ((buy hw bound second (by decide) n below).trans
      ((link hp (upper second) axis 7 0 (by decide +kernel) n).trans
      ((link hp axis small 4 0 (by decide +kernel) n).trans (terminal hp hw bound small (by decide) n below))))))
  have yp : 0<Y := by clear * -yy;omega
  obtain ⟨J,u,odd,fac⟩:=Nat.exists_eq_two_pow_mul_odd yp.ne'
  obtain ⟨hard,easy⟩:=phase hp fac odd lowerPaid
  have paidFour : P (4*Y-1)↔P 1 := by
    by_cases sign : (3^J*u)%4=3
    · exact (hard sign).trans lastPaid
    · exact easy sign
  rw [yfour] at paidFour
  exact (link hp higher signed 6 0 (by decide +kernel) n).trans
    ((link hp signed (upper bridge) 4 3 (by decide +kernel) n).trans
    ((buy hw bound bridge (by decide) n below).symm.trans
    ((link hp bridge four 2 2 (by decide +kernel) n).trans paidFour)))

/-- The original parent comparison on the complete second short cofactor
at normalized gap height two. -/
theorem paid {P : ℕ→Prop} {W : ℕ→ℕ} (hp : ∀ n,P n↔P (shortcutStep n))
    (hw : TriplingRaisedWeightCompatible W) {k v B c q : ℕ}
    (physical : v=935833603+1549681956*k) (parent : 2048*(2^40*v)=81*B+509)
    (cv : 512*c=3^31*v+35) (gap : 81*c=64*q+4) (odd : Odd q)
    (below : TriplingAgreementBelowWith W P B) : P B↔P (9*B-1) := by
  by_cases q21 : q%64=21
  · exact exceptional hp hw physical parent cv gap q21 below
  · exact TriplingLowerFirstShortTwoQuarter.paid hp hw physical parent cv gap odd q21 below

#print axioms paid
end CollatzConjecture.TriplingLowerFirstTwoQuarterReturns
