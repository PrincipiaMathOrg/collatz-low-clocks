import Collatz.Community.Ledger.Lower16DutyAdjacent
import Collatz.Community.Ledger.Lower16DutyCutoff
namespace CollatzConjecture.Lower16DoublePurchase
open Lower16DutyEndpoints (b z X)
open Lower16DutyContraction (period steps1)
open private solveIndex from Collatz.Community.Ledger.Lower16DutyAdjacent
open private lift from Collatz.Community.Ledger.Original54HeightOneBook
open NativeUpperPathAPI (value upper)
open Lower16SiblingPaths (B)
set_option exponentiation.threshold 10000
set_option maxRecDepth 16000
set_option maxHeartbeats 5000000
def Hit (t v : ℕ) := 177147*X t=143731+2^88*v
private theorem index {t v : ℕ} (hit : Hit t v) : ∃ n,t=61585418201896093051211854+309485009821345068724781056*n ∧ v=142856831171966852783381+717897987691852588770249*n :=by
  have sh : 15873010369462389242421+717897987691852588770249*t=177147*X t :=by unfold X;ring
  have h : 15873010369462389242421+717897987691852588770249*t=143731+309485009821345068724781056*v :=sh.trans hit
  have raw : (15873010369462389242421:ℤ)+717897987691852588770249*(t:ℤ)=143731+309485009821345068724781056*(v:ℤ) :=by exact_mod_cast h
  obtain ⟨n,ht,hv⟩:=solveIndex (r:=61585418201896093051211854) (v:=142856831171966852783381) (i:=164282658165267030105892473) (k:=381078843778557517916246) (by decide) (by decide) (Int.natCast_nonneg _) (by decide +kernel) (by decide +kernel) raw
  exact ⟨n,by exact_mod_cast ht,by exact_mod_cast hv⟩
theorem left {t v : ℕ} (hit : Hit t v) : shortcutStep^[138] (b t)=1+3^33*v :=by
  obtain ⟨n,rfl,rfl⟩:=index hit
  clear hit
  have eq : b (61585418201896093051211854+309485009821345068724781056*n)=331646366966624939530533183615907596994552451218+1666621452522981500572624263918916577873400692736*n :=by dsimp [b,z,value,B];omega
  rw [eq,show 1+3^33*(142856831171966852783381+717897987691852588770249*n)=794149776831160751390365199212428163264+3990838394187339929534246675572349035227*n by ring]
  exact lift (i:=138) (j:=0) (b:=331646366966624939530533183615907596994552451218) (n:=794149776831160751390365199212428163264) (bs:=1666621452522981500572624263918916577873400692736) (ns:=3990838394187339929534246675572349035227) (by decide +kernel) n
theorem right {t v : ℕ} (hit : Hit t v) : shortcutStep^[138] (9*b t-1)=0+1*v :=by
  obtain ⟨n,rfl,rfl⟩:=index hit
  clear hit
  have eq : 9*b (61585418201896093051211854+309485009821345068724781056*n)-1=2984817302699624455774798652543168372950972060961+14999593072706833505153618375270249200860606234624*n :=by dsimp [b,z,value,B];omega
  rw [eq,show 0+1*(142856831171966852783381+717897987691852588770249*n)=142856831171966852783381+717897987691852588770249*n by ring]
  exact lift (i:=138) (j:=0) (b:=2984817302699624455774798652543168372950972060961) (n:=142856831171966852783381) (bs:=14999593072706833505153618375270249200860606234624) (ns:=717897987691852588770249) (by decide +kernel) n
theorem halves (k n : ℕ) : shortcutStep^[k] (2^k*n)=n :=by
  induction k with
  | zero =>simp
  | succ k ih =>
    rw [Function.iterate_succ_apply,pow_succ,show 2^k*2*n=(2^k*n)+(2^k*n) by ring]
    have div (m : ℕ) : shortcutStep (m+m)=m :=by unfold shortcutStep;rw [if_pos ⟨m,rfl⟩];omega
    rw [div,ih]
def r : ℕ:=1025
def k : ℕ:=1677
theorem pay_upper {t w : ℕ} (hit : Hit t (4^r*w)) : shortcutStep^[2188] (9*b t-1)=w :=by
  have start:=right hit
  rw [show 2188=2*r+138 by decide,Function.iterate_add_apply,start,Nat.zero_add,Nat.one_mul,
    show 4^r=2^(2*r) by rw [pow_mul];rfl,halves]
theorem lower_stage {t w : ℕ} (hit : Hit t (4^r*w)) : shortcutStep^[2188] (b t)=1+3^33*(3^r*w) :=by
  have start:=left hit
  rw [show 2188=2*r+138 by decide,Function.iterate_add_apply,start,
    show 3^33*(4^r*w)=4^r*(3^33*w) by ring,period 1 steps1];ring
theorem pay_lower {t w u : ℕ} (hit : Hit t (4^r*w)) (h : 1+3^33*(3^r*w)=2^k*u) :
    shortcutStep^[3865] (b t)=u :=by
  rw [show 3865=k+2188 by decide,Function.iterate_add_apply,lower_stage hit,h,halves]
#print axioms left
#print axioms right
#print axioms pay_lower
#print axioms pay_upper
end CollatzConjecture.Lower16DoublePurchase
