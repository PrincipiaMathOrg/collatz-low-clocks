import Collatz.Community.Ledger.WalletNativeOwnerBound
import Collatz.Community.Ledger.WalletLockTrapProtection
namespace CollatzConjecture.WalletNativeLockExit
open WalletLockTrapReceipts (Chart charts c398 c4273)
open OriginalMarkedOwner (Mark)
open Row314CommonRank (parent Guard)
open WalletRawOwnerShapes (Line remaining)
open AffineMergeChecker (Aff)
set_option maxHeartbeats 3500000
set_option maxRecDepth 16000
def centre (h : ℕ) :=665+729*(h/8)
private theorem classify {h z c : ℕ} {w : Line} (mem : w∈remaining)
    (five : h%8=7) (own : parent h=w.a+w.s*z) (gate : c=w.b+w.m*z)
    (lock : centre h%1024=0) :
    ∃ e∈charts,∃ t,parent h=e.o.eval t ∧ c=e.g.eval t :=by
  simp only [remaining,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · change 82+288*h=942130+1119744*z at own
    unfold centre at lock;omega
  · change 82+288*h=11317042+80621568*z at own
    change c=2514898+17915904*z at gate
    have he : h=39295+279936*z :=by omega
    have shape : centre h=3580784+25509168*z :=by unfold centre;rw [he];omega
    rw [shape] at lock
    have modEq : Nat.ModEq 1024 (3580784+25509168*z) (3580784+25509168*51) :=lock.trans (by decide +kernel)
    have part : z%64=51 :=(modEq.add_left_cancel' 3580784).cancel_left_div_gcd (by decide +kernel)
    have eq :=Nat.mod_add_div z 64
    refine ⟨c398,by simp [charts],z/64,?_,?_⟩
    · change 82+288*h=4123017010+5159780352*(z/64);omega
    · change c=916226002+1146617856*(z/64);omega
  · change 82+288*h=132249394+161243136*z at own
    unfold centre at lock;omega
  · change 82+288*h=297010+995328*z at own
    unfold centre at lock;omega
  · change 82+288*h=409906+746496*z at own
    unfold centre at lock;omega
  · change 82+288*h=409906+746496*z at own
    unfold centre at lock;omega
  · change 82+288*h=1343026+4478976*z at own
    unfold centre at lock;omega
  · change 82+288*h=1343026+4478976*z at own
    unfold centre at lock;omega
  · change 82+288*h=2836018+4478976*z at own
    unfold centre at lock;omega
  · change 82+288*h=2836018+4478976*z at own
    unfold centre at lock;omega
  · change 82+288*h=7651378+35831808*z at own
    unfold centre at lock;omega
  · change 82+288*h=34525234+53747712*z at own
    unfold centre at lock;omega
  · change 82+288*h=1502002+2239488*z at own
    change c=1582354+2359296*z at gate
    have he : h=5215+7776*z :=by omega
    have shape : centre h=475244+708588*z :=by unfold centre;rw [he];omega
    rw [shape] at lock
    have modEq : Nat.ModEq 1024 (475244+708588*z) (475244+708588*159) :=lock.trans (by decide +kernel)
    have part : z%256=159 :=(modEq.add_left_cancel' 475244).cancel_left_div_gcd (by decide +kernel)
    have eq :=Nat.mod_add_div z 256
    refine ⟨c4273,by simp [charts],z/256,?_,?_⟩
    · change 82+288*h=357580594+573308928*(z/256);omega
    · change c=376710418+603979776*(z/256);omega
  · change 82+288*h=33529906+35831808*z at own
    unfold centre at lock;omega

/-- The native comparison cannot have the high two-adic lock of the
apparent signed centre 0 versus -5 after the actual protection tests. -/
theorem exit_before_ten {extra : ℕ→Prop} {c : ℕ} (mark : Mark extra c)
    (clear : ∀ n,0<n → n<c → ReachesOne n) :
    ∃ h,Guard h ∧ Row314CostedPointed.terminal h c ∧ h%8=7 ∧ centre h%1024≠0 :=by
  obtain ⟨h,z,w,guard,res,bad,used,five,_,mem,_,owner,gate⟩:=WalletNativeOwnerBound.fourteen mark clear
  refine ⟨h,guard,used,five,?_⟩
  intro lock
  obtain ⟨e,actual,t,op,gp⟩:=classify mem five owner gate lock
  have kp : Row314TwoFamilyIndependentPointed.Keep (parent h) :=by
    rcases res.1 with ⟨even,_⟩|⟨_,keep⟩
    · omega
    · exact keep
  rw [op] at kp bad
  obtain ⟨r,phase,address⟩:=WalletLockTrapProtection.trace actual t kp
  obtain ⟨l,u,lp,lt,up,ut,labels⟩:=WalletLockTrapReceipts.pay actual phase t address
  have inv (x : ℕ) : ReachesOne x ↔ ReachesOne (shortcutStep x) :=
    (reachesOne_iff_shortcut x).trans ((shortcutReachesOne_step_iff x).symm.trans (reachesOne_iff_shortcut _).symm)
  have both:=labels ReachesOne inv
  rw [←gp] at lt ut
  exact bad.elim (fun no=>no (both.1.mpr (clear l lp lt))) (fun no=>no (both.2.mpr (clear u up ut)))
#print axioms exit_before_ten
end CollatzConjecture.WalletNativeLockExit
