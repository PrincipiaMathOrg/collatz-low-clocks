import Collatz.Community.Ledger.Row314TowerCrest
import Collatz.Community.Ledger.Row314TowerSlope
import Collatz.Community.Ledger.Row314SparseReserve

namespace CollatzConjecture.Row314TowerDepth
open Row314TowerCrest (Phase B E G phase187 route three)
open Row314SparseReserve (Paid Need Lock Tight tight rank Required)
open Row314TowerSlope (factor_odd binary_bound unmixed unbalanced nonlinear)
open Row314TallLive (run witness)
open Row314FirstPaper (Raw)
open Row314SparseTransport (Relay)
open Row314SourcePrice (Tracked)
open OneFamilyRetainedSource (live)
open TriplingOneFamilySparseRequests (RequestRay source parent)
open TriplingMersenneSupport (paperRequests S)
open OneFamilyThirdRowSourceBypass (SStarAvoidThirdRow)
open SparseReverseBlocks (tower buyer)
open private three_mem from Collatz.Community.Ledger.OneFamilyTowerSupportCore

set_option maxHeartbeats 22000000
set_option maxRecDepth 90000

variable {k a w : ℕ}

theorem unneeded (h : Phase k a w) : ¬Need (B k) := by
  rintro ⟨n,r,no,_⟩
  obtain ⟨z,p,l,_,m⟩ := route h r
  exact no _ p l m

theorem dyadic (h : Phase k a w) : tower k=2^(a+3)*w := by
  unfold tower
  rw [pow_add,mul_comm (2^a),mul_assoc]
  have f := h.address
  unfold E at f
  omega

theorem unlocked {v : ℕ} (h : Phase k a w) (r : G a w%256=187)
    (pv : 0 < v) (crest : 243*G a w-1=128*(2^(run a)*v-1)) :
    ¬Lock (B k) := by
  have adr := h.address
  have d : 8192∣E a w := dvd_mul_of_dvd_left
    (show 2^13 ∣ 2^a from pow_dvd_pow 2 (by have := h.depth; omega)) _
  have g : k%8192=1045 := by omega
  have odd : w%2=1 := factor_odd (x:=3^a) (by unfold G at r; omega)
  have len : a/3 < run a := by unfold run; omega
  unfold Lock
  rw [show B k/144=k by unfold B; omega]
  rintro (x|y|⟨l,p,q,u,z⟩|⟨l,i,q,y,u,z⟩|⟨l,q,u,z⟩)
  · omega
  · omega
  · exact unbalanced odd (dyadic h) r z
  · exact nonlinear odd (dyadic h) pv crest len z
  exact unmixed odd (dyadic h) h.crest z

private theorem coordinates {k e : ℕ} (f : 243*k+17=8*e)
    (d : 1024∣e) (big : 2^60 ≤ e) :
    ∃ t : ℕ, 561151+497664*t=2*e-1 ∧ 1330138+1179648*t=10+144*k := by
  obtain ⟨u,eq⟩ := d
  have lin : k+8192*(184*k+13)=1045+8192*(6203*u) := by omega
  have g : k%8192=1045 := by
    have m := congrArg (fun a : ℕ => a%8192) lin
    simp only [Nat.add_mul_mod_self_left] at m
    exact m
  clear lin eq
  have form : k=1045+8192*(k/8192) := by
    have h := Nat.mod_add_div k 8192
    rw [g] at h
    exact h.symm
  clear g
  have p : 1 ≤ k/8192 := by norm_num at big;omega
  obtain ⟨t,ht⟩ := Nat.exists_eq_add_of_le p
  rw [ht] at form
  clear p ht
  exact ⟨t,by omega,by omega⟩

theorem retained (h : Phase k a w) (ha : 74 ≤ a)
    (pw : 0 < w) (live0 : live (2*E a w-1)) : S (B k) := by
  have f := h.address
  have d : 2^60∣E a w := dvd_mul_of_dvd_left (pow_dvd_pow 2 (by omega : 60 ≤ a)) _
  have big : 2^60 ≤ E a w := Nat.le_of_dvd (by unfold E; positivity) d
  have dv : 1024∣E a w := dvd_mul_of_dvd_left
    (show 2^10 ∣ 2^a from pow_dvd_pow 2 (by omega)) _
  obtain ⟨t,se,pe⟩ := coordinates f dv big
  exact Row314FirstPaper.same_support.mp ⟨2*E a w-1,live0,⟨561151,497664,1330138,1179648⟩,
    three_mem (by decide),t,se,pe⟩

theorem every (a : ℕ) (ha : 74 ≤ a) :
    ∃ k w, 2^a < B k ∧ Phase k a w ∧ S (B k) ∧ ¬Tracked (B k) ∧
      ¬Tight (B k) ∧ Paid Tight (B k) ∧ ¬Required Tight (B k) := by
  obtain ⟨k,w,v,addr,r,p,q,e,l⟩ := witness a ha
  have h : Phase k a w := phase187 (by omega) addr r
  have no : ¬Tight (B k) := fun t => t.2.elim (unlocked h r q e) (unneeded h)
  have big : 2^a < B k := by
    have le := Nat.le_mul_of_pos_right (2^a) p
    unfold B
    omega
  exact ⟨k,w,big,h,retained h ha p l,Row314TowerCrest.excluded h,no,
    tight.outside ⟨by unfold B; omega,by unfold B; omega⟩ no,fun s => no s.1⟩

theorem cofinal (M : ℕ) : ∃ b, M < b ∧ S b ∧ ¬Tight b ∧ Paid Tight b := by
  obtain ⟨k,_,gt,_,s,_,off,pay,_⟩ := every (M+74) (by omega)
  have u : M+74 < 2^(M+74) := Nat.lt_two_pow_self
  exact ⟨B k,by omega,s,off,pay⟩

#print axioms unneeded
#print axioms dyadic
#print axioms unlocked
#print axioms retained
#print axioms every
#print axioms cofinal
end CollatzConjecture.Row314TowerDepth
