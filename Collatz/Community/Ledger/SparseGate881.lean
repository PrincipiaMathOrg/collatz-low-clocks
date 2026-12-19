import Collatz.Community.Ledger.SparseReversePaid
namespace CollatzConjecture.SparseGate881
open Function SparseReverseBlocks TriplingSparseObstruction
open TriplingOneFamilySparseRequests (sparse_of_request drops RequestRay)
open TriplingMersenneSupport (paperRequests S)
set_option maxHeartbeats 1800000
set_option maxRecDepth 40000

def k (v : ℕ) := 881+2187*v
def c (v : ℕ) := 118810+294912*v
def B (v : ℕ) := buyer (k v)
def src (v : ℕ) := 475239+1179648*v

theorem chart (v : ℕ) :
    c v=buyer (825+2048*v) ∧ c v<B v ∧ 4*c v-1=src v ∧ B v=126874+314928*v := by
  unfold c B k buyer src;omega

theorem bridge (v : ℕ) :
    shortcutStep^[2] (src v)=9*c v-1 ∧
    shortcutStep^[11] (9*c v-1)=9*B v-1 ∧
    shortcutStep^[13] (src v)=9*B v-1 := by
  have h : shortcutStep^[2] (src v)=9*c v-1 := by
    have eq : src v=475239+2^2*(294912*v) := by unfold src;omega
    rw [eq,shortcutIterate_add_pow,show shortcutStep^[2] 475239=1069289 by decide +kernel,
      show shortcutSlope 2 475239=9 by decide +kernel];unfold c;omega
  have t : shortcutStep^[11] (9*c v-1)=9*B v-1 := by
    rw [show 9*c v-1=1069289+2^11*(1296*v) by unfold c;omega,
      shortcutIterate_add_pow,show shortcutStep^[11] 1069289=1141865 by decide +kernel,
      show shortcutSlope 11 1069289=2187 by decide +kernel,(chart v).2.2.2];omega
  exact ⟨h,t,by rw [show 13=11+2 by decide,iterate_add_apply,h,t]⟩

def check (j : ℕ) : Bool := decide (475239 ≤ shortcutStep^[j] 475239 ∧
  2^j∣1179648 ∧ 1179648 ≤ shortcutSlope j 475239*(1179648/2^j))

theorem early (v : ℕ) {j : ℕ} (l : j<13) : src v ≤ shortcutStep^[j] (src v) := by
  have all : (List.range 13).all check=true := by decide +kernel
  have ok:=List.all_eq_true.mp all j (List.mem_range.mpr l)
  obtain ⟨small,dvd,growth⟩:=of_decide_eq_true ok
  have eq : src v=475239+2^j*((1179648/2^j)*v) := by
    rw [←mul_assoc,Nat.mul_div_cancel' dvd];rfl
  conv => rhs;rw [eq,shortcutIterate_add_pow,←mul_assoc]
  exact Nat.add_le_add small (Nat.mul_le_mul_right v growth)

theorem preserve {v : ℕ} (mem : oorWitness (B v)) : oorWitness (c v) := by
  obtain ⟨j,b,hit,safe⟩:=mem
  have shape : src v=615+576*(824+2048*v) := by unfold src;omega
  have rel : src v≤615+576*j := by have := (chart v).2.2.2;unfold src;omega
  refine ⟨824+2048*v,by unfold c;omega,by rw [←shape];exact (bridge v).1,?_⟩
  rw [←shape]
  intro a ha
  by_cases l : a<13
  · exact early v l
  have sl : (src v).size ≤ (615+576*j).size := Nat.size_le.mpr (lt_of_le_of_lt rel
    (Nat.size_le.mp (le_refl _)))
  have orig := rel.trans (safe (a-13+2) (by omega))
  rw [iterate_add_apply,hit] at orig
  rw [show a=a-13+13 by omega,iterate_add_apply,(bridge v).2.2]
  exact orig

theorem support {b : ℕ} (mem : oorWitness b) : S b := by
  obtain ⟨j,bj,_,alive⟩:=mem
  let r : RequestRay:=⟨615,576,154,144⟩
  have hr : r∈paperRequests := List.mem_of_getElem? (show paperRequests[0]?=some r from rfl)
  have safe (f x : ℕ) (h : ∀ a≤f,x ≤ shortcutStep^[a] (615+576*j)) : drops x f (615+576*j)=false := by
    suffices ∀ n, (∀ a≤f,x ≤ shortcutStep^[a] n) → drops x f n=false from this _ h
    clear h
    induction f with
    | zero => intro n test;have this : x≤n := test 0 le_rfl;simp [drops,this]
    | succ f ih =>
      intro n test
      have q : x≤n := test 0 (by omega)
      have v:=ih (shortcutStep n) (fun a ha => by rw [←iterate_succ_apply];exact test _ (by omega))
      simp [drops,q,v]
  rw [bj]
  exact sparse_of_request (fuel:=Nat.size) hr (t:=j) (by decide)
    (by change (154+144*j)%144=10;omega) (safe _ _ alive)

#print axioms bridge
#print axioms preserve
#print axioms support
end CollatzConjecture.SparseGate881
