import Collatz.Community.Ledger.OriginalOddTowerFirstContact
import Collatz.Community.Ledger.OriginalSharedTowerInputs

/-! # Reducing every bounded-delay meeting along an odd run to its first levels

For a start below the foot of an odd run, an incoming clock at most d
later than the run clock can be rolled back to an actual meeting in the
first 2d−5 levels. This holds at every height and for arbitrary earlier
trajectories. In particular one can test the original two arms this way.
-/
namespace CollatzConjecture.OriginalOddTowerEntryReduction

open Function
open OriginalSinglePairReduction (upper)
open OriginalRowZeroInheritedCallback (rowSource)
open private raw_line from Collatz.Community.Ledger.OriginalSharedTowerInputs
open private signedFive_adaptive_odd_run from Collatz.Ledger.SignedFiveAdaptive
local notation "T" => shortcutStep
set_option Elab.async false

/-- The earlier meeting retains the exact signed difference of the two
clocks. Natural subtraction in 2d−5 includes the foot when d is small. -/
theorem compress {x y j k d : ℕ} (small : y<x) (height : 2^k∣x+1)
    (lag : j≤k+d) (hit : T^[j] y=T^[k] x) :
    ∃ a ≤ min k (2*d-5), ∃ e≤a+d, e+k=j+a ∧ T^[e] y=T^[a] x := by
  induction k generalizing j with
  | zero => exact ⟨0,by simp,j,lag,by omega,hit⟩
  | succ k ih =>
    by_cases shallow : k+1≤2*d-5
    · exact ⟨k+1,le_min le_rfl shallow,j,lag,rfl,hit⟩
    obtain ⟨u,factor⟩:=height
    have up : 0<u := by
      by_contra! bad
      rw [show u=0 by omega,Nat.mul_zero] at factor
      omega
    have form : x=2^(k+1)*u-1 := by omega
    have top : T^[j] y=3^(k+1)*u-1 := hit.trans (form ▸ signedFive_adaptive_odd_run (k+1) u up)
    have info:=OriginalOddTowerFirstContact.contact (Nat.succ_pos k) up (form ▸ small) top
    have steps:=shortcutOddCount_le j y
    have pos : 0<j := by have :=info.1;omega
    have rollback : T^[j-1] y=T^[k] x := by
      rcases info.2 with earlier|impossible
      · simpa only [Nat.succ_sub_one,←form] using earlier
      · omega
    have prev : 2^k∣x+1 := (pow_dvd_pow 2 (Nat.le_succ k)).trans ⟨u,factor⟩
    obtain ⟨a,cap,e,be,eqn,prior⟩:=ih prev (by omega : j-1≤k+d) rollback
    exact ⟨a,le_min ((le_min_iff.mp cap).1.trans (Nat.le_succ k)) (le_min_iff.mp cap).2,
      e,be,by omega,prior⟩

/-- A complete existential test for bounded-delay meetings along a tower,
with an observation length independent of the tower's height. -/
theorem search_iff {x y K d : ℕ} (small : y<x) (tower : 2^K∣x+1) :
    (∃ k≤K, ∃ j≤k+d,T^[j] y=T^[k] x) ↔
      ∃ a ≤ min K (2*d-5), ∃ e≤a+d,T^[e] y=T^[a] x := by
  constructor
  · rintro ⟨k,hk,j,lag,hit⟩
    obtain ⟨a,cap,e,be,_,earlier⟩:=compress small ((pow_dvd_pow 2 hk).trans tower) lag hit
    exact ⟨a,le_min ((le_min_iff.mp cap).1.trans hk) (le_min_iff.mp cap).2,e,be,earlier⟩
  · rintro ⟨a,cap,e,be,hit⟩
    exact ⟨a,(le_min_iff.mp cap).1,e,be,hit⟩

private theorem foot {B : ℕ} (phase : B%128=106) : 128*(T^[7] (upper B)+1)=729*B+166 := by
  have raw:=raw_line phase
  rw [show 9=7+2 by decide,iterate_add_apply,OriginalRowZeroInheritedCallback.source_upper] at raw
  exact raw

/-- This is a reduction of a literal meeting of the two original arms.
The lower clock e and upper clock 7+a are actual orbit clocks. -/
theorem parent {B k j d : ℕ} (phase : B%128=106) (tower : 2^(7+k)∣729*B+166)
    (lag : j≤k+d) (hit : T^[j] B=T^[7+k] (upper B)) :
    ∃ a ≤ min k (2*d-5), ∃ e≤a+d, e+k=j+a ∧ T^[e] B=T^[7+a] (upper B) := by
  have f:=foot phase
  have small : B<T^[7] (upper B) := by omega
  obtain ⟨v,coef⟩:=tower
  have height : 2^k∣T^[7] (upper B)+1 := by
    refine ⟨v,Nat.eq_of_mul_eq_mul_left (by decide : 0<128) ?_⟩
    rw [f,coef,pow_add,Nat.mul_assoc];rfl
  rw [Nat.add_comm 7 k,iterate_add_apply] at hit
  obtain ⟨a,cap,e,be,eqn,prior⟩:=compress small height lag hit
  exact ⟨a,cap,e,be,eqn,by rwa [Nat.add_comm 7 a,iterate_add_apply]⟩

/-- Separation of the first H clocks rules out a later bounded-delay
meeting anywhere along the odd tower, provided the reduced window fits. -/
theorem excluded {B k j d H : ℕ} (phase : B%128=106) (tower : 2^(7+k)∣729*B+166)
    (lag : j≤k+d) (low : (2*d-5)+d≤H) (high : 7+(2*d-5)≤H)
    (apart : ∀ e≤H,∀ s≤H,T^[e] B≠T^[s] (upper B)) : T^[j] B≠T^[7+k] (upper B) := by
  intro hit
  obtain ⟨a,cap,e,be,_,prior⟩:=parent phase tower lag hit
  have bound:=(le_min_iff.mp cap).2
  exact apart e (by omega) _ (by omega) prior

#print axioms compress
#print axioms search_iff
#print axioms parent
#print axioms excluded
end CollatzConjecture.OriginalOddTowerEntryReduction
