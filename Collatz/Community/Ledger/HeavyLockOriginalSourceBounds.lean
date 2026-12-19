import Collatz.Community.Ledger.HeavyLockDeepCallback
import Collatz.Community.Ledger.HeavyLockShieldExhaustive
import Collatz.Community.Ledger.HeavyLockOneFloorFilter
import Collatz.Community.Ledger.Row314CrossedFloorBatchCriterion
namespace CollatzConjecture.HeavyLockOriginalSourceBounds
open Row314CommonRank (parent Below Guard)
open ThreeLowPairRank (Q)
open Row314TwoFamilyIndependentFootprints (Shield)
open private Callback from Collatz.Community.Ledger.Row314CrossedFloorBatchCriterion
set_option maxHeartbeats 4000000
noncomputable abbrev old := Row314CrossedFloorBatchCriterion.weight
def Bounds (b : ℕ) : Prop :=
  b%576=82 ∧ ¬131072∣112+729*(b/576) ∧
  (33554432∣940+6561*(b/576) → ∃ t, b/576=44144616916+66119763456*t)
private theorem affine_address (a s n q r : ℕ) (pos : 0<n) (unit : n.gcd s=1) (small : r < n)
    (given : n∣a+s*q) (sample : n∣a+s*r) :
    (82+576*q)%(576*n)=(82+576*r)%(576*n) := by
  have h : Nat.ModEq n (a+s*q) (a+s*r) :=
    (Nat.mod_eq_zero_of_dvd given).trans (Nat.mod_eq_zero_of_dvd sample).symm
  have cancel:=(h.add_left_cancel' a).cancel_left_div_gcd pos
  rw [unit,Nat.div_one] at cancel
  have rmod : q%n=r := by change q%n=r%n at cancel; rwa [Nat.mod_eq_of_lt small] at cancel
  have eqn : q=r+n*(q/n) := by rw [←rmod];exact (Nat.mod_add_div ..).symm
  calc (82+576*q)%(576*n) = (82+576*r+(576*n)*(q/n))%(576*n) := by
          apply congrArg (fun x=>x%(576*n))
          calc 82+576*q = 82+576*(r+n*(q/n)) := congrArg (fun x=>82+576*x) eqn
               _ = _ := by ring
       _ = _ := by simp [Nat.add_mod]
private theorem strong {s : Bool} {q : ℕ}
    (h : (if s then 33554432 else 131072) ∣ HeavyLockDeepCallback.depth s q) :
    HeavyLockShieldTable.Locked s (82+576*q) := by
  cases s
  · exact affine_address 112 729 131072 q 74256 (by decide) (by decide) (by decide) h (by decide)
  · exact affine_address 940 6561 33554432 q 26338260 (by decide) (by decide) (by decide) h (by decide)
private theorem side {s : Bool} {q h : ℕ} (row : parent h=82+576*q) (cb : Callback h)
    (high : (if s then 33554432 else 131072) ∣ HeavyLockDeepCallback.depth s q) :
    HeavyLockShieldTable.result s (parent h) := by
  have low : 65536∣HeavyLockDeepCallback.depth s q := by
    obtain ⟨z,k⟩:=high
    cases s <;> simp only [Bool.false_eq_true,ite_false,ite_true] at k <;> omega
  have locked:=HeavyLockDeepCallback.deep low
  rw [←row] at locked
  have shield : Shield (parent h) := HeavyLockDeepCallback.old_source cb locked
  have tight:=strong high
  rw [←row] at tight
  exact HeavyLockShieldCatalog.shield shield tight
theorem geometry {h : ℕ} (cb : Callback h) : Bounds (parent h) := by
  have own:=(Row314CostedPointed.only_height_one cb).1
  let b:=parent h
  have row : parent h=82+576*(b/576) := by dsimp [b];omega
  refine ⟨own,?_,?_⟩
  · intro high
    have bad:=side (s:=false) row cb high
    exact Bool.noConfusion bad.1
  · intro high
    have ok:=(side (s:=true) row cb high).2
    change (parent h)%(576*66119763456)=82+576*44144616916 at ok
    let x:=parent h
    let k:=x/(576*66119763456)
    have hx : x=(82+576*44144616916)+(576*66119763456)*k := by
      rw [←ok]
      exact (Nat.mod_add_div ..).symm
    have hs : x=82+576*(44144616916+66119763456*k) := by
      calc x = (82+576*44144616916)+(576*66119763456)*k := hx
           _ = _ := by ring
    refine ⟨k,?_⟩
    change x/576=44144616916+66119763456*k
    calc x/576=(82+576*(44144616916+66119763456*k))/576 := congrArg (fun v=>v/576) hs
         _ = _ := by rw [Nat.add_mul_div_left _ _ (by decide)]; exact Nat.zero_add _
def Remaining (P : ℕ→Prop) : Prop :=
  ∀ h, Guard h → Callback h → Bounds (parent h) → HeavyLockOneFloorFilter.covered (parent h)=false →
    ¬Row314PaidCrossed.PaidCrossed old h → ¬Row314BatchSeedCriterion.Covered h →
    Below old P (parent h) → Q P (parent h)
theorem remaining_iff {P : ℕ→Prop} : Row314CrossedFloorBatchCriterion.Remaining P ↔ Remaining P := by
  constructor
  · intro all h guard cb _ _ unpaid seed below
    exact all h guard cb unpaid seed below
  · intro rest h guard cb unpaid seed below
    exact rest h guard cb (geometry cb) (HeavyLockOneFloorFilter.outside unpaid) unpaid seed below
theorem open_steps : (NoNontrivialCycle ∧ NoDivergentOrbit) ↔ Remaining ReachesOne :=
  Row314CrossedFloorBatchCriterion.open_steps_iff.trans remaining_iff
#print axioms geometry
#print axioms open_steps
end CollatzConjecture.HeavyLockOriginalSourceBounds
