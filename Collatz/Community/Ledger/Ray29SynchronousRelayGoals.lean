import Collatz.Community.Ledger.Ray29SynchronousRelay
import Collatz.Community.Ledger.Row314RayFirstFailureCriteria
import Collatz.Community.Ledger.Row314UnitContacts

namespace CollatzConjecture.Ray29SynchronousRelayGoals

open CollatzSequentialRay (ray29)
open CollatzSameClockFirstHit (run)
open Ray29SynchronousRelay (target whole)
open Row314CriticalOriginal (old L)
open Row314RayFirstFailureCriteria (Goals)

/-- The original invariant can be transported along the relay's orbit. -/
private theorem label (x k : Nat) : ReachesOne x ↔ ReachesOne (run k x) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have step := OneFamilyChainEndToEnd.reachesOne_shortcut_invariant (run k x)
    let z := run k x
    change ReachesOne z ↔ ReachesOne (if Even z then z / 2 else (3*z+1)/2) at step
    change ReachesOne x ↔ ReachesOne (if z % 2 = 0 then z / 2 else (3*z+1)/2)
    simpa only [Nat.even_iff] using ih.trans step

private theorem at_meet {a b h : Nat} (same : run h a=run h b) :
    ReachesOne a ↔ ReachesOne b := by
  rw [label a h, label b h, same]

/-- The two original goals are equivalent to checking only those lower-ray
    indices outside the positive target sheet. -/
theorem goals_iff_outside : Goals ↔
    ∀ t, (∀ n, 0<n → t ≠ target n) → ReachesOne (ray29 t) := by
  rw [Row314RayFirstFailureCriteria.ray29]
  change (∀ t, ReachesOne (ray29 t)) ↔ _
  constructor
  · exact fun all t _ => all t
  · intro outside t
    induction t using Nat.strongRecOn with
    | ind t ih =>
      by_cases onSheet : ∃ n, 0<n ∧ t=target n
      · obtain ⟨n,hn,eq⟩ := onSheet
        obtain ⟨_,_,s,_,earlier,_,same,_,_⟩ := whole n hn
        have smaller := Eq.mpr (congrArg (fun j => s<j) eq) earlier
        have hit := (at_meet same).mpr (ih s smaller)
        exact Eq.mpr (congrArg (fun j => ReachesOne (ray29 j)) eq) hit
      · exact outside t (fun n hn eq => onSheet ⟨n,hn,eq⟩)

/-- The same synchronous donor also costs strictly less than half the
    original rank on this ray. -/
theorem priced_earlier (n : Nat) (hn : 0<n) :
    ∃ s, s<target n ∧ 2*old (ray29 s)<old (ray29 (target n)) ∧
      (ReachesOne (ray29 (target n)) ↔ ReachesOne (ray29 s)) := by
  obtain ⟨_,_,s,_,earlier,half,same,_,_⟩ := whole n hn
  refine ⟨s,earlier,?_,at_meet same⟩
  have ps : old (ray29 s)=L*ray29 s := Row314UnitContacts.price29 s
  have pt : old (ray29 (target n))=L*ray29 (target n) := Row314UnitContacts.price29 _
  have smaller : 2*ray29 s<ray29 (target n) := by omega
  rw [ps,pt,Nat.mul_left_comm]
  exact Nat.mul_lt_mul_of_pos_left smaller Row314CriticalOriginal.lp

end CollatzConjecture.Ray29SynchronousRelayGoals
