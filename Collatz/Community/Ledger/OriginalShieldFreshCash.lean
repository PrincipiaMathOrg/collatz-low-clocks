import Collatz.Community.Ledger.OriginalShieldCashShape
import Collatz.Community.Ledger.HeavyLockOneFloorFilter
namespace CollatzConjecture.OriginalShieldFreshCash
open HeavyLockShieldWitness (buyer q)
open HeavyLockCommonFloorBook (rows tag tag_at)
open OriginalGapRows (span clock Cash)
open OriginalShieldCashShape (trow)
set_option maxRecDepth 32000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 12000

private theorem no_tags : rows.all (fun r=>decide (tag r≠7985371276))=true := by decide +kernel
private theorem no_phases : HeavyLockFloorBook.plates.all (fun r=>decide (27∣r.modulus ∧ r.phase%27≠0))=true := by decide +kernel

theorem clear {t : ℕ} (ter : 27∣t) : HeavyLockOneFloorFilter.covered (buyer t)=false ∧
    ∀ r∈HeavyLockFloorBook.plates, ¬HeavyLockFloorBook.Hit r t := by
  obtain ⟨s,rfl⟩:=ter
  constructor
  · cases hit : HeavyLockOneFloorFilter.covered (buyer (27*s))
    · rfl
    obtain ⟨r,mem,z,eq⟩:=HeavyLockOneFloorFilter.covered_iff _ |>.mp hit
    have same : q (27*s)=HeavyLockCommonFloorAPI.q r z := by unfold buyer at eq;omega
    have differ:=of_decide_eq_true (List.all_eq_true.mp no_tags r mem)
    have h:=tag_at mem z
    rw [←same] at h
    unfold q at h
    omega
  · intro r mem h
    obtain ⟨div,neq⟩:=of_decide_eq_true (List.all_eq_true.mp no_phases r mem)
    have phase:=congrArg (fun x=>x%27) h.1
    rw [Nat.mod_mod_of_dvd _ div] at phase
    omega
theorem physical (H : ℕ) : ∃ n v u, 0<u ∧ u ≤ span n ∧ ∀ z,
    let t:=trow H v (u+span n*(z+1))
    (∃ k, k%2=1 ∧ 940+6561*q t=2^(H+9)*k) ∧
    Row314TwoFamilyIndependentFootprints.Shield (buyer t) ∧
    HeavyLockOneFloorFilter.covered (buyer t)=false ∧
    (∀ r∈HeavyLockFloorBook.plates, ¬HeavyLockFloorBook.Hit r t) ∧ Cash (clock n) (buyer t) := by
  obtain ⟨n,v,u,up,ub,h⟩:=OriginalShieldCashShape.physical H
  refine ⟨n,v,u,up,ub,fun z=>?_⟩
  obtain ⟨ter,dep,sh,cash⟩:=h z
  obtain ⟨off,old⟩:=clear ter
  exact ⟨dep,sh,off,old,cash⟩
#print axioms clear
#print axioms physical
end CollatzConjecture.OriginalShieldFreshCash
