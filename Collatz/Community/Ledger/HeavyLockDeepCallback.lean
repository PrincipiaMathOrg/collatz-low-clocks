import Collatz.Community.Ledger.HeavyLockRawLowerGraph
import Collatz.Community.Ledger.HeavyLockRawUpperGraph
import Collatz.Community.Ledger.HeavyLockRawOwnerClearance
import Collatz.Community.Ledger.Row314CostedPointed
namespace CollatzConjecture.HeavyLockDeepCallback
open HeavyLockRawGraphData (bad table target)
open HeavyLockRawPhysical (On Keep)
open Row314GraphModularAvoid (In Safe)
open Row314CommonRank (parent)
open ThreeHeightSixGateCertificates (value)
open Row314CompFiveLocate (pick pick_spec)
set_option maxRecDepth 40000
set_option maxHeartbeats 20000000
theorem node_owner {side : Bool} {i u c : ℕ} {cl : Row314EnvelopePaths.Claim}
    (hd : Row314CompFiveData.header i=some cl) (used : Row314CompFiveGraph.Used i u c)
    (locked : In (target side) c) : On (value cl.form u) := by
  classical
  have checks : ∀ i n, Row314CompFiveGraph.book.get i=some n →
      Row314GraphModularAvoid.node Row314CompFiveData.header (target side) (bad (table side)) i n=true := by
    cases side
    · exact HeavyLockRawLowerGraph.audit
    · exact HeavyLockRawUpperGraph.audit
  by_cases has : ∃ r∈bad (table side) i, In r u
  · obtain ⟨r,mem,phase⟩:=has
    exact HeavyLockRawPhysical.physical hd mem phase
  · have safe : Safe (bad (table side)) i u := fun r mem phase=>has ⟨r,mem,phase⟩
    exact False.elim (Row314GraphModularAvoid.safe checks used safe locked)
theorem terminal_owner {side : Bool} {h c : ℕ} (five : h%8=7)
    (terminal : Row314CostedPointed.terminal h c) (locked : In (target side) c) : On (parent h) := by
  obtain ⟨q,sel,hd,physical,_⟩:=pick_spec (h/8)
  obtain ⟨z,selected,used,_⟩:=terminal
  rw [sel] at selected
  cases selected
  have hit:=node_owner hd used locked
  rw [physical] at hit
  have ph : parent h=2098+2304*(h/8) := by unfold parent; omega
  rwa [ph]
theorem unmarked {side : Bool} {s : ℕ} {fee : ℕ→ℕ} {F extra : ℕ→Prop} {b : ℕ}
    (locked : In (target side) b) : ¬Row314CostedPointed.Discounted s fee F Keep extra b := by
  rintro ⟨_,h,_,res,five,terminal,_⟩
  have on:=terminal_owner five terminal locked
  have addr : (parent h)%2304=2098 := by unfold parent; omega
  rcases res.1 with ⟨even,_⟩|⟨_,keep⟩
  · omega
  · exact HeavyLockRawPhysical.not_keep addr on keep
theorem old_source {side : Bool} {s : ℕ} {fee : ℕ→ℕ} {F extra : ℕ→Prop} {h : ℕ}
    (callback : Row314CostlyTerminalLift.Callback (Row314CostedPointed.Residual s fee F Keep extra)
      (Row314CostedPointed.Discounted s fee F Keep extra) h) (locked : In (target side) (parent h)) :
    F (parent h) := by
  rcases callback with ⟨left,own⟩|mark
  · rcases left.1 with ⟨_,shield⟩|⟨five,_⟩
    · exact shield
    · have a:=own.1
      unfold parent at a
      omega
  · exact False.elim (unmarked locked mark)
def depth (side : Bool) (q : ℕ) : ℕ := if side then 940+6561*q else 112+729*q
theorem deep {side : Bool} {q : ℕ} (h : 65536 ∣ depth side q) :
    In (target side) (82+576*q) := by
  obtain ⟨k,h⟩:=h
  cases side
  · change 112+729*q=65536*k at h
    change (82+576*q)%37748736=5022802
    omega
  · change 940+6561*q=65536*k at h
    change (82+576*q)%37748736=33594706
    omega
#print axioms node_owner
#print axioms terminal_owner
#print axioms unmarked
#print axioms old_source
#print axioms deep
end CollatzConjecture.HeavyLockDeepCallback
