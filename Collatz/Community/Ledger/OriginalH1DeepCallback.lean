import Collatz.Community.Ledger.OriginalH1DeepData
import Collatz.Community.Ledger.OriginalH1DeepGraph
import Collatz.Community.Ledger.OriginalH1DeepPhysical
import Collatz.Community.Ledger.OriginalH1WideShield
import Collatz.Community.Ledger.Row314CrossedFloorBatchCriterion
import Collatz.Community.Ledger.Row314CostedPointed
namespace CollatzConjecture.OriginalH1DeepCallback
open OriginalH1WideData (bad target)
open OriginalH1DeepPhysical (On Keep)
open Row314GraphModularAvoid (In Safe)
open Row314CommonRank (parent)
open ThreeHeightSixGateCertificates (value)
open Row314CompFiveLocate (pick pick_spec)
set_option maxRecDepth 40000
set_option maxHeartbeats 20000000
theorem node_owner {i u c : ℕ} {cl : Row314EnvelopePaths.Claim}
    (hd : Row314CompFiveData.header i=some cl) (used : Row314CompFiveGraph.Used i u c)
    (locked : In target c) : On (value cl.form u) := by
  classical
  have checks : ∀ i n, Row314CompFiveGraph.book.get i=some n →
      Row314GraphModularAvoid.node Row314CompFiveData.header target bad i n=true := by
    exact OriginalH1DeepGraph.audit
  by_cases has : ∃ r∈bad i, In r u
  · obtain ⟨r,mem,phase⟩:=has
    exact OriginalH1DeepPhysical.physical hd mem phase
  · have safe : Safe bad i u := fun r mem phase=>has ⟨r,mem,phase⟩
    exact False.elim (Row314GraphModularAvoid.safe checks used safe locked)
theorem terminal_owner {h c : ℕ} (five : h%8=7)
    (terminal : Row314CostedPointed.terminal h c) (locked : In target c) : On (parent h) := by
  obtain ⟨q,sel,hd,physical,_⟩:=pick_spec (h/8)
  obtain ⟨z,selected,used,_⟩:=terminal
  rw [sel] at selected
  cases selected
  have hit:=node_owner hd used locked
  rw [physical] at hit
  have ph : parent h=2098+2304*(h/8) := by unfold parent; omega
  rwa [ph]
theorem unmarked {s : ℕ} {fee : ℕ→ℕ} {F extra : ℕ→Prop} {b : ℕ}
    (locked : In target b) : ¬Row314CostedPointed.Discounted s fee F Keep extra b := by
  rintro ⟨_,h,_,res,five,terminal,_⟩
  have on:=terminal_owner five terminal locked
  have addr : (parent h)%2304=2098 := by unfold parent; omega
  rcases res.1 with ⟨even,_⟩|⟨_,keep⟩
  · omega
  · exact OriginalH1DeepPhysical.not_keep addr on keep
theorem old_source {s : ℕ} {fee : ℕ→ℕ} {F extra : ℕ→Prop} {h : ℕ}
    (callback : Row314CostlyTerminalLift.Callback (Row314CostedPointed.Residual s fee F Keep extra)
      (Row314CostedPointed.Discounted s fee F Keep extra) h) (locked : In target (parent h)) :
    F (parent h) := by
  rcases callback with ⟨left,own⟩|mark
  · rcases left.1 with ⟨_,shield⟩|⟨five,_⟩
    · exact shield
    · have a:=own.1
      unfold parent at a
      omega
  · exact False.elim (unmarked locked mark)

open private Callback from Collatz.Community.Ledger.Row314CrossedFloorBatchCriterion
theorem needs_shield {h q : ℕ} (cb : Callback h) (row : parent h=82+576*q)
    (power : 2^17 ∣ 37+243*q) : Row314TwoFamilyIndependentFootprints.Shield (parent h) :=by
  apply old_source cb
  rw [row];exact (OriginalH1WideData.address q).mp power
theorem geometry {h q : ℕ} (cb : Callback h) (row : parent h=82+576*q)
    (power : 2^17 ∣ 37+243*q) : OriginalH1WideShieldTable.shape (parent h) :=
  OriginalH1WideShield.shield (needs_shield cb row power) (by rw [row];exact (OriginalH1WideData.address q).mp power)
theorem exclude {h q : ℕ} (row : parent h=82+576*q) (power : 2^20 ∣ 37+243*q) : ¬Callback h :=by
  intro cb
  have wide : 2^17 ∣ 37+243*q :=(pow_dvd_pow 2 (by decide : 17≤20)).trans power
  have unique:=geometry cb row wide
  have narrow:=(OriginalH1DeepData.address q).mp power
  rw [row] at unique
  change (82+576*q)%69331597085638656=68078103705866386 at unique
  change (82+576*q)%603979776=509530258%603979776 at narrow
  have modn := congrArg (fun x : ℕ=>x%603979776) unique
  rw [Nat.mod_mod_of_dvd _ (by decide +kernel : 603979776 ∣ 69331597085638656),narrow] at modn
  norm_num at modn
#print axioms geometry
#print axioms needs_shield
#print axioms unmarked
#print axioms exclude
end CollatzConjecture.OriginalH1DeepCallback
