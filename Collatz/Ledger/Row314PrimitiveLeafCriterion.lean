import Collatz.Ledger.Row314GradedPhysicalPayments

namespace CollatzConjecture.Row314PrimitiveLeafCriterion
open ThreeHeightSixGateCertificates (value)
open Row314EnvelopePaths (Edge)
open Row314EnvelopeFootprintBatch (Node)
open Row314FootRank (Foot)
open Row314CompFiveGraph (book Used)
open Row314CommonRank (Guard Below parent)
open Row314OwnTwoLift (OwnOne)
open Row314NestedSiblingRule (price Mark)
open Row314GradedPhysicalPayments (mark_iff_linked)
open ThreeLowPairRank (Q)
open AffineHelperChain (Chain)
open private Extra Callback from Collatz.Community.Ledger.Row314CrossedFloorBatchCriterion
open private invariant from Collatz.Community.Ledger.ThreeRow303Closed
set_option maxRecDepth 50000
set_option maxHeartbeats 12000000
set_option exponentiation.threshold 4096

def Primitive (j v c : ℕ) : Prop :=
  ∃ n e, book.get j=some n ∧ e∈n.edges ∧ e.prior=none ∧ c=value e.gate.form v

/-- A primitive occurrence and a transport for every sibling share the same
reference chain to the actual original caller. -/
theorem leaf {i z c : ℕ} (used : Used i z c) :
    ∃ j v, Primitive j v c ∧ ∀ w, Used j v w → Used i z w := by
  induction used with
  | @primitive i z n e found mem bare =>
    exact ⟨i,z,⟨n,e,found,mem,bare,rfl⟩,fun _ other => other⟩
  | @via i z n e k dst j c found mem ref dep member hdr _ ih =>
    obtain ⟨j',v,primitive,carry⟩ := ih
    exact ⟨j',v,primitive,fun w source => Row314AffineTerminals.Terminal.via
      found mem ref dep member hdr (carry w source)⟩

/-- A circuit for the target using only off-Foot helpers present at this
leaf's own node and parameter. Its certificate is independent of ancestor owners. -/
def LocalCircuit (j v c : ℕ) : Prop :=
  ∃ C : Chain, ∃ t : ℕ, c=value C.caller t ∧ C.Valid ∧ C.Small ∧
    ∀ g ∈ C.hops, ¬Foot (value g.form t) ∧ Used j v (value g.form t)

def Unsupported (c : ℕ) : Prop :=
  ∃ j v, Primitive j v c ∧ ¬LocalCircuit j v c

/-- Every marked point all of whose primitive leaves have a local circuit is
paid from the original caller's induction hypothesis. -/
theorem pay_marked {extra P : ℕ → Prop} (inc : ∀ h, Row314BatchPointed.Extra h → extra h)
    (inv : ∀ n, P n ↔ P (shortcutStep n)) {c : ℕ} (mark : Mark extra c)
    (clear : ¬Unsupported c) (below : Below (price extra) P c) : Q P c := by
  classical
  have callerPrice : price extra c=c := Row314CostlyTerminalLift.at_discount mark
  obtain ⟨_,h,gd,res,five,⟨⟨i,d,z⟩,chosen,used,_⟩,_⟩ := mark
  obtain ⟨j,v,primitive,carry⟩ := leaf used
  have ok : LocalCircuit j v c := by
    by_contra none
    exact clear ⟨j,v,primitive,none⟩
  obtain ⟨C,t,rfl,valid,small,helpers⟩ := ok
  apply C.pay inv valid t _ below
  intro g mem
  obtain ⟨off,branch⟩ := helpers g mem
  have marked := (mark_iff_linked inc off).mpr ⟨h,i,d,z,gd,res,five,chosen,carry _ branch⟩
  have unit : price extra (value g.form t)=value g.form t := Row314CostlyTerminalLift.at_discount marked
  obtain ⟨pos,lower,mod⟩ := C.small_values small t g mem
  exact ⟨pos,mod,(unit.trans_lt lower).trans_eq callerPrice.symm⟩

theorem pay {extra P : ℕ → Prop} (inc : ∀ h, Row314BatchPointed.Extra h → extra h)
    (inv : ∀ n, P n ↔ P (shortcutStep n)) {c : ℕ} (own : OwnOne c)
    (outside : ¬Foot c) (clear : ¬Unsupported c) (below : Below (price extra) P c) : Q P c :=
  Row314NestedPhysicalPayments.off_foot inv own outside (fun m => pay_marked inc inv m clear) below

open Row314GradedTerminalAudit (caller donor partner_safe)
open Row314GradedPhysicalPayments (circuit outside)

theorem family_supported (t : ℕ) : ¬Unsupported (value caller t) := by
  rintro ⟨j,v,⟨n,e,found,mem,bare,hit⟩,missing⟩
  apply missing
  refine ⟨circuit,t,rfl,by decide +kernel,by decide +kernel,?_⟩
  intro g member
  have eq : g=⟨donor,false,44,44⟩ := List.mem_singleton.mp member
  subst g
  exact ⟨(outside t).2,Row314PrimitivePartner.follows (by decide) partner_safe
    (Row314AffineTerminals.Terminal.primitive found mem bare) hit.symm⟩

/-- Outside the old Foot catalogue only primitive leaves without a local
circuit can still be requested. The earlier named physical cuts are retained. -/
def Remaining (P : ℕ → Prop) : Prop :=
  ∀ h, Guard h → Callback h → ¬Row314PaidCrossed.PaidCrossed Row314CrossedFloorBatchCriterion.weight h →
    ¬Row314BatchSeedCriterion.Covered h → ¬Row314NestedPhysicalFamilies.Whole (parent h) →
    (Foot (parent h) ∨ Unsupported (parent h)) →
    Below Row314CrossedFloorBatchCriterion.weight P (parent h) → Q P (parent h)

theorem remaining_iff {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) :
    Row314GradedPhysicalPayments.Remaining P ↔ Remaining P := by
  constructor
  · intro old h gd cb paid seed earlier keep below
    apply old h gd cb paid seed earlier _ below
    rintro ⟨t,hit⟩
    rw [hit] at keep
    exact keep.elim (outside t).1 (family_supported t)
  · intro next h gd cb paid seed earlier _ below
    by_cases keep : Foot (parent h) ∨ Unsupported (parent h)
    · exact next h gd cb paid seed earlier keep below
    exact pay (extra:=Extra) (fun _ p => Or.inl p) inv (Row314CostedPointed.only_height_one cb)
      (fun p => keep (.inl p)) (fun fail => keep (.inr fail)) below

theorem open_steps_iff : (NoNontrivialCycle ∧ NoDivergentOrbit) ↔ Remaining ReachesOne :=
  Row314GradedPhysicalPayments.open_steps_iff.trans (remaining_iff invariant)

#print axioms leaf
#print axioms pay_marked
#print axioms pay
#print axioms family_supported
#print axioms open_steps_iff
end CollatzConjecture.Row314PrimitiveLeafCriterion
