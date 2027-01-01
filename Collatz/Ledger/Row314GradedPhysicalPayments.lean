import Collatz.Ledger.Row314GradedTerminalAudit
import Collatz.Ledger.Row314NestedPhysicalPayments

namespace CollatzConjecture.Row314GradedPhysicalPayments
open ThreeHeightSixGateCertificates (Form Gate value Avoids)
open Row314FootRank (Foot CompanionBook)
open Row314EnvelopePaths (Claim)
open Row314CommonRank (Below Guard parent)
open Row314NestedSiblingRule (Base Mark price)
open Row314CompFiveGraph (Used)
open Row314OwnTwoLift (OwnOne)
open Row314NestedPhysicalPayments (off_foot)
open Row314GradedTerminalAudit (bounds_safe partner_safe caller donor)
open ThreeLowPairRank (Q)
open AffineHelperChain (Chain)
open private Extra Callback from Collatz.Community.Ledger.Row314CrossedFloorBatchCriterion
open private invariant from Collatz.Community.Ledger.ThreeRow303Closed
open private avoids_at from Collatz.Community.Ledger.ThreeHeightSixGateCertificates
set_option maxRecDepth 90000
set_option maxHeartbeats 160000000
set_option exponentiation.threshold 4096

def Linked (extra : ℕ → Prop) (c : ℕ) : Prop :=
  ∃ h i d z, Guard h ∧ Base extra h ∧ h%8=7 ∧
    Row314CompFiveLocate.pick (h/8)=some ⟨i,d,z⟩ ∧ Used i z c

/-- On the entire complement of the old Foot catalogue, only the genuine
owner and its terminal matter. Admission, budget and stock cost follow. -/
theorem mark_iff_linked {extra : ℕ → Prop} (inc : ∀ h, Row314BatchPointed.Extra h → extra h)
    {c : ℕ} (off : ¬Foot c) : Mark extra c ↔ Linked extra c := by
  constructor
  · rintro ⟨_,h,g,r,f,⟨⟨i,d,z⟩,chosen,used,_⟩,_⟩
    exact ⟨h,i,d,z,g,r,f,chosen,used⟩
  · rintro ⟨h,i,d,z,g,r,f,chosen,used⟩
    exact Row314ActualTerminalBounds.mark_used bounds_safe inc g r f chosen used off

/-- A discounted caller pays for any physically smaller circuit of off-Foot
helpers inherited from its actual terminal witness at the same parameter. -/
theorem marked_chain {extra P : ℕ → Prop} (inc : ∀ h, Row314BatchPointed.Extra h → extra h)
    (inv : ∀ n, P n ↔ P (shortcutStep n)) (C : Chain) (valid : C.Valid) (small : C.Small) (t : ℕ)
    (off : ∀ g ∈ C.hops, ¬Foot (value g.form t))
    (paired : ∀ g ∈ C.hops, ∀ {i z}, Used i z (value C.caller t) → Used i z (value g.form t))
    (marked : Mark extra (value C.caller t))
    (below : Below (price extra) P (value C.caller t)) : Q P (value C.caller t) := by
  classical
  have callerPrice : price extra (value C.caller t)=value C.caller t :=
    Row314CostlyTerminalLift.at_discount marked
  obtain ⟨_,h,guard,res,five,⟨⟨i,d,z⟩,sel,used,_⟩,_⟩ := marked
  apply C.pay inv valid t _ below
  intro g mem
  obtain ⟨pos,lt,mod⟩ := C.small_values small t g mem
  have mark := (mark_iff_linked inc (off g mem)).mpr
    ⟨h,i,d,z,guard,res,five,sel,paired g mem used⟩
  have unit : price extra (value g.form t)=value g.form t := Row314CostlyTerminalLift.at_discount mark
  exact ⟨pos,mod,(unit.trans_lt lt).trans_eq callerPrice.symm⟩

def clear (g : Gate) : Bool :=
  decide (Avoids caller.constant caller.slope g.form.slope (g.form.constant%g.form.slope)) &&
  decide (Avoids donor.constant donor.slope g.form.slope (g.form.constant%g.form.slope))

theorem registry {gs : List Gate} (book : CompanionBook gs) : gs.all clear=true := by
  cases book <;> decide +kernel

theorem outside (t : ℕ) : ¬Foot (value caller t) ∧ ¬Foot (value donor t) := by
  constructor <;> rintro ⟨gs,book,g,mem,res⟩
  · have test := (Bool.and_eq_true_iff.mp (List.all_eq_true.mp (registry book) g mem)).1
    exact (avoids_at (of_decide_eq_true test) t) res
  · have test := (Bool.and_eq_true_iff.mp (List.all_eq_true.mp (registry book) g mem)).2
    exact (avoids_at (of_decide_eq_true test) t) res

def circuit : Chain := ⟨caller,42,[⟨donor,false,44,44⟩],42⟩

/-- All original owners inherit the one primitive partner. No callback,
discount, selector or source assumptions are required. -/
theorem physical_pay {extra P : ℕ → Prop} (inc : ∀ h, Row314BatchPointed.Extra h → extra h)
    (inv : ∀ n, P n ↔ P (shortcutStep n)) (t : ℕ)
    (below : Below (price extra) P (value caller t)) : Q P (value caller t) := by
  obtain ⟨callerOff,donorOff⟩ := outside t
  have own : OwnOne (value caller t) := by
    change (2250894571263442+9618527719784448*t)%576=82 ∧
      (2250894571263442+9618527719784448*t)%147456≠65170
    omega
  apply off_foot inv own callerOff _ below
  apply marked_chain inc inv circuit (by decide +kernel) (by decide +kernel) t
  · intro g mem
    have e : g=⟨donor,false,44,44⟩ := List.mem_singleton.mp mem
    subst g
    exact donorOff
  · intro g mem i z used
    have e : g=⟨donor,false,44,44⟩ := List.mem_singleton.mp mem
    subst g
    exact Row314PrimitivePartner.follows (by decide) partner_safe used rfl

/-- The original uniform physical threshold for this helper fails on the
entire chart of owner 108. -/
theorem old_threshold_fails (t : ℕ) : value donor t < 2^35*(87346+373248*t) := by
  change 333465862409362+1424967069597696*t < 2^35*(87346+373248*t)
  omega

theorem selected108 (t : ℕ) : Row314CompFiveLocate.pick (199+486*t) =
    some ⟨108,⟨⟨87346,373248⟩,56358711168229⟩,1+3*t⟩ := by
  apply Row314UniqueSelectedOwner.pick_exact (f:=⟨460594,1119744⟩) (z:=t)
    (by decide +kernel) (by rfl) (by decide)
  · change 87346+373248*(1+3*t)=2098+2304*(199+486*t)
    omega
  · change 460594+1119744*t=87346+373248*(1+3*t)
    omega

theorem outside_prior (t : ℕ) : ¬Row314NestedPhysicalFamilies.Whole (value caller t) := by
  rintro (⟨s,eq⟩ | ⟨s,eq⟩)
  · change 2250894571263442+9618527719784448*t=460135862761352914+547187354725515264*s at eq
    omega
  · change 2250894571263442+9618527719784448*t=194437884514605082346386+306354878664883681886208*s at eq
    omega

def Remaining (P : ℕ → Prop) : Prop :=
  ∀ h, Guard h → Callback h → ¬Row314PaidCrossed.PaidCrossed Row314CrossedFloorBatchCriterion.weight h →
    ¬Row314BatchSeedCriterion.Covered h → ¬Row314NestedPhysicalFamilies.Whole (parent h) →
    (¬∃ t, parent h=value caller t) → Below Row314CrossedFloorBatchCriterion.weight P (parent h) →
    Q P (parent h)

theorem remaining_iff {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) :
    Row314NestedPhysicalFamilies.SuccessorRemaining P ↔ Remaining P := by
  constructor
  · intro prior h gd cb old seed priorCut _ below
    exact prior h gd cb old seed priorCut below
  · intro rest h gd cb old seed priorCut below
    by_cases hit : ∃ t, parent h=value caller t
    · obtain ⟨t,eq⟩ := hit
      rw [eq] at below ⊢
      exact physical_pay (extra:=Extra) (fun _ p => Or.inl p) inv t below
    exact rest h gd cb old seed priorCut hit below

theorem open_steps_iff : (NoNontrivialCycle ∧ NoDivergentOrbit) ↔ Remaining ReachesOne :=
  Row314NestedPhysicalFamilies.successor_open_steps_iff.trans (remaining_iff invariant)

#print axioms mark_iff_linked
#print axioms marked_chain
#print axioms outside
#print axioms physical_pay
#print axioms old_threshold_fails
#print axioms selected108
#print axioms outside_prior
#print axioms open_steps_iff
end CollatzConjecture.Row314GradedPhysicalPayments
