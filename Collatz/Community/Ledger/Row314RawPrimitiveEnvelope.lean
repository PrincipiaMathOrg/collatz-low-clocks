import Collatz.Community.Ledger.Row314GraphModularAvoid
import Collatz.Community.Ledger.Row314BatchQuarterTransport

namespace CollatzConjecture.Row314RawPrimitiveEnvelope

open Row314EnvelopeFootprint (primitiveForm primitiveForms FormMem)
open Row314CompFiveGraph (book Used)
open Row314CompFiveData (header header_bound)
open Row314GraphModularAvoid (Ray In disjoint disjoint_sound)
open Row314BatchPointed (Discounted weight)
open Row314CommonRank (Below Paid parent)
open ThreeHeightSixGateCertificates (Form value)
open private Matches from Collatz.Community.Ledger.Row314EnvelopeFootprintBatch

/-- The primitive forms from all nodes of the public companion-five graph. -/
def forms : List Form :=
  (List.range 4865).flatMap fun i =>
    match book.get i with
    | none => []
    | some n => primitiveForms n.edges

/-- Congruence membership in the raw primitive envelope. -/
def possible (c : ℕ) : Bool :=
  forms.any fun f => decide (In (f.constant,f.slope) c)

/-- Congruence separation from the full raw primitive envelope. -/
def separated (r : Ray) : Bool :=
  forms.all fun f => disjoint f.constant f.slope r

theorem terminal_form {i u c : ℕ} (used : Used i u c) : FormMem forms c := by
  induction used with
  | primitive hit mem bare =>
    rename_i j v n e
    have valid := (book.valid j n hit).1
    have bounded : j < 4865 := by
      cases tag : header j with
      | none => simp [Matches,tag] at valid
      | some d => exact header_bound tag
    have leaf : e.gate.form ∈ primitiveForms n.edges :=
      List.mem_filterMap.mpr ⟨e,mem,by simp [primitiveForm,bare]⟩
    refine ⟨e.gate.form, ?_, v, rfl⟩
    apply List.mem_flatMap.mpr
    exact ⟨j,List.mem_range.mpr bounded,by simpa only [hit] using leaf⟩
  | via _ _ _ _ _ _ _ ih => exact ih

theorem terminal_possible {i u c : ℕ} (used : Used i u c) : possible c = true := by
  obtain ⟨f,mem,v,rfl⟩ := terminal_form used
  apply List.any_eq_true.mpr
  refine ⟨f,mem,decide_eq_true ?_⟩
  change (f.constant+f.slope*v)%f.slope = f.constant%f.slope
  exact Nat.add_mul_mod_self_left _ _ _

private theorem discounted_form {c : ℕ} (marked : Discounted c) : FormMem forms c := by
  obtain ⟨_,_,_,_,_,⟨_,_,used,_⟩,_⟩ := marked
  exact terminal_form used

theorem discounted_possible {c : ℕ} (marked : Discounted c) : possible c = true := by
  obtain ⟨_,_,_,_,_,⟨_,_,used,_⟩,_⟩ := marked
  exact terminal_possible used

theorem unmarked_of_impossible {c : ℕ} (miss : possible c = false) : ¬ Discounted c := by
  intro marked
  exact Bool.noConfusion (miss.symm.trans (discounted_possible marked))

theorem unmarked_of_separated {r : Ray} (ok : separated r = true)
    {c : ℕ} (hit : In r c) : ¬ Discounted c := by
  intro marked
  obtain ⟨f,mem,v,rfl⟩ := discounted_form marked
  exact disjoint_sound (List.all_eq_true.mp ok f mem) v hit

theorem stock_below {r : Ray} (ok : separated r = true) {P : ℕ → Prop} {b : ℕ}
    (hit : In r b) (below : Below weight P b) :
    Below Row314BatchQuarterTransport.stock P b :=
  Row314BatchQuarterTransport.stock_below (unmarked_of_separated ok hit) below

theorem stock_paid {r : Ray} (ok : separated r = true) {h : ℕ}
    (hit : In r (parent h)) (paid : Paid Row314BatchQuarterTransport.stock h) :
    Paid weight h :=
  Row314BatchQuarterTransport.stock_paid (unmarked_of_separated ok hit) paid

#print axioms discounted_possible
#print axioms unmarked_of_separated
#print axioms stock_paid

end CollatzConjecture.Row314RawPrimitiveEnvelope
