import Collatz.Community.Ledger.PadePrimeFreeMemoShard0
import Collatz.Community.Ledger.PadePrimeFreeMemoShard1
import Collatz.Community.Ledger.PadePrimeFreeMemoShard2
import Collatz.Community.Ledger.PadePrimeFreeMemoShard3
import Collatz.Community.Ledger.PadePrimeFreeMemoTailA
import Collatz.Community.Ledger.PadePrimeFreeMemoTailB

set_option Elab.async true

/-! Component: PrimeFreeLeafSemantics (own proof; upstream credit retained above). -/

/-! Semantic augmentation of the existing owner's closed-box DAG decoder.
A proof-backed memo is accepted only when its exact box matches the current
leaf. Both closed children are checked at every branch. No tree, interval,
prime, or actual-run statement is assumed by the final instantiated checker.
-/
namespace CollatzConjecture.PrimeFreeLeafSemantics
open PadeBoxCoverage PrimeFreeLeafData PadeInterval PadeCornerEvaluation
set_option maxHeartbeats 2000000
set_option maxRecDepth 100000

def refBox (r : WitnessRef) : Box :=
  fun i=>((atPath r.root r.path i).lo,(atPath r.root r.path i).hi)
def defaultRef : WitnessRef := ⟨0,[],false,0⟩
def memoCheck (refs : List WitnessRef) (B : Box) (rule : ℕ) : Bool :=
  let k := (rule-20)/6
  let r := refs.getD k defaultRef
  decide (k < refs.length) &&
    (decide ((rule-20)%6 = if r.place then 1 else 0) &&
      (List.finRange 6).all (fun i=>decide (B i = refBox r i)))

theorem memo_sound {refs : List WitnessRef} (hall : refs.all checkRef = true)
    {B : Box} {rule : ℕ} (hm : memoCheck refs B rule = true)
    {x : Point} (hx : Mem B x) :
    ∃ r ∈ refs, PadeForwardCorners.ValidWitness (Real.log 3/Real.log 2) r.place 250
      ((rowAt r.place r.index).d/(2:ℚ)^40)
      ((rowAt r.place r.index).p/(2:ℚ)^40)
      ((rowAt r.place r.index).q/(2:ℚ)^40) x := by
  simp only [memoCheck,Bool.and_eq_true,decide_eq_true_eq] at hm
  let r := refs.getD ((rule-20)/6) defaultRef
  have hr : r ∈ refs := by
    dsimp [r]
    rw [List.getD_eq_getElem _ _ hm.1]
    exact List.getElem_mem _
  have he : ∀ i : Fin 6,B i = refBox r i := by
    intro i
    exact of_decide_eq_true (List.all_eq_true.mp hm.2.2 i (by simp))
  have hc := List.all_eq_true.mp hall r hr
  refine ⟨r,hr,?_⟩
  have hbox : PadeForwardCorners.InBox
      (fun i=>((atPath r.root r.path i).lo:ℝ))
      (fun i=>((atPath r.root r.path i).hi:ℝ)) x := by
    intro i
    have hxi := hx i
    rw [he i] at hxi
    exact hxi
  have hv := PadeForwardRanges.checkBoxWitness_sound
    (lo:=fun i=>(atPath r.root r.path i).lo)
    (hi:=fun i=>(atPath r.root r.path i).hi) (x:=x)
    (place:=r.place) (nstar:=250)
    (D:=(rowAt r.place r.index).d/(2:ℚ)^40)
    (P:=(rowAt r.place r.index).p/(2:ℚ)^40)
    (Q:=(rowAt r.place r.index).q/(2:ℚ)^40) hbox hc
  simpa only [Rat.cast_div,Rat.cast_pow,Rat.cast_natCast,Rat.cast_ofNat] using hv

def retainedCheck (B : Box) (bound : ℚ) : Bool :=
  checkUpper thetaRange (fun i=>⟨(B i).1,(B i).2⟩) (forwardExpr 2) bound

def leafCheck (refs : List WitnessRef) (B : Box) (bound : ℚ) (rule : ℕ) : Bool :=
  if rule=0 then retainedCheck B bound else if 20≤rule then memoCheck refs B rule else false

def semanticDAG (nodes : NodeTable) (refs : List WitnessRef) : ℕ → ℕ → Box → ℚ → Bool
  | 0,_,_,_ => false
  | fuel+1,index,B,bound =>
      match nodes index with
      | none => false
      | some (rule,l,r) =>
        if h : 10≤rule ∧ rule<16 then
          let i : Fin 6 := ⟨rule-10,by omega⟩
          semanticDAG nodes refs fuel l (firstHalf B i) bound &&
            semanticDAG nodes refs fuel r (secondHalf B i) bound
        else leafCheck refs B bound rule

/-- All real points of the complete CLOSED root box inherit the retained
bound when actual arithmetic forbids each checked Padé memo witness. -/
theorem semanticDAG_sound {nodes : NodeTable} {refs : List WitnessRef}
    (hall : refs.all checkRef = true) {fuel index : ℕ} {B : Box} {bound : ℚ}
    (h : semanticDAG nodes refs fuel index B bound = true)
    {x : Point} (hx : Mem B x)
    (hforbid : ∀ r ∈ refs, ¬PadeForwardCorners.ValidWitness (Real.log 3/Real.log 2) r.place 250
      ((rowAt r.place r.index).d/(2:ℚ)^40)
      ((rowAt r.place r.index).p/(2:ℚ)^40)
      ((rowAt r.place r.index).q/(2:ℚ)^40) x) :
    PadeForwardCorners.forward (Real.log 3/Real.log 2) x 2 ≤ (bound:ℝ) := by
  induction fuel generalizing index B with
  | zero => simp [semanticDAG] at h
  | succ fuel ih =>
      unfold semanticDAG at h
      cases hn : nodes index with
      | none => simp [hn] at h
      | some node =>
        obtain ⟨rule,l,r⟩ := node
        rw [hn] at h
        dsimp only at h
        by_cases hs : 10≤rule ∧ rule<16
        · rw [dite_eq_left hs] at h
          obtain ⟨hl,hr⟩ := Bool.and_eq_true_iff.mp h
          rcases mem_first_or_second B ⟨rule-10,by omega⟩ x hx with hx | hx
          · exact ih hl hx
          · exact ih hr hx
        · rw [dite_eq_right hs] at h
          unfold leafCheck at h
          by_cases h0 : rule=0
          · rw [ite_eq_left h0] at h
            exact retained_sound hx h
          · rw [ite_eq_right h0] at h
            by_cases hp : 20≤rule
            · rw [ite_eq_left hp] at h
              obtain ⟨r,hr,hv⟩ := memo_sound hall h hx
              exact False.elim (hforbid r hr hv)
            · simp [hp] at h

#print axioms memo_sound
#print axioms semanticDAG_sound
end CollatzConjecture.PrimeFreeLeafSemantics


/-! Component: PrimeFreeLeafWitnesses (own proof; upstream credit retained above). -/
namespace CollatzConjecture.PrimeFreeLeafWitnesses
open PrimeFreeLeafData
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def refs : List WitnessRef := Batch0.entries ++ Batch1.entries ++ Batch2.entries ++ Batch3.entries ++ Batch4.entries ++ Batch5.entries ++ Batch6.entries ++ Batch7.entries ++ Batch8.entries ++ Batch9.entries ++ Batch10.entries ++ Batch11.entries ++ Batch12.entries ++ Batch13.entries ++ Batch14.entries ++ Batch15.entries
theorem all_checked : refs.all checkRef = true := by
  simp only [refs,List.all_append,Batch0.checked,Batch1.checked,Batch2.checked,Batch3.checked,Batch4.checked,Batch5.checked,Batch6.checked,Batch7.checked,Batch8.checked,Batch9.checked,Batch10.checked,Batch11.checked,Batch12.checked,Batch13.checked,Batch14.checked,Batch15.checked,Bool.true_and]
def validRef (r : WitnessRef) : Bool := decide (r.root < 841 ∧ r.index < if r.place then 6 else 1)
theorem all_valid : refs.all validRef = true := by decide +kernel
#print axioms all_checked
end CollatzConjecture.PrimeFreeLeafWitnesses
