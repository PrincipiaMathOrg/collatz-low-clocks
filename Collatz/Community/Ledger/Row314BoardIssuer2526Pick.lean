import Collatz.Community.Ledger.Row314CompFiveLocate
import Collatz.Community.Ledger.Row314CompFiveGraph
import Mathlib.Tactic

namespace CollatzConjecture.Row314BoardIssuer2526Pick
open Row314CompFiveLocate
open Row314CompFiveSelector
open Row314EnvelopeLocate (Contact locate)
open Row314EnvelopePaths (Claim)
open private parameter from Collatz.Community.Ledger.Row314EnvelopeLocate
open private offset stride from Collatz.Community.Ledger.Row224HeightThreeDAG
open private tree46 prior46 from Collatz.Community.Ledger.Row314CompFiveSelectorChapter1
open private choices46 from Collatz.Community.Ledger.Row314CompFiveLocateChapter1
open private tree25 tree12 prior25 prior12 from Collatz.Community.Ledger.Row314CompFiveSelectorChapter0
open private choices25 choices12 from Collatz.Community.Ledger.Row314CompFiveLocateChapter0

set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

/-- Follow the indicated parity branch before reducing its descendant tree. -/
private theorem left2 {header prior early l r n u} (h : u%2=0) :
    locate header prior early (.two l r) n u =
    locate header prior early l (Row314EnvelopeFootprintCover.sub n 0 2) (u/2) := by
  simp [locate,h]
private theorem right2 {header prior early l r n u} (h : u%2=1) :
    locate header prior early (.two l r) n u =
    locate header prior early r (Row314EnvelopeFootprintCover.sub n 1 2) (u/2) := by
  simp [locate,h]
private theorem left3 {header prior early l m r n u} (h : u%3=0) :
    locate header prior early (.three l m r) n u =
    locate header prior early l (Row314EnvelopeFootprintCover.sub n 0 3) (u/3) := by
  simp [locate,h]
private theorem middle3 {header prior early l m r n u} (h : u%3=1) :
    locate header prior early (.three l m r) n u =
    locate header prior early m (Row314EnvelopeFootprintCover.sub n 1 3) (u/3) := by
  simp [locate,h]
private theorem right3 {header prior early l m r n u} (h : u%3=2) :
    locate header prior early (.three l m r) n u =
    locate header prior early r (Row314EnvelopeFootprintCover.sub n 2 3) (u/3) := by
  simp [locate,h]

private theorem first (s : ℕ) : take46 (10063741+15925248*s) =
    take25 (1118193+1769472*s) := by
  unfold take46
  erw [middle3 (u:=(10063741+15925248*s)) (by omega)]
  erw [middle3 (u:=(10063741+15925248*s)/3) (by omega)]
  change take25 (0+1*((10063741+15925248*s)/3/3)) = _
  congr 1
  omega

private theorem second (s : ℕ) : take25 (1118193+1769472*s) =
    take12 (124243+196608*s) := by
  unfold take25
  erw [left3 (u:=(1118193+1769472*s)) (by omega)]
  erw [right3 (u:=(1118193+1769472*s)/3) (by omega)]
  change take12 (0+1*((1118193+1769472*s)/3/3)) = _
  congr 1
  omega

def actual : Claim := (Row314CompFiveData.header 2526).getD root12

private theorem third (s : ℕ) :
    take12 (124243+196608*s) = some ⟨2526,actual,2588+4096*s⟩ := by
  unfold take12
  erw [right2 (u:=(124243+196608*s)) (by omega)]
  erw [left3 (u:=(124243+196608*s)/2) (by omega)]
  erw [right2 (u:=(124243+196608*s)/2/3) (by omega)]
  erw [right2 (u:=(124243+196608*s)/2/3/2) (by omega)]
  erw [left2 (u:=(124243+196608*s)/2/3/2/2) (by omega)]
  change some (⟨2526,actual,0+1*((124243+196608*s)/2/3/2/2/2)⟩ : Contact) = _
  congr 2
  omega

theorem selected (s : ℕ) : pick ((80509935+127401984*s)/8) =
    some ⟨2526,actual,2588+4096*s⟩ := by
  have a : (80509935+127401984*s)/8 = 10063741+15925248*s := by omega
  rw [a,pick,first,second,third]

private def primitiveSlot : Bool :=
  match Row314CompFiveGraph.book.get 2526 with
  | none => false
  | some n => match n.edges[8]? with
    | none => false
    | some e => decide (e.prior=none ∧ e.gate.form=⟨305365544722,743008370688⟩)

theorem physical (s : ℕ) : Row314CompFiveGraph.Used 2526 (2588+4096*s)
    (1923211028885266+3043362286338048*s) := by
  have pass : primitiveSlot=true := by decide +kernel
  cases hit : Row314CompFiveGraph.book.get 2526 with
  | none => simp [primitiveSlot,hit] at pass
  | some n =>
    cases slot : n.edges[8]? with
    | none => simp [primitiveSlot,hit,slot] at pass
    | some e =>
      have yes : e.prior=none ∧ e.gate.form=⟨305365544722,743008370688⟩ := by
        simpa [primitiveSlot,hit,slot] using pass
      have used := Row314AffineTerminals.Terminal.primitive (u:=2588+4096*s)
        (header:=Row314CompFiveData.header) hit (List.mem_of_getElem? slot) yes.1
      rw [yes.2] at used
      convert used using 1
      change _ = 305365544722+743008370688*(2588+4096*s)
      omega

#print axioms selected
#print axioms physical
end CollatzConjecture.Row314BoardIssuer2526Pick
