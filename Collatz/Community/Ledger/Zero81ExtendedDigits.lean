import Collatz.Community.Ledger.Zero81CheckedPurchases
import Collatz.Community.Ledger.Zero81TwoCheapHelpers
namespace CollatzConjecture.Zero81ExtendedDigits
open Zero81HeightThreeCells Zero81ClassBook Zero81RankPurchases TriplingNineStackedThree
open Zero81TwoCheapHelpers (D)
set_option maxHeartbeats 4000000
set_option maxRecDepth 28000
def markedDigits (w : Cell) := (List.range 27).filter (fun j=>decide (C w j%82944=11035))
def fittedDigits (w : Cell) := (List.range 27).filter (fun j=>decide (
  C w j%248832=241435 ∧ D (C w j/248832)<57*B w j ∧
  18874368*(w.dc*27/248832)≤57*(db w*27)))
def accepted (w : Cell) := digits w ++ markedDigits w ++ fittedDigits w

theorem counts :
    (rows.map (fun w=>(markedDigits w).length)).sum=1473 ∧
    (rows.map (fun w=>(fittedDigits w).length)).sum=227 ∧
    (rows.map (fun w=>(accepted w).length)).sum=22445 := by decide +kernel

private theorem classes {w : Cell} (mem : w∈rows) (j n : ℕ) :
    C w (j+27*n)=C w j+248832*((w.dc*27/248832)*n) ∧
    B w (j+27*n)=B w j+(db w*27)*n := by
  have step := of_decide_eq_true (List.all_eq_true.mp period27 w mem)
  constructor
  · rw [←Nat.mul_assoc,Nat.mul_div_cancel' step];unfold C;ring
  · unfold B;ring

theorem useDigit {P : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (w : Cell) (mem : w∈rows)
    (j n : ℕ) (hit : j∈accepted w) (below : TriplingAgreementBelowWith ThreeHeightSixRank.W P (B w (j+27*n))) :
    P (B w (j+27*n))↔P (9*B w (j+27*n)-1) := by
  have ok := List.all_eq_true.mp verified w mem
  obtain ⟨c,b⟩:=classes mem j n
  have modc : C w (j+27*n) ≡ C w j [MOD 248832] := by rw [c];exact Nat.add_mul_mod_self_left ..
  simp only [accepted,List.mem_append] at hit
  rcases hit with (old|m)|f
  · obtain ⟨v,t,yes,e,s⟩:=Zero81CheckedPurchases.booked w mem j n old
    rw [e] at below ⊢;exact successor yes inv t s below
  · have mark0 := of_decide_eq_true (List.mem_filter.mp m).2
    have same : C w (j+27*n)%82944=C w j%82944 := modc.of_dvd (by decide : 82944∣248832)
    exact Zero81MarkedTransfers.marked ok inv _ (same.trans mark0) below
  · obtain ⟨res,init,step⟩:=of_decide_eq_true (List.mem_filter.mp f).2
    let t:=C w j/248832
    let d:=w.dc*27/248832
    have eq:=Nat.mod_add_div (C w j) 248832
    rw [res] at eq
    have cf : C w (j+27*n)=241435+248832*(t+d*n) := by
      rw [c,Nat.mul_add,←Nat.add_assoc,eq]
    have grow:=Nat.mul_le_mul_right n step
    have fit : D (t+d*n)<57*B w (j+27*n) := by
      rw [b,Nat.mul_add,←Nat.mul_assoc]
      have e : D (t+d*n)=D t+(18874368*d)*n := by unfold D;ring
      rw [e];exact Nat.add_lt_add_of_lt_of_le init grow
    exact Zero81TwoCheapHelpers.paid ok inv _ _ cf fit below

def Cleared (b : ℕ) : Prop := Removed b ∨ ∃ w∈rows,∃ j∈accepted w,∃ n,b=B w (j+27*n)

theorem row {P : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) :
    (∀ k, ¬2^8∣56+72*k → ¬Removed (244+288*k) → TriplingAgreementBelowWith ThreeHeightSixRank.W P (244+288*k) →
       (P (244+288*k)↔P (9*(244+288*k)-1))) ↔
    (∀ k, ¬2^8∣56+72*k → ¬Cleared (244+288*k) → TriplingAgreementBelowWith ThreeHeightSixRank.W P (244+288*k) →
       (P (244+288*k)↔P (9*(244+288*k)-1))) := by
  constructor
  · intro prev k h no;exact prev k h (fun old=>no (Or.inl old))
  · intro next k h no below
    by_cases test : Cleared (244+288*k)
    · rcases test with old|⟨w,mem,j,dig,n,e⟩
      · exact (no old).elim
      · rw [e] at below ⊢;exact useDigit inv w mem j n dig below
    · exact next k h test below
#print axioms counts
#print axioms useDigit
#print axioms row
end CollatzConjecture.Zero81ExtendedDigits
