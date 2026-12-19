import Collatz.Community.Ledger.FifthOriginalStrict
import Collatz.Community.Ledger.FifthShortPurchase
namespace CollatzConjecture.FifthHardHistory
open Finset EvenCoverActualParent EvenCoverParentDensity TriplingNineStackedThree
open FourthCofinalGeometry (gate q address height)
open private prior from Collatz.Community.Ledger.FourthCofinalStrict
open FifthShortPaths (A)
set_option maxRecDepth 32000
set_option maxHeartbeats 4200000
def owner (t : ℕ) := A (q t)+135

theorem phase (t : ℕ) : 144115188075855872∣3*q t+4 := by
  let x := 2^(height t)
  have pos : 0<x := Nat.two_pow_pos _
  have eq : 298+3456*q t=1584*2^120*x-4310 := (address t).1.symm
  rw [show (1584:ℕ)*2^120=2105497145323306742679630383484065808384 by decide +kernel] at eq
  have shifted : 3*q t+4=144115188075855872*(11*1152921504606846976*x) := by
    clear * - eq pos
    omega
  exact ⟨_,shifted⟩

theorem owner_price (t : ℕ) : W (owner t)=81000*A (q t)+10935000 := by
  have row : owner t%1152=91 := by unfold owner A;omega
  rw [MersenneAdjacentPrice.exact_fee (by
    right;refine ⟨by omega,?_,by omega⟩;rintro ⟨j,h⟩;omega)]
  unfold owner
  ring

theorem prior_membership (t : ℕ) : gate t∈FifthRowPurchase.frontier (owner t) := by
  let g:=gate t
  let b:=owner t
  have form : b=A (q t)+135 := rfl
  have row : b%1152=91 := by rw [form];unfold A;omega
  have bot : Bottom b := Or.inr (Or.inl (by omega))
  have feeB : W b=81000*A (q t)+10935000 := owner_price t
  have src : g=EightGateMixedRow.source (q t) := (address t).1
  have feeD : W g=ExactEvenGatePrice.rate*g := by rw [src];exact EightGateOuterPurchase.price _
  have rate : ExactEvenGatePrice.rate=4847351494247474857508864000 := by decide +kernel
  have ph : g%3456=298 := by rw [src];unfold EightGateMixedRow.source;omega
  have index : g/3456=q t := by rw [src];unfold EightGateMixedRow.source;omega
  have low : 98502*W b<W g := by rw [feeB,feeD,rate,src];unfold A EightGateMixedRow.source;omega
  have small : g<b := by rw [form,src];unfold A EightGateMixedRow.source;omega
  have deep : DeepTypedWords.gain (g/3456)=576 := by
    have r:=(address t).2.1
    rw [index];unfold DeepTypedWords.gain;split <;> omega
  have top:=(ScaledOuterTrajectories.compact bot).2.1
  have cash : W b≤W g := by omega
  have initial : g∈ScaledResidualRecursion.frontier b := mem_filter.mpr ⟨mem_filter.mpr
    ⟨mem_range.mpr (by omega),by omega,cash,(prior t).1⟩,(prior t).2⟩
  have past : g∈EightGateOuterPurchase.frontier b := mem_filter.mpr ⟨initial,by rintro ⟨_,bad⟩;omega⟩
  have old : g∈DeepTypedPurchase.frontier b := mem_filter.mpr ⟨past,by
    rintro ⟨_,bad⟩;rw [deep] at bad;omega⟩
  have third : g∈ThirdTypedPurchase.frontier b := mem_filter.mpr ⟨old,by
    rintro ⟨_,bad⟩;rw [index,(FourthCofinalStrict.separate t).2.1] at bad;omega⟩
  have base : g∈SingleBottomPrice.frontier b := by
    apply mem_filter.mpr;refine ⟨third,?_⟩
    rintro ⟨_,hit,_⟩;rw [index] at hit;exact (FourthCofinalStrict.separate t).1 hit
  apply mem_filter.mpr
  refine ⟨base,?_⟩
  rintro ⟨_,paid⟩
  have extreme := (FifthRowBook.range (g/3456)).2
  exact (Nat.not_le_of_gt low) (paid.trans (Nat.mul_le_mul_right _ extreme))
theorem physical (t : ℕ) : gate t∈FifthRowPurchase.frontier (owner t) ∧
    gate t∉FifthShortPurchase.frontier (owner t) := by
  refine ⟨prior_membership t,?_⟩
  intro retained
  have form := (address t).1
  have ph : gate t%3456=298 := by rw [form];omega
  have index : gate t/3456=q t := by rw [form];omega
  apply (mem_filter.mp retained).2
  refine ⟨ph,Or.inl ⟨?_,?_⟩⟩
  · rw [index];exact phase t
  · rw [index,owner_price]
    exact Nat.lt_add_of_pos_right (by decide)
private theorem gate_below (t : ℕ) : gate t < owner t := by
  have s (k : ℕ) : EightGateMixedRow.source k < A k+135 := by
    unfold EightGateMixedRow.source A
    omega
  rw [(address t).1]
  exact s (q t)

theorem cofinal (N : ℕ) : ∃ t,N<gate t ∧ N<owner t ∧
    gate t∈FifthRowPurchase.frontier (owner t) ∧ gate t∉FifthShortPurchase.frontier (owner t) := by
  obtain ⟨t,g,_,_⟩:=FifthOriginalStrict.cofinal N
  exact ⟨t,g,g.trans (gate_below t),physical t⟩

#print axioms physical
#print axioms cofinal
end CollatzConjecture.FifthHardHistory
