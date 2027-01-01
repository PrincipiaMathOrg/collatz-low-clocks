import Collatz.Community.Ledger.Row314B02OddPaths

namespace CollatzConjecture.Row314B02ScaledPaths
open Row314B02OddPaths (Line value comp upper Rel Trace Room comp_value upper_value trajectory)
open Row314CriticalOriginal (old)
open Row314CriticalTransfer (Inv)
open Row314CostedPointed (K)
open private Extra stock from Collatz.Community.Ledger.Row314CrossedFloorBatchCriterion
set_option autoImplicit false

def Fits (rate : ℕ) (c b : Line) : Prop := 0<c.1 ∧ c.1%9=1 ∧ c.2%9=0 ∧
    rate*c.1<2^30*b.1 ∧ rate*c.2≤2^30*b.2
instance (rate : ℕ) (c b : Line) : Decidable (Fits rate c b) := by unfold Fits; infer_instance

def StockBound (w : Line) (rate : ℕ) : Prop := ∀ k, stock (value w k) ≤ rate*value w k

theorem purchased {P : ℕ → Prop} (inv : Inv P) (b w i x z : Line) (h rate : ℕ)
    (stockw : StockBound w rate) (good : Fits rate (comp w i) b)
    (lo : Trace h (comp w i) x) (hi : Trace h (upper (comp w i)) z) : Rel P b x z := by
  intro u room
  let c := comp w i
  change Fits rate c b at good
  obtain ⟨pos,unit,step,first,slope⟩ := good
  have sp : stock (value c u) ≤ rate*value c u := by
    dsimp only [c]
    rw [comp_value]
    exact stockw (value i u)
  have valid : value c u%9=1 := by
    unfold value
    rw [Nat.add_mod, Nat.mul_mod, unit, step]
    simp
  have fit : rate*value c u < 2^30*value b u := by
    unfold value
    simp only [Nat.mul_add,←Nat.mul_assoc]
    exact Nat.add_lt_add_of_lt_of_le first (Nat.mul_le_mul_right u slope)
  have cheap : old (value c u)<old (value b u) := calc
    old (value c u) ≤ K*stock (value c u) := Row314BatchMixedPrice.ceiling Extra _
    _ ≤ K*(rate*value c u) := Nat.mul_le_mul_left K sp
    _ < K*(2^30*value b u) := Nat.mul_lt_mul_of_pos_left fit (Nat.succ_pos _)
    _ = old (value b u) := room.1.symm
  have paid := room.2 (value c u) (by unfold value; omega) valid cheap
  have l := trajectory inv h lo u
  have r := trajectory inv h hi u
  rw [upper_value c pos] at r
  exact l.symm.trans (paid.trans r)

theorem original {P : ℕ → Prop} {b : Line} (pos : 0<b.1)
    (path : Rel P b b (upper b)) (u : ℕ) (room : Room P b u) :
    ThreeLowPairRank.Q P (value b u) := by
  have h := path u room
  rw [upper_value b pos] at h
  exact h

#print axioms purchased
#print axioms original
end CollatzConjecture.Row314B02ScaledPaths
