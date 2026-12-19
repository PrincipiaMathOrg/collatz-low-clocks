import Collatz.Community.Ledger.RegistryPooledTopGroups

/-! The two passes use the same rational mesh and a physical gap of five.
The final cell in each terminal-height row has an unlimited upper bound. -/
namespace CollatzConjecture.RegistryPooledGrid

open RegistryPooledLookup RegistryPooledTopGroups RegistryPooledBoxBridge RegistryTransferNumerics

def headTable : Array ℕ := #[0, 0, 0, 0, 0, 0, 0, 0, 0, 2689, 5035, 3592, 1686, 544, 119, 16, 1]

def heads (j : ℕ) : ℕ := headTable[j]!

theorem head_exact (j : ℕ) (hj : j < 17) : heads j=headCount 16 j := by
  have h : (List.range 17).all (fun j => decide (heads j=headCount 16 j))=true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp h j (List.mem_range.mpr hj))

def endAt (last : List ℕ) (i : ℕ) : ℕ := last[i]?.getD 0

def needRatio (i : ℕ) : Ratio := ⟨17^i,16^i⟩
def heightRatio (i : ℕ) : Ratio := ⟨9^i,8^i⟩
def terminalRatio (i j : ℕ) : Ratio := (heightRatio j).div (needRatio (i+1))

private theorem need_valid (i : ℕ) : (needRatio i).Valid := by unfold needRatio Ratio.Valid; positivity
private theorem height_valid (i : ℕ) : (heightRatio i).Valid := by unfold heightRatio Ratio.Valid; positivity
private theorem need_pos (i : ℕ) : 0 < (needRatio i).num := by unfold needRatio; positivity

private theorem terminal_valid (i j : ℕ) : (terminalRatio i j).Valid :=
  Nat.mul_pos (height_valid j) (need_pos (i+1))

theorem need_val (i : ℕ) : (needRatio i).val=needGrid i := by
  unfold needRatio Ratio.val needGrid
  push_cast
  rw [div_pow]

theorem height_val (j : ℕ) : (heightRatio j).val=heightGrid j := by
  unfold heightRatio Ratio.val heightGrid
  push_cast
  rw [div_pow]

theorem terminal_val (i j : ℕ) : (terminalRatio i j).val=heightGrid j/needGrid (i+1) := by
  unfold terminalRatio
  rw [Ratio.div_val (height_valid j) (need_valid (i+1)) (Nat.ne_of_gt (need_pos (i+1))),height_val,need_val]

def capAt (last : List ℕ) (i j : ℕ) : Option Ratio :=
  if j=endAt last i then none else some (terminalRatio i (j+1))

def testCell (U : Bank UpperSample) (V : Bank LowerSample) (u : Bool) (B C : ℕ)
    (last : List ℕ) (i j : ℕ) : Bool :=
  decide (fastTop U u B (needRatio i) (capAt last i j) ≤
    C*bottom V heads (B-27) (needRatio (i+1)) (terminalRatio i j))

def testRow (U : Bank UpperSample) (V : Bank LowerSample) (u : Bool) (B C : ℕ)
    (last : List ℕ) (i : ℕ) : Bool :=
  (List.range (endAt last i+1)).all (testCell U V u B C last i)

private theorem cell_works {U : Bank UpperSample} {V : Bank LowerSample} {u : Bool} {B C D i j : ℕ}
    {last : List ℕ} (uc : U.check (upperOK D)=true) (vc : V.check (lowerOK (B-27))=true)
    (ok : testCell U V u B C last i j=true) :
    mass u B (needGrid i) ((capAt last i j).map Ratio.val) ≤
      C*RegistryPooledPhysicalOutput.output (B-27) 5 (needGrid (i+1)) (heightGrid j/needGrid (i+1)) := by
  have valid (r : Ratio) (mem : r ∈ (capAt last i j).toList) : r.Valid := by
    unfold capAt at mem
    split at mem
    · simp at mem
    · simp only [Option.toList_some,List.mem_singleton] at mem
      subst r
      exact terminal_valid ..
  have upper := fastTop_sound uc u B (need_valid i) valid
  rw [need_val] at upper
  have lower := bottom_sound vc head_exact (need_valid (i+1)) (terminal_valid i j)
  rw [need_val,terminal_val] at lower
  exact upper.trans ((of_decide_eq_true ok).trans (Nat.mul_le_mul_left _ lower))

def boxes_from {U : Bank UpperSample} {V : Bank LowerSample} {u : Bool} {B C D : ℕ}
    {last : List ℕ} (large : 27 ≤ B)
    (uc : U.check (upperOK D)=true) (vc : V.check (lowerOK (B-27))=true)
    (valid : ∀ i < 81, testRow U V u B C last i=true) : Boxes u B C := by
  refine ⟨endAt last,fun _ _ => 5,?_,?_,?_⟩
  · exact fun _ _ _ _ => ⟨by decide,large⟩
  · intro i hi j hj
    have test := List.all_eq_true.mp (valid i hi) j (List.mem_range.mpr (by omega))
    simpa only [capAt,if_neg (Nat.ne_of_lt hj),Option.map_some,terminal_val,
      show B-22-5=B-27 by omega] using cell_works uc vc test
  · intro i hi
    have test := List.all_eq_true.mp (valid i hi) (endAt last i) (List.mem_range.mpr (by omega))
    have h := cell_works uc vc test
    have cap : capAt last i (endAt last i)=none := by simp [capAt]
    rw [cap] at h
    simpa only [Option.map_none,show B-22-5=B-27 by omega] using h

#print axioms boxes_from
end CollatzConjecture.RegistryPooledGrid
