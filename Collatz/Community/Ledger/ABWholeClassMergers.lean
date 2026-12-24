import Collatz.Community.Ledger.CGWholeClassMergers

/-! Whole-class Merged payments for rows A and B of the 71 pure
binary-slope helper forms (notes n-2d3dd0019b, n-2fb415cb88).
Unlike rows C-G, whose payments in `CGWholeClassMergers` cover only
sparse subprogressions, rows A and B merge at clocks 36 and 18 for
every parameter t, so their owners are Paid at every stock. -/
namespace CollatzConjecture.ABWholeClassMergers

def hA (t : ℕ) : ℕ := 4785883819424275303 + 56095253661782900736 * t

def hB (t : ℕ) : ℕ := 284403213988052381071 + 945539748965690376192 * t

set_option maxRecDepth 100000 in
theorem merge_A (t : ℕ) :
    shortcutStep^[36] (Row314CommonRank.parent (hA t)) =
      69935855185194767714 + 819716834902011199488 * t ∧
    shortcutStep^[36] (9 * Row314CommonRank.parent (hA t) - 1) =
      69935855185194767714 + 819716834902011199488 * t := by
  have e : Row314CommonRank.parent (hA t) =
      1378334539994191287346 + 2 ^ 36 * (235092492288 * t) := by
    unfold hA Row314CommonRank.parent
    ring
  rw [e]
  exact CGWholeClassMergers.merge_of (o₁ := 20) (o₂ := 18) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) t

theorem paid_A (W : ℕ → ℕ) (t : ℕ) :
    Row314CommonRank.Paid W (hA t) :=
  Or.inl ⟨36, by rw [(merge_A t).1, (merge_A t).2]⟩

set_option maxRecDepth 100000 in
theorem merge_B (t : ℕ) :
    shortcutStep^[18] (Row314CommonRank.parent (hB t)) =
      2050015305515198370347 + 6815573319906622439424 * t ∧
    shortcutStep^[18] (9 * Row314CommonRank.parent (hB t) - 1) =
      2050015305515198370347 + 6815573319906622439424 * t := by
  have e : Row314CommonRank.parent (hB t) =
      81908125628559085748530 + 2 ^ 18 * (1038800993736720384 * t) := by
    unfold hB Row314CommonRank.parent
    ring
  rw [e]
  exact CGWholeClassMergers.merge_of (o₁ := 8) (o₂ := 6) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) t

theorem paid_B (W : ℕ → ℕ) (t : ℕ) :
    Row314CommonRank.Paid W (hB t) :=
  Or.inl ⟨18, by rw [(merge_B t).1, (merge_B t).2]⟩

theorem not_not_paid_A (W : ℕ → ℕ) (t : ℕ) :
    ¬ ¬ Row314CommonRank.Paid W (hA t) :=
  fun h => h (paid_A W t)

theorem not_not_paid_B (W : ℕ → ℕ) (t : ℕ) :
    ¬ ¬ Row314CommonRank.Paid W (hB t) :=
  fun h => h (paid_B W t)

#print axioms merge_A
#print axioms paid_A
#print axioms merge_B
#print axioms paid_B

end CollatzConjecture.ABWholeClassMergers
