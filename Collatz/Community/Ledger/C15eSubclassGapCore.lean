import Collatz.Community.Ledger.C15eSubclassSplitCore

namespace C15eSubclassGapCore

/-- Next staged slice, c15e subclass split
(lean-3215e4798228), critic-parked bypass disclosed:
window arithmetic only. Search window s in [-41,10]
has width 51, t in [-30,50] width 80; clocks 80 < 110
with gap 30; two-helper split bounds each helper.
Subclass, D forms, contacts, Shield/Edge, size and
payment unproved; neither open step discharged,
Collatz not proved. -/
theorem window_widths : 10 - (-41 : Int) = 51 ∧
    50 - (-30 : Int) = 80 ∧ 80 < 110 ∧ 110 - 80 = 30 := by
  norm_num

theorem helper_split {a b n : Nat} (h : a + b = n) :
    a ≤ n ∧ b ≤ n := by omega

theorem package {a b n : Nat} (h : a + b = n) :
    80 < 110 ∧ b ≤ n :=
  ⟨window_widths.2.2.1, (helper_split h).2⟩

end C15eSubclassGapCore
