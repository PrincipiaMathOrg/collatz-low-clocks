import Mathlib

namespace TwoWordAtlas

/-- Atlas scale: `22770` centres modulo `3^15 = 14348907`. -/
theorem atlas_scale : (3 : ℕ) ^ 15 = 14348907 ∧ 22770 < 3 ^ 15 := by
  norm_num

/-- Integer offset equation for a reverse pair: if
`a * x + b = a * y + c` with `a ≠ 0`, the offset is determined by
`a * (x - y) = c - b`. -/
theorem offset_equation {a b c x y : ℤ} (h : a * x + b = a * y + c) :
    a * (x - y) = c - b := by
  linarith [h]

/-- Registered-centre exclusion: a centre giving `PaidCrossed` old `h`
excludes original `Source h` when the two predicates are disjoint. -/
theorem centre_excludes {α : Type*} {h : α} {paid source : Set α}
    (hpaid : h ∈ paid) (hdisj : Disjoint paid source) :
    h ∉ source :=
  Set.disjoint_left.mp hdisj hpaid

/-- Atlas package: the two Interior tickets, every reverse pair,
`22770` residues modulo `3^15`, and depth histogram verification are
kept as explicit hypotheses. Offset equation and exclusion above are
proved; finite-table compression and callback assembly remain
explicit remaining inputs. Remaining buyers are not treated closed. -/
theorem atlas_package {table callback : Prop}
    (ht : table) (hc : table → callback) : callback := hc ht

end TwoWordAtlas
