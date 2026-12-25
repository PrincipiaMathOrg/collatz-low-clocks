import Collatz.Community.Ledger.TowerCrossingConclusionCore

/- Unequal tower clocks, first-crossing index slice
   (lean-a70179b0766f, n-134ebe6494).
   Distinct from TowerCrossingConclusionCore: this file
   proves the least-index (first prefix) form of the
   crossing conclusion from an endpoint gap bound, plus
   the one-step overshoot bound at that first index.
   Meeting-derived SV/SX bounds, survivor-layer parity,
   S identification, and the sufficiently-large threshold
   remain explicit unproved inputs; remainder released. -/

namespace TowerFirstCrossingIndexCore

/-- Threshold form: the crossing conclusion at a prefix
    is exactly the gap `SX - SV` reaching `h - 3 - t`. -/
theorem threshold_iff {h t SV SX : Int} :
    (h + 2 - t + SV ≤ 5 + SX) ↔ h - 3 - t ≤ SX - SV := by
  constructor <;> intro hh <;> omega

/-- First crossing: if a sequence reaches a threshold by
    index `J`, there is a least such index `j ≤ J`, and
    every earlier prefix is strictly below threshold. -/
theorem first_crossing {a : Nat → Int} {T : Int} {J : Nat}
    (hJ : T ≤ a J) :
    ∃ j ≤ J, T ≤ a j ∧ ∀ k, k < j → a k < T := by
  have hex : ∃ j, T ≤ a j := ⟨J, hJ⟩
  refine ⟨Nat.find hex, Nat.find_min' hex hJ, Nat.find_spec hex, ?_⟩
  intro k hk
  have := Nat.find_min hex hk
  omega

/-- Overshoot at a first crossing: if the previous prefix
    is below threshold and one step grows the gap by at
    most `d`, the crossing value is below `T + d`. -/
theorem overshoot {a : Nat → Int} {T d : Int} {j : Nat}
    (hprev : a (j - 1) < T) (hstep : a j ≤ a (j - 1) + d) :
    a j < T + d := by omega

/-- Assembly: an endpoint gap bound at `J = 4h` yields a
    first prefix `j ≤ 4h` satisfying the crossing
    conclusion, with all earlier prefixes failing it.
    Meeting bounds, survivor parity, and S identification
    are explicit hypotheses, not proved here. -/
theorem package
    (meetingBounds survivorParity sIdentification : Prop)
    (hm : meetingBounds) (hs : survivorParity)
    (hid : sIdentification)
    {h t : Int} {hN : Nat} {SV SX : Nat → Int}
    (hend : h - 3 - t ≤ SX (4 * hN) - SV (4 * hN)) :
    meetingBounds ∧ survivorParity ∧ sIdentification ∧
      ∃ j ≤ 4 * hN,
        (h + 2 - t + SV j ≤ 5 + SX j) ∧
        ∀ k, k < j → ¬ (h + 2 - t + SV k ≤ 5 + SX k) := by
  obtain ⟨j, hj, hge, hlt⟩ :=
    first_crossing (a := fun j => SX j - SV j) hend
  refine ⟨hm, hs, hid, j, hj, threshold_iff.mpr hge, ?_⟩
  intro k hk hcon
  have := threshold_iff.mp hcon
  have := hlt k hk
  omega

end TowerFirstCrossingIndexCore
