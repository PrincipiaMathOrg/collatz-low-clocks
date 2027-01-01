import Collatz.Community.Ledger.OneFamilyEvenCoverLow0
import Collatz.Community.Ledger.OneFamilyChainEndToEnd

namespace CollatzConjecture.OneFamilyLow0FourState

/-- The two entries in each pair reach the displayed value at their own clocks. -/
theorem physical_controls :
    (shortcutStep^[0] 10 = 10 ∧ shortcutStep^[16] 89 = 10) ∧
    (shortcutStep^[16] 586 = 182 ∧ shortcutStep^[35] 5273 = 182) ∧
    (shortcutStep^[69] 874 = 20 ∧ shortcutStep^[31] 7865 = 20) ∧
    (shortcutStep^[71] 1162 = 20 ∧ shortcutStep^[33] 10457 = 20) := by
  decide +kernel

private theorem agree_at_meeting {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    {x y i j z : ℕ} (hit : shortcutStep^[i] x = z ∧ shortcutStep^[j] y = z) :
    P x ↔ P y := by
  have lower := OneFamilyChainEndToEnd.label_iterate inv i x
  have upper := OneFamilyChainEndToEnd.label_iterate inv j y
  rw [hit.1] at lower
  rw [hit.2] at upper
  exact lower.trans upper.symm

/-- An exact two-bit readout of agreement suffices when the four controls realize
all four inputs of its truth table. -/
theorem invariant_iff_readout {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (u v : ℕ → Bool)
    (at0 : (u 0, v 0) = (false, false)) (at2 : (u 2, v 2) = (true, true))
    (at3 : (u 3, v 3) = (false, true)) (at4 : (u 4, v 4) = (true, false)) :
    (∀ n, 0 < n → (P n ↔ P 1)) ↔
      ∃ table : Bool × Bool → Bool, ∀ t,
        (P (10 + 288*t) ↔ P (9*(10 + 288*t) - 1)) ↔ table (u t, v t) = true := by
  constructor
  · intro full
    refine ⟨fun _ => true, fun t => ⟨fun _ => rfl, fun _ => ?_⟩⟩
    exact (full (10 + 288*t) (by omega)).trans (full (9*(10 + 288*t) - 1) (by omega)).symm
  · rintro ⟨table, readout⟩
    obtain ⟨c0, c2, c3, c4⟩ := physical_controls
    have ff := (readout 0).mp (agree_at_meeting inv c0)
    have tt := (readout 2).mp (agree_at_meeting inv c2)
    have ft := (readout 3).mp (agree_at_meeting inv c3)
    have tf := (readout 4).mp (agree_at_meeting inv c4)
    rw [at0] at ff
    rw [at2] at tt
    rw [at3] at ft
    rw [at4] at tf
    have all_states (a b : Bool) : table (a, b) = true := by
      cases a <;> cases b
      · exact ff
      · exact ft
      · exact tf
      · exact tt
    exact EvenCoverCert.invariant_of_low0 inv (fun t => (readout t).mpr (all_states (u t) (v t)))

end CollatzConjecture.OneFamilyLow0FourState
