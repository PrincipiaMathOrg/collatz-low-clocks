import Collatz.Community.Ledger.Row314B08FifthEarlier
import Collatz.Community.Ledger.Row314B08GateFourGraphOriginal

namespace CollatzConjecture.Row314B08InverseFifthControls
open Axis36OddGate (Agree N)
open Axis36ReturnPrice (buyer)
open Row314B08SixArms (Y2 Y3)
open Row314B08GateFourInterior (BuyerExclusion)
open Row314CommonRank (Below)
open Row314CriticalOriginal (old)
open Row314VolunteerAffineByteReplay (replay replay_sound)
set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 3000000

def v354797817 (k : ℕ) := 354797817+387420489*k
def w354797817 (k : ℕ) := 7866620720+8589934592*k

theorem paths354797817 (k : ℕ) :
    ShortcutMeets (N (v354797817 k)) (Y3 (w354797817 k)) ∧
    ShortcutMeets (Y2 (v354797817 k)) (Y2 (w354797817 k)) := by
  constructor
  · rw [show N (v354797817 k) = 412367831941573514+450283905890997363*k by unfold N v354797817; omega,
        show Y3 (w354797817 k) = 740588681261150729342+808683748406889283584*k by unfold Y3 N w354797817; omega]
    exact ⟨0,33,(replay_sound 33 740588681261150729342 808683748406889283584 412367831941573514 450283905890997363
      (by decide +kernel) k).symm⟩
  · rw [show Y2 (v354797817 k) = 3711310487474161621+4052555153018976267*k by unfold Y2 N v354797817; omega,
        show Y2 (w354797817 k) = 82287631251238969930+89853749822987698176*k by unfold Y2 N w354797817; omega]
    exact ⟨0,33,(replay_sound 33 82287631251238969930 89853749822987698176 3711310487474161621 4052555153018976267
      (by decide +kernel) k).symm⟩
theorem original354797817 (excluded : BuyerExclusion) (k : ℕ) {P : ℕ → Prop}
    (inv : ∀ z, P z ↔ P (shortcutStep z))
    (below : Below old P (buyer (v354797817 k))) : Agree P (buyer (v354797817 k)) :=
  Row314B08FifthEarlier.original (v := v354797817 k) (w := w354797817 k) (y := Y2 (v354797817 k))
    excluded (by unfold v354797817 w354797817; omega) (Or.inr (Or.inl rfl)) (Or.inr (paths354797817 k)) inv below

#print axioms paths354797817
#print axioms original354797817

def v6043235267 (k : ℕ) := 6043235267+10460353203*k
def w6043235267 (k : ℕ) := 79402283521+137438953472*k

theorem paths6043235267 (k : ℕ) :
    ShortcutMeets (N (v6043235267 k)) (Y3 (w6043235267 k)) ∧
    ShortcutMeets (9*N (v6043235267 k)+2) (Y2 (w6043235267 k)) := by
  constructor
  · rw [show N (v6043235267 k) = 7023819487516312664+12157665459056928801*k by unfold N v6043235267; omega,
        show Y3 (w6043235267 k) = 7475183376843665443769+12938939974510228537344*k by unfold Y3 N w6043235267; omega]
    exact ⟨0,37,(replay_sound 37 7475183376843665443769 12938939974510228537344 7023819487516312664 12157665459056928801
      (by decide +kernel) k).symm⟩
  · rw [show 9*N (v6043235267 k)+2 = 63214375387646813978+109418989131512359209*k by unfold N v6043235267; omega,
        show Y2 (w6043235267 k) = 830575930760407271533+1437659997167803170816*k by unfold Y2 N w6043235267; omega]
    exact ⟨0,37,(replay_sound 37 830575930760407271533 1437659997167803170816 63214375387646813978 109418989131512359209
      (by decide +kernel) k).symm⟩
theorem original6043235267 (excluded : BuyerExclusion) (k : ℕ) {P : ℕ → Prop}
    (inv : ∀ z, P z ↔ P (shortcutStep z))
    (below : Below old P (buyer (v6043235267 k))) : Agree P (buyer (v6043235267 k)) :=
  Row314B08FifthEarlier.original (v := v6043235267 k) (w := w6043235267 k) (y := 9*N (v6043235267 k)+2)
    excluded (by unfold v6043235267 w6043235267; omega) (Or.inl rfl) (Or.inr (paths6043235267 k)) inv below

#print axioms paths6043235267
#print axioms original6043235267

theorem funded354797817 (k : ℕ) {P : ℕ → Prop} (inv : ∀ z, P z ↔ P (shortcutStep z))
    (below : Below old P (buyer (v354797817 k))) : Agree P (buyer (v354797817 k)) :=
  original354797817 Row314B08GateFourGraph.unmarked k inv below

#print axioms funded354797817

theorem funded6043235267 (k : ℕ) {P : ℕ → Prop} (inv : ∀ z, P z ↔ P (shortcutStep z))
    (below : Below old P (buyer (v6043235267 k))) : Agree P (buyer (v6043235267 k)) :=
  original6043235267 Row314B08GateFourGraph.unmarked k inv below

#print axioms funded6043235267
end CollatzConjecture.Row314B08InverseFifthControls
