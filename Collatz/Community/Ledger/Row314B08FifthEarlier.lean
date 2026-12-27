import Collatz.Community.Ledger.Row314B08SixArms
import Collatz.Community.Ledger.Row314VolunteerAffineByteReplay

namespace CollatzConjecture.Row314B08FifthEarlier

open Axis36OddGate (Agree B N)
open Axis36ReturnPrice (buyer)
open Row314B08GateFourInterior (BuyerExclusion live35)
open Row314B08SixArms (Y2 Y3)
open Row314TwoFamilyIndependentFootprints (Shield)
open Row314CommonRank (Below)
open Row314CriticalOriginal (old)
open Row314VolunteerAffineByteReplay (replay replay_sound)
open ThreeHeightSixGateCertificates (Gate value)

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000

private def fifth : Gate := Row314FootRank.b729_521[5]'(by decide +kernel)

def helper5 (w : ℕ) := value fifth.form (35+64*w)

theorem face (w : ℕ) : helper5 w = 149681876626+260919263232*w := by
  change 6991654546+4076863488*(35+64*w) = _
  omega

theorem face_lt_iff (w v : ℕ) : helper5 w < buyer v ↔ w ≤ 32*v+17 := by
  rw [face]
  unfold buyer B
  omega

theorem shield5 (w : ℕ) : Shield (helper5 w) := by
  have mem : fifth ∈ Row314FootRank.b729_521 := by
    unfold fifth
    exact List.getElem_mem (by decide +kernel)
  have phase : helper5 w % 576 = 82 := by rw [face]; omega
  apply Row314CarrySixShield.Shield.seed
  · apply Row314RebookedFootprints.Shield.seed
    apply Or.inl
    refine ⟨phase,Row314FootRank.b729_521,.of729_521,by decide +kernel,fifth,mem,?_⟩
    simp [helper5,value,Nat.add_mod]
  · refine Or.inr ⟨Row314B08GateFourInterior.caller (35+64*w),live35 w,?_⟩
    exact ⟨⟨5760946,3359232⟩,Row314FootRank.b729_521,.b729_521,fifth,mem,
      35+64*w,rfl,rfl⟩

theorem price (excluded : BuyerExclusion) {v w : ℕ} (window : w ≤ 32*v+17) :
    old (helper5 w) < old (buyer v) :=
  Axis36ShortReturn.cheaper (by rw [face]; omega) (by unfold buyer B; omega)
    (shield5 w) (excluded _) ((face_lt_iff w v).mpr window)

theorem port_words :
    replay 30 149681876626 260919263232 = some (6000803770,10460353203) ∧
    replay 30 1347136889633 2348273369088 = some (54007233902,94143178827) := by decide +kernel

theorem helper_ports (w : ℕ) :
    ShortcutMeets (helper5 w) (Y2 w) ∧ ShortcutMeets (9*helper5 w-1) (Y3 w) := by
  rw [face,show 9*(149681876626+260919263232*w)-1 = 1347136889633+2348273369088*w by omega,
    show Y2 w = 6000803770+10460353203*w by unfold Y2 N; omega,
    show Y3 w = 54007233902+94143178827*w by unfold Y3 N; omega]
  exact ⟨⟨30,0,replay_sound _ _ _ _ _ port_words.1 w⟩,
    ⟨30,0,replay_sound _ _ _ _ _ port_words.2 w⟩⟩

/-- One genuine earlier registered helper equates the two upper labels. -/
theorem funded (excluded : BuyerExclusion) {v w : ℕ} (window : w ≤ 32*v+17)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (below : Below old P (buyer v)) : P (Y2 w) ↔ P (Y3 w) := by
  have payer := below (helper5 w) (by rw [face]; omega) (by rw [face]; omega)
    (price excluded window)
  have paths := helper_ports w
  exact (paths.1.label inv).symm.trans (payer.trans (paths.2.label inv))

/-- Either orientation over the two funded upper ports, from any current upper. -/
theorem original (excluded : BuyerExclusion) {v w y : ℕ} (window : w ≤ 32*v+17)
    (current : y=9*N v+2 ∨ y=Y2 v ∨ y=Y3 v)
    (paths : (ShortcutMeets (N v) (Y2 w) ∧ ShortcutMeets y (Y3 w)) ∨
             (ShortcutMeets (N v) (Y3 w) ∧ ShortcutMeets y (Y2 w)))
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (below : Below old P (buyer v)) : Agree P (buyer v) := by
  obtain ⟨l,u1,u2,u3⟩ := Row314B08SixArms.labels excluded v inv below
  have up : P (9*buyer v-1) ↔ P y := by
    rcases current with rfl | rfl | rfl
    · exact u1
    · exact u2
    · exact u3
  have middle := funded excluded window inv below
  rcases paths with ⟨one,two⟩ | ⟨one,two⟩
  · exact l.trans ((one.label inv).trans (middle.trans ((two.label inv).symm.trans up.symm)))
  · exact l.trans ((one.label inv).trans (middle.symm.trans ((two.label inv).symm.trans up.symm)))

#print axioms face_lt_iff
#print axioms shield5
#print axioms price
#print axioms port_words
#print axioms helper_ports
#print axioms funded
#print axioms original
end CollatzConjecture.Row314B08FifthEarlier
