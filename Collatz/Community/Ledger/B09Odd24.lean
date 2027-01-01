import Collatz.Community.Ledger.B09FirstHop
import Collatz.Community.Ledger.B09FixedSix

/-! The shorter Thin range. For an odd W the left label is
already paid using only Thin. The other label uses one point. -/
namespace CollatzConjecture.B09Odd24
open B09ThinCore
open AdjacentSmoothTransport B09BottomDescent B09RankInterval B09AfterHop
open B09FixedSix B09FirstHop
set_option autoImplicit false
set_option maxHeartbeats 950000
set_option maxRecDepth 5500

def core (W : ℕ) := W/24+2
def oddPoint (W : ℕ) := point (arms W).2

theorem right_room {W : ℕ} (big : 1000≤W) (o : W%2=1) :
    Room (core W) (arms W).2 := by
  unfold arms oddArms core
  rw [ite_eq_right (by omega : W%2≠0)]
  split_ifs <;> dsimp only
  all_goals first | exact Or.inl (by omega) | exact Or.inr (Or.inr ⟨by omega,by omega⟩)

theorem range {W : ℕ} (big : 1000≤W) (o : W%2=1) : Good (oddPoint W) ∧ 8*oddPoint W≤3*W+5 := by
  have t := B09FirstHop.bound (arms W).2
  have s := sizes (W:=W) (by omega)
  unfold oddPoint
  exact ⟨t.1,by omega⟩

variable {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
include inv

theorem left {W : ℕ} (big : 1000≤W) (o : W%2=1) (tr : W%9=2) (t : Thin P (core W)) :
    P (arms W).1 ↔ P 1 := by
  unfold core at t
  unfold arms oddArms
  rw [ite_eq_right (by omega : W%2≠0)]
  split_ifs with a b c d <;> dsimp only
  · have e := odd_label inv (x:=(2*(W/8)-1)/3) (y:=W/8) (by omega) (by omega)
    have f := odd_label inv (x:=(W-11)/18) (y:=(2*(W/8)-1)/3) (by omega) (by omega)
    exact e.symm.trans (f.symm.trans (interval_thin inv t (by omega) (Or.inl (by omega))))
  · exact interval_thin inv t (by omega) (Or.inr ⟨by omega,by omega⟩)
  · exact interval_thin inv t (by omega) (Or.inl (by omega))
  · exact interval_thin inv t (by omega) (Or.inl (by omega))
  · rfl

theorem odd {W : ℕ} (big : 1000≤W) (o : W%2=1) (tr : W%9=2)
    (swap : P W ↔ P (3*W-1)) (t : Thin P (core W)) :
    (P (W-1) ↔ P W) ↔ Test P (oddPoint W) := by
  have s := sizes (W:=W) (by omega)
  rw [reduce inv (by omega) swap,left inv big o tr t]
  exact iff_comm.trans (sound inv t _ s.2.2.1 (right_room big o))

#print axioms right_room
#print axioms range
#print axioms left
#print axioms odd
end CollatzConjecture.B09Odd24
