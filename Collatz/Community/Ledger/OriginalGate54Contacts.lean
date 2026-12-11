import Collatz.Ledger.SignedShortcutClock
namespace CollatzConjecture.OriginalGate54Contacts
open Function
set_option maxRecDepth 10000
set_option maxHeartbeats 1500000

def x (z : ℕ) := 2^24*(z+1)
def w (z : ℕ) := 243*x z-1430
def donor (z : ℕ) := 54*x z-332

theorem low (z : ℕ) :
    shortcutStep^[10] (donor z)=shortcutStep^[9] (w z) := by
  have a : donor z=905969332+2^10*(884736*z) := by unfold donor x;omega
  have b : w z=4076862058+2^9*(7962624*z) := by unfold w x;omega
  rw [a,b,shortcutIterate_add_pow,shortcutIterate_add_pow,
    show shortcutStep^[10] 905969332=71663591 by decide +kernel,
    show shortcutStep^[9] 4076862058=71663591 by decide +kernel,
    show shortcutSlope 10 905969332=81 by decide +kernel,
    show shortcutSlope 9 4076862058=9 by decide +kernel]
  ring

theorem high (z : ℕ) :
    shortcutStep^[24] (9*donor z-1)=shortcutStep^[23] (9*w z-1) := by
  have a : 9*donor z-1=8153723987+2^24*(486*z) := by unfold donor x;omega
  have b : 9*w z-1=36691758521+2^23*(4374*z) := by unfold w x;omega
  rw [a,b,shortcutIterate_add_pow,shortcutIterate_add_pow,
    show shortcutStep^[24] 8153723987=28697804 by decide +kernel,
    show shortcutStep^[23] 36691758521=28697804 by decide +kernel,
    show shortcutSlope 24 8153723987=59049 by decide +kernel,
    show shortcutSlope 23 36691758521=6561 by decide +kernel]
  ring

theorem row (z : ℕ) : ∃ u : ℕ, donor z=244+576*u := by
  refine ⟨1572864*(z+1)-1,?_⟩
  unfold donor x;omega

theorem price_window {z B : ℕ} (window : w z<2*B+1430) : donor z<B := by
  have big : 32≤x z := by unfold x;exact (by decide : 32≤2^24).trans (Nat.le_mul_of_pos_right _ (by omega))
  unfold w at window
  unfold donor
  omega

theorem phase {p : ℕ} (large : 24≤p) : ∃ z : ℕ, x z=2^p := by
  refine ⟨2^(p-24)-1,?_⟩
  have pos:=Nat.two_pow_pos (p-24)
  unfold x
  rw [Nat.sub_add_cancel (by omega : 1≤2^(p-24)),←pow_add,show 24+(p-24)=p by omega]

theorem labels {P : ℕ→Prop} (inv : ∀ n,P n ↔ P (shortcutStep n)) (k z : ℕ) :
    P z ↔ P (shortcutStep^[k] z) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [iterate_succ_apply'];exact ih.trans (inv _)

theorem comparison {P : ℕ→Prop} (inv : ∀ n,P n ↔ P (shortcutStep n)) (z : ℕ) :
    (P (w z) ↔ P (9*w z-1)) ↔ (P (donor z) ↔ P (9*donor z-1)) := by
  have a:=labels inv 10 (donor z)
  have b:=labels inv 24 (9*donor z-1)
  rw [low] at a
  rw [high] at b
  exact iff_congr ((labels inv 9 _).trans a.symm) ((labels inv 23 _).trans b.symm)
#print axioms low
#print axioms high
#print axioms comparison
#print axioms price_window
end CollatzConjecture.OriginalGate54Contacts
