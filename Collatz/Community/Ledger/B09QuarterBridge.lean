import Collatz.Community.Ledger.AdjacentSmoothTransport

/-! A direct reduction of the row j = 7 mod 32 to the N family.
No price or earlier comparisons are needed. -/
namespace CollatzConjecture.B09QuarterBridge
open AdjacentSmoothTransport
set_option autoImplicit false
set_option maxHeartbeats 800000
variable {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
include inv

theorem earlier (k : ℕ) : P (16*k+3) ↔ P (9*k+2) := by
  have h := shortcutLabel_two_pow_mul_sub_one inv 2 (4*k+1)
  rw [show 2^2*(4*k+1)-1=16*k+3 by omega,
      show 3^2*(4*k+1)-1=2^2*(9*k+2) by omega] at h
  exact h.trans (shortcutLabel_two_pow_mul inv 2 (9*k+2))

theorem later {k : ℕ} (odd : k%2=1) : P (16*k+4) ↔ P k := by
  rw [show 16*k+4=2^2*(4*k+1) by omega, shortcutLabel_two_pow_mul inv,
      show 4*k+1=2*(2*k)+1 by omega, shortcutLabel_two_mul_add_one inv (2*k)]
  rw [show 3*(2*k)+2=2^2*(3*(k/2)+2) by omega,shortcutLabel_two_pow_mul inv]
  have e := shortcutLabel_two_mul_add_one inv (k/2)
  rw [show 2*(k/2)+1=k by omega] at e
  exact e.symm

theorem reduce {j k : ℕ} (eq : 48341+59049*j=16*k+4) (odd : k%2=1) :
    Q P (b9 j) ↔ (P k ↔ P (9*k+2)) := by
  rw [nine inv]
  change (P (1+(48339+59049*j)) ↔ P (2+(48339+59049*j))) ↔ _
  rw [show 1+(48339+59049*j)=16*k+3 by omega,
    show 2+(48339+59049*j)=16*k+4 by omega,earlier inv,later inv odd]
  exact iff_comm

theorem row (t : ℕ) :
    let k := 28855+118098*t
    Q P (b9 (7+32*t)) ↔ (P k ↔ P (9*k+2)) := by
  dsimp
  exact reduce inv (by omega) (by omega)

theorem cluster (t : ℕ) :
    let k := 1446031+1889568*t
    Q P (b9 (391+512*t)) ↔ (P k ↔ P (9*k+2)) := by
  dsimp
  exact reduce inv (by omega) (by omega)
end CollatzConjecture.B09QuarterBridge
