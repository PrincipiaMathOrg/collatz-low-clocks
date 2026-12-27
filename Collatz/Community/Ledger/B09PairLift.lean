import Collatz.Community.Ledger.B09DescentClock

/-! Simultaneous interval hits for a single parent imply label agreement
at every parent with a sufficiently long common binary suffix. -/
namespace CollatzConjecture.B09PairLift
open AdjacentSmoothTransport B09BottomDescent
set_option autoImplicit false
set_option maxHeartbeats 1200000

theorem slope_lt {x k c : ℕ} (h : c * shortcutStep^[k] x < x) :
    c * shortcutSlope k x < 2^k := by
  apply Nat.lt_of_mul_lt_mul_right
  calc
    c * shortcutSlope k x * x = c * (shortcutSlope k x * x) := by ring
    _ ≤ c * (2^k * shortcutStep^[k] x) :=
      Nat.mul_le_mul_left _ (shortcutSlope_mul_le_shortcutIterate k x)
    _ = 2^k * (c * shortcutStep^[k] x) := by ring
    _ < 2^k * x := Nat.mul_lt_mul_of_pos_left h (by positivity)

theorem propagate {x k c D : ℕ} (h : c * shortcutStep^[k] x < x)
    (hd : 2^k ∣ D) : c * shortcutStep^[k] (x+D) < x+D := by
  obtain ⟨u,rfl⟩ := hd
  rw [shortcutIterate_add_pow, Nat.mul_add, ← Nat.mul_assoc]
  exact Nat.add_lt_add_of_lt_of_le h (Nat.mul_le_mul_right u (slope_lt h).le)

variable {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
include inv

theorem pair {H l r D : ℕ}
    (hl : 2048 * shortcutStep^[l] H < H)
    (hr : 2048 * shortcutStep^[r] (9*H-1) < H)
    (hd : 2^(max l r) ∣ D) (paid : Paid P (H+D)) :
    Q P (H+D) := by
  have dl := dvd_trans (pow_dvd_pow 2 (le_max_left l r)) hd
  have dr := dvd_trans (pow_dvd_pow 2 (le_max_right l r)) hd
  have L := propagate hl dl
  have hr' : 18432 * shortcutStep^[r] (9*H-1) < 9*H-1 := by omega
  have R := propagate hr' (dvd_mul_of_dvd_right dr 9)
  rw [show 9*H-1+9*D=9*(H+D)-1 by omega] at R
  have ln := B09BottomDescent.interval inv paid
    (shortcutIterate_pos (n:=H+D) (by omega) l) L
  have rn := B09BottomDescent.interval inv paid
    (shortcutIterate_pos (n:=9*(H+D)-1) (by omega) r) (by omega)
  exact ((invariantLabel_iterate inv l _).trans ln).trans
    ((invariantLabel_iterate inv r _).trans rn).symm

end CollatzConjecture.B09PairLift
