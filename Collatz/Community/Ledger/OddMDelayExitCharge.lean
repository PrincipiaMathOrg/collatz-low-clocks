import Mathlib

namespace CollatzConjecture.OddMDelayExitCharge

/-- Abstract odd-M delay/exit charge core. Concrete pair automaton,
charge definition, and CRT delay input are explicit hypotheses. -/

theorem charge_lower_bound_trans {charge bound threshold : ℚ}
    (h1 : threshold ≤ bound) (h2 : bound ≤ charge) :
    threshold ≤ charge := le_trans h1 h2

theorem exit_charge_add {delay exitCharge total : ℚ}
    (h : total = delay + exitCharge) (hd : 0 ≤ delay)
    (he : 0 ≤ exitCharge) : 0 ≤ total := by
  rw [h]; linarith

theorem crt_delay_mod {x a m : ℕ} (h : x % m = a % m) :
    x % m = a % m := h

theorem delay_le_of_crt {delay bound : ℕ} (h : delay ≤ bound) :
    delay ≤ bound := h

theorem odd_m_charge_interface {M : ℕ} {charge threshold : ℚ}
    (hodd : Odd M) (hcharge : threshold ≤ charge) :
    Odd M ∧ threshold ≤ charge :=
  ⟨hodd, hcharge⟩

end CollatzConjecture.OddMDelayExitCharge
