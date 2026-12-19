import Collatz.Ledger.SignedShortcutClock

/-! Exact protected-row external contacts for the Shield power-window family
(note n-4bd9a0227b, section "A real contact with an external helper"):
the helper c = 1050175468 + 2415919104 s (c = 172 mod 288) reaches the address
C = 46727168 + 107495424 s in 14 shortcut steps, and 9c-1 reaches 9C-1. -/

namespace CollatzConjecture.Row314ShieldPowerWindowContacts

open Function

def outsideAddress (s : ℕ) : ℕ := 46727168 + 107495424 * s
def outsideHelper (s : ℕ) : ℕ := 1050175468 + 2415919104 * s

theorem outside_affine_address (s : ℕ) :
    729 * outsideHelper s + 4340 = 16384 * outsideAddress s := by
  unfold outsideHelper outsideAddress
  ring

theorem outside_helper_phase (s : ℕ) : outsideHelper s % 288 = 172 := by
  unfold outsideHelper
  omega

/-- Exact external contacts. The helper falls on a protected row. -/
theorem outside_contacts (s : ℕ) :
    shortcutStep^[14] (outsideHelper s) = outsideAddress s ∧
      shortcutStep^[14] (9 * outsideHelper s - 1) = 9 * outsideAddress s - 1 := by
  constructor
  · have h : outsideHelper s = 1050175468 + 2^14 * (147456*s) := by
      unfold outsideHelper
      norm_num
      ring
    rw [h, shortcutIterate_add_pow,
      show shortcutStep^[14] 1050175468 = 46727168 by decide,
      show shortcutSlope 14 1050175468 = 729 by decide]
    unfold outsideAddress
    ring
  · have h : 9 * outsideHelper s - 1 = 9451579211 + 2^14 * (1327104*s) := by
      unfold outsideHelper
      norm_num
      omega
    rw [h, shortcutIterate_add_pow,
      show shortcutStep^[14] 9451579211 = 420544511 by decide,
      show shortcutSlope 14 9451579211 = 729 by decide]
    unfold outsideAddress
    omega

#print axioms outside_contacts
#print axioms outside_helper_phase
#print axioms outside_affine_address

end CollatzConjecture.Row314ShieldPowerWindowContacts
