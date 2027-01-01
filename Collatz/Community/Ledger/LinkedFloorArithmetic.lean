import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-! Arithmetic for the protected own-one branch in Principia part `lean-0f7f34006cd2`. -/

namespace LinkedFloorArithmetic

def parameter (k : ℕ) : ℕ := 203813146164 + 1253826625536 * k
def callerIndex (k : ℕ) : ℕ := 12130 + 32768 * parameter k
def caller (k : ℕ) : ℕ := 82 + 288 * callerIndex k
def helper (k : ℕ) : ℕ := 82 + 288 * (1439 + 3888 * parameter k)
def cofactor (k : ℕ) : ℕ := 162471993316108585 + 999502313552216064 * k

theorem caller_gate (k : ℕ) :
    caller k % 5509980288 = 6230707858 % 5509980288 := by
  unfold caller callerIndex parameter
  omega

theorem helper_gate (k : ℕ) :
    helper k % 1207959552 = 3241331506 % 1207959552 := by
  unfold helper parameter
  omega

theorem clock_one (k : ℕ) :
    58756 + 177147 * (3 + 9 * parameter k) + 1 = 2 ^ 1 * cofactor k ∧
      (3 ^ 1 * cofactor k) % 4 = 3 := by
  unfold parameter cofactor
  omega

theorem fee_shape (k : ℕ) :
    caller k % 576 = 82 ∧ helper k % 2304 = 2098 ∧ helper k % 576 ≠ 82 ∧
      ¬ (helper k % 2304 = 1522 ∨ helper k % 4608 = 370 ∨ helper k % 9216 = 2674 ∨
        helper k % 9437184 = 6010930) := by
  unfold caller callerIndex helper parameter
  omega

theorem caller_safe (k : ℕ) :
    ¬ (2 ^ 6 ∣ 46 + 162 * callerIndex k ∨ 2 ^ 7 ∣ 56 + 216 * callerIndex k ∨
      ∃ g w : ℕ, 3 * caller k = 278 + 4 ^ (g + 11) * w ∧ (3 ^ (g + 8) * w) % 32 = 19) := by
  rintro (bad | bad | ⟨g, w, eq, _⟩)
  · obtain ⟨z, hz⟩ := bad
    unfold callerIndex parameter at hz
    omega
  · obtain ⟨z, hz⟩ := bad
    unfold callerIndex parameter at hz
    omega
  · have power : 64 ∣ 4 ^ (g + 11) :=
      (by decide : 64 ∣ 4 ^ 3).trans (Nat.pow_dvd_pow 4 (by omega))
    have residue : (4 ^ (g + 11) * w) % 64 = 0 :=
      Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_left power w)
    unfold caller callerIndex parameter at eq
    omega

#print axioms caller_gate
#print axioms helper_gate
#print axioms clock_one
#print axioms fee_shape
#print axioms caller_safe

end LinkedFloorArithmetic
