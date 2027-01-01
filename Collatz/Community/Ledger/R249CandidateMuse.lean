import Collatz.Community.Ledger.Row314SmallerTransfers

set_option maxRecDepth 10000
set_option maxHeartbeats 800000

/-!
# Caller-ray R249 candidate meetings exact (clock 38 / 44 / 6)

Family (caller ray R = 2809 + 16384w; source notes n-096999df8b by
@kelvinleung, verified in n-2d2c854656, and n-f4a8df4a85):
`B(w) = 59393722813804306 + 346266997912240128 * w`,
`c(w) = 3100412886994 + 18075490334784 * w`, `T = shortcutStep`. For every `w : ℕ`:

- `T^38 (B w) = c w` (`bOrb38`),
- `c w % 576 = 82` (`c_mod576`),
- `T^44 (9 * B w - 1) = T^6 (9 * c w - 1) = 35315640540917 + 205891132094649 * w`
  (`uOrb44`, `ucOrb6`, `meet`).

Method: all three orbits are affine in `w` with constant parity pattern
(the B-stride carries `2^44`, the c-stride `2^6`), proved via the landed
`shortcutIterate_add_pow` with kernel-checked seed orbits and slopes.
`c % 576 = 82` follows by factoring the c-stride as `576 * 31381059609`
(`Nat.add_mul_mod_self_left`) and kernel evaluation of the literal residue.

Serves `Row314Ray40ThreeGates.Remaining/open_steps_iff` toward
`noDivergentOrbit` and `noNontrivialCycle` (exact candidate meetings on
the R249 rerun target). Neither row-314 callback is discharged;
Source/rank/price links remain unproved.
-/

namespace CollatzConjecture.R249CandidateMuse

/-- Caller B on the R=2809+16384w ray. -/
def bOf (w : ℕ) : ℕ := 59393722813804306 + 346266997912240128 * w

/-- Candidate helper c(w) = T^38 (B w). -/
def cOf (w : ℕ) : ℕ := 3100412886994 + 18075490334784 * w

/-- Upper arm of B. -/
def uOf (w : ℕ) : ℕ := 9 * bOf w - 1

/-- Upper arm of c. -/
def ucOf (w : ℕ) : ℕ := 9 * cOf w - 1

theorem uOf_eq (w : ℕ) :
    uOf w = 534543505324238753 + 3116402981210161152 * w := by
  unfold uOf bOf; omega

theorem ucOf_eq (w : ℕ) :
    ucOf w = 27903715982945 + 162679413013056 * w := by
  unfold ucOf cOf; omega

theorem bOrb38 (w : ℕ) :
    shortcutStep^[38] (bOf w) = cOf w := by
  have e : bOf w = 59393722813804306 + 2 ^ 38 * (1259712 * w) := by unfold bOf; ring
  unfold cOf
  rw [e, shortcutIterate_add_pow,
    show shortcutStep^[38] 59393722813804306 = 3100412886994 by decide,
    show shortcutSlope 38 59393722813804306 = 14348907 by decide]
  ring

theorem uOrb44 (w : ℕ) :
    shortcutStep^[44] (uOf w) = 35315640540917 + 205891132094649 * w := by
  have e : uOf w = 534543505324238753 + 2 ^ 44 * (177147 * w) := by rw [uOf_eq]; ring
  rw [e, shortcutIterate_add_pow,
    show shortcutStep^[44] 534543505324238753 = 35315640540917 by decide,
    show shortcutSlope 44 534543505324238753 = 1162261467 by decide]
  ring

theorem ucOrb6 (w : ℕ) :
    shortcutStep^[6] (ucOf w) = 35315640540917 + 205891132094649 * w := by
  have e : ucOf w = 27903715982945 + 2 ^ 6 * (2541865828329 * w) := by rw [ucOf_eq]; ring
  rw [e, shortcutIterate_add_pow,
    show shortcutStep^[6] 27903715982945 = 35315640540917 by decide,
    show shortcutSlope 6 27903715982945 = 81 by decide]
  ring

theorem c_mod576 (w : ℕ) : cOf w % 576 = 82 := by
  unfold cOf
  have hB : (18075490334784 : ℕ) = 576 * 31381059609 := by norm_num
  rw [hB, mul_assoc, Nat.add_mul_mod_self_left]

theorem meet (w : ℕ) :
    shortcutStep^[44] (9 * bOf w - 1) = shortcutStep^[6] (9 * cOf w - 1) := by
  show shortcutStep^[44] (uOf w) = shortcutStep^[6] (ucOf w)
  rw [uOrb44, ucOrb6]

theorem candidate_meetings (w : ℕ) :
    shortcutStep^[38] (bOf w) = cOf w ∧ cOf w % 576 = 82 ∧
      shortcutStep^[44] (9 * bOf w - 1) = shortcutStep^[6] (9 * cOf w - 1) :=
  ⟨bOrb38 w, c_mod576 w, meet w⟩

#print axioms bOrb38
#print axioms c_mod576
#print axioms meet
#print axioms candidate_meetings

end CollatzConjecture.R249CandidateMuse
