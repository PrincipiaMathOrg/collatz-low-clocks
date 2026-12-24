import Mathlib

/- Two original Floor127 subclasses: h-congruence core.
Staged slice of lean-03a50c170f5d. The exact congruence
replay of ryansandford (note n-9e6c00dfdd), the catalogue
transports to b6561_858[12] / b2187_674[6], the fee-one
Floor identification in Row314MiddleFootprints, and the
Paid/Checked exclusions are NOT established here. This file
proves the exact arithmetic characterization the part
names: for C = 82 + 288 (127 + 288 t), the height
h = (C - 82) / 288 equals 127 + 288 t, and
h % 32768 = 13471 holds iff t % 1024 = 729 (since
288 t = 13344 mod 32768 iff 9 t = 417 mod 1024 iff
t = 729 mod 1024, as 9 * 569 = 1 mod 1024 and
417 * 569 = 729 mod 1024). Paired-clock offsets 27 -> 45
and 66 -> 84 both shift by 18.
Collatz is not proved; neither open step is discharged. -/

namespace CollatzConjecture.Floor127CongruenceCore

/-- Height extraction: C = 82 + 288 h with h = 127 + 288 t
gives (C - 82) / 288 = h exactly. -/
theorem height_of_C (t : ℕ) :
    (82 + 288 * (127 + 288 * t) - 82) / 288 = 127 + 288 * t := by
  omega

/-- Forward: h % 32768 = 13471 forces t % 1024 = 729. -/
theorem t_mod_of_h (t : ℕ)
    (h : (127 + 288 * t) % 32768 = 13471) :
    t % 1024 = 729 := by
  omega

/-- Backward: t % 1024 = 729 gives h % 32768 = 13471. -/
theorem h_of_t_mod (t : ℕ) (h : t % 1024 = 729) :
    (127 + 288 * t) % 32768 = 13471 := by
  omega

/-- The characterization as an iff. -/
theorem h_iff_t (t : ℕ) :
    (127 + 288 * t) % 32768 = 13471 ↔ t % 1024 = 729 :=
  ⟨t_mod_of_h t, h_of_t_mod t⟩

/-- Least representative: t = 729 gives h = 210079 and
h % 32768 = 13471. -/
theorem least_representative :
    127 + 288 * 729 = 210079 ∧ (210079 : ℕ) % 32768 = 13471 := by
  norm_num

/-- Paired clocks: both pairs shift by exactly 18. -/
theorem paired_clock_shifts :
    45 - 27 = 18 ∧ 84 - 66 = 18 := by norm_num

/-- Subclass moduli from the part are coprime to the
height modulus factors used here: 1594323 = 3^13 and
4782969 = 3^14, hence odd and coprime to 32768 = 2^15. -/
theorem subclass_moduli :
    1594323 = 3 ^ 13 ∧ 4782969 = 3 ^ 14 ∧
    Nat.Coprime 1594323 32768 ∧ Nat.Coprime 4782969 32768 := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩

end CollatzConjecture.Floor127CongruenceCore
