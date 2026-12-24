import Collatz.Community.Ledger.StaticTemplateDichotomy

-- Candidate prefactor + congruence bound for merger shells (abstract core).
-- Exact rational constants from the part statement; template/word
-- identification and closure anti-concentration are explicit caller
-- hypotheses, NOT claimed. StepOnS/Q(B) and both open steps remain
-- open. Collatz not proved.

namespace CollatzConjecture.MergerShellPrefactor

/-- Unswapped candidate prefactor bound K_cand <= 1.28. -/
def kUnswapped : ℚ := 128 / 100

/-- Swapped candidate prefactor bound K_cand <= 0.11. -/
def kSwapped : ℚ := 11 / 100

/-- Congruence pass fraction bound 6.11/243 per split. -/
def congruenceBound : ℚ := 611 / 24300

/-- Tail bound constant for D >= 27: 0.0164. -/
def tailBound : ℚ := 164 / 10000

theorem kSwapped_lt_kUnswapped : kSwapped < kUnswapped := by
  norm_num [kSwapped, kUnswapped]

theorem congruenceBound_pos : 0 < congruenceBound := by
  norm_num [congruenceBound]

theorem congruenceBound_lt_one : congruenceBound < 1 := by
  norm_num [congruenceBound]

theorem tailBound_pos : 0 < tailBound := by norm_num [tailBound]

theorem tailBound_lt_one : tailBound < 1 := by norm_num [tailBound]

/-- Shell bound interface: candidate count bounded by
K * alphaMax / sqrtD * betaPow (caller quantities, sqrtD as a
positive caller denominator) and congruence fraction bounded by
611/24300 give the product shell bound. -/
theorem shell_bound {count alphaMax sqrtD betaPow fraction : ℚ}
    (hK : (0:ℚ) ≤ kUnswapped)
    (hcount : count ≤ kUnswapped * alphaMax / sqrtD * betaPow)
    (hfrac : fraction ≤ congruenceBound)
    (hfrac0 : 0 ≤ fraction)
    (hcount0 : 0 ≤ count) :
    count * fraction ≤
      (kUnswapped * alphaMax / sqrtD * betaPow) * congruenceBound := by
  apply mul_le_mul hcount hfrac hfrac0
  exact le_trans hcount0 hcount

/-- Swapped prefactor gives a strictly smaller shell bound whenever
the caller factor is positive. -/
theorem swapped_shell_lt {factor : ℚ} (hf : 0 < factor) :
    kSwapped * factor < kUnswapped * factor :=
  mul_lt_mul_of_pos_right kSwapped_lt_kUnswapped hf

/-- Tail interface: a caller tail quantity bounded by the exact
constant 164/10000 for D >= 27. -/
theorem tail_le {tail : ℚ} {D : ℕ} (hD : 27 ≤ D)
    (h : tail ≤ tailBound) : tail ≤ 164 / 10000 := h

end CollatzConjecture.MergerShellPrefactor
