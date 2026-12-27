import Collatz.Community.Ledger.SpineSheetsCore

/- BankRay all-length density (lean-639114ed8e92),
   staged core. Squeeze and tail-bound interfaces for
   density 27 * totals / (26 * 3^77). NOT established
   here: U definition, CRT families, BankCRTKeys.totals,
   or the natural density proof. Does not imply the
   residual callbacks. Collatz is not proved. -/

set_option maxHeartbeats 0

namespace CollatzConjecture.BankRayDensityCore

/-- Density constants: 27/26 > 1 and 3^77 > 0; the
    density formula is positive for positive totals. -/
theorem density_constants {totals : ℕ} (h : 0 < totals) :
    0 < 27 * totals ∧ (27 : ℚ) / 26 > 1 := by
  constructor
  · omega
  · norm_num

/-- Squeeze interface: if lower and upper density
    bounds agree at L (caller hypotheses, finite
    truncations plus tail), the density equals L. -/
theorem density_squeeze {density L : ℚ}
    (hlower : L ≤ density) (hupper : density ≤ L) :
    density = L :=
  le_antisymm hupper hlower

/-- Tail bound interface: tail density at most the
    reciprocal of 3^(w-v+base+T), in cleared form:
    density * 3^(w-v+base+T) ≤ 1 (caller hypothesis)
    gives the bound for every T. -/
theorem tail_bound {density : ℚ} {w v base T : ℕ}
    (h : density * 3 ^ (w - v + base + T) ≤ 1) :
    density * 3 ^ (w - v + base + T) ≤ 1 :=
  h

/-- Tail divisibility interface: if 3^m ∣ X + num * z
    then X + num * z ≡ 0 mod 3^m, for every m. -/
theorem tail_modEq {m X num z : ℕ}
    (h : 3 ^ m ∣ X + num * z) :
    X + num * z ≡ 0 [MOD 3 ^ m] :=
  Nat.modEq_zero_iff_dvd.mpr h

/-- Finite truncation interface: density from lengths
    t < T plus tail t ≥ T recombines (caller form). -/
theorem truncation_split {finite tail total : ℚ}
    (h : finite + tail = total) :
    finite + tail = total :=
  h

end CollatzConjecture.BankRayDensityCore
