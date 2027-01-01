import Collatz.Community.Ledger.PhaseSixCompactDefs

/-!
# Phase-six compact certificate: row 4

Part `lean-56fafdd2b4a0`. The kernel check of row 4 of the certificate of note `n-58bacb8fcf`
(the largest row), in eight blocks of 512 ratios. Used by `PhaseSixCompactCert`.
-/

namespace CollatzConjecture.PhaseSixCompactCert

theorem cover4_0 : coverRange 4 (ps 4) 512 (3 ^ (2 + 4096 * 0) % 131072) = true := by decide +kernel

theorem cover4_1 : coverRange 4 (ps 4) 512 (3 ^ (2 + 4096 * 1) % 131072) = true := by decide +kernel

theorem cover4_2 : coverRange 4 (ps 4) 512 (3 ^ (2 + 4096 * 2) % 131072) = true := by decide +kernel

theorem cover4_3 : coverRange 4 (ps 4) 512 (3 ^ (2 + 4096 * 3) % 131072) = true := by decide +kernel

theorem cover4_4 : coverRange 4 (ps 4) 512 (3 ^ (2 + 4096 * 4) % 131072) = true := by decide +kernel

theorem cover4_5 : coverRange 4 (ps 4) 512 (3 ^ (2 + 4096 * 5) % 131072) = true := by decide +kernel

theorem cover4_6 : coverRange 4 (ps 4) 512 (3 ^ (2 + 4096 * 6) % 131072) = true := by decide +kernel

theorem cover4_7 : coverRange 4 (ps 4) 512 (3 ^ (2 + 4096 * 7) % 131072) = true := by decide +kernel

theorem cover4 : ∀ c, c < 8 → coverRange 4 (ps 4) 512 (3 ^ (2 + 4096 * c) % 131072) = true := by
  intro c hc
  interval_cases c
  · exact cover4_0
  · exact cover4_1
  · exact cover4_2
  · exact cover4_3
  · exact cover4_4
  · exact cover4_5
  · exact cover4_6
  · exact cover4_7

end CollatzConjecture.PhaseSixCompactCert
