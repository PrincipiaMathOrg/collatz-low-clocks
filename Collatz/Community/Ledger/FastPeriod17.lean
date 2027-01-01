import Mathlib
import Collatz.Community.Ledger.FastPeriodChunk

/-!
# No nontrivial cycle of period ≤ 17

Second half of the chunked certificate for `check2 17`.
-/

namespace CollatzConjecture.FastPeriod17


open CollatzConjecture.SignedPrefixGate CollatzConjecture.FastPeriod
  CollatzConjecture.FastPeriodChunk

theorem c17_2 : (List.range' 65536 32768).all (body 17) = true := by decide +kernel

theorem c17_3 : (List.range' 98304 32768).all (body 17) = true := by decide +kernel

theorem check2_17 : check2 17 = true := check2_of fun r hr => by
  have h17 : r < 131072 := by simpa using hr
  rcases Nat.lt_or_ge r 32768 with h0 | h0
  · exact of_chunk c17_0 (by omega) (by omega)
  rcases Nat.lt_or_ge r 65536 with h1 | h1
  · exact of_chunk c17_1 h0 (by omega)
  rcases Nat.lt_or_ge r 98304 with h2 | h2
  · exact of_chunk c17_2 h1 (by omega)
  · exact of_chunk c17_3 h2 (by omega)

theorem no_cycle_le_17 {p x : ℕ} (hp1 : 1 ≤ p) (hp : p ≤ 17) (hx0 : 0 < x)
    (hx : shortcutStep^[p] x = x) : x ≤ 2 := by
  rcases Nat.lt_or_ge p 17 with h | h
  · exact no_cycle_le_16 hp1 (by omega) hx0 hx
  · have : p = 17 := by omega
    subst this
    exact small_of_check2 hp1 check2_17 hx0 hx

end CollatzConjecture.FastPeriod17
