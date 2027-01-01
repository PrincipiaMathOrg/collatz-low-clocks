import Mathlib
import Collatz.Community.Ledger.FastPeriod18a
import Collatz.Community.Ledger.FastPeriod18b
import Collatz.Community.Ledger.FastPeriod18c
import Collatz.Community.Ledger.FastPeriod18d
import Collatz.Community.Ledger.FastPeriod18e
import Collatz.Community.Ledger.FastPeriod18f
import Collatz.Community.Ledger.FastPeriod17

/-!
# No nontrivial cycle of period ≤ 18

Assembly of the chunk certificates for `check2 18`.
-/

namespace CollatzConjecture.FastPeriod18

open CollatzConjecture.SignedPrefixGate CollatzConjecture.FastPeriod
  CollatzConjecture.FastPeriodChunk CollatzConjecture.FastPeriod18a
  CollatzConjecture.FastPeriod18b CollatzConjecture.FastPeriod18c CollatzConjecture.FastPeriod18d
  CollatzConjecture.FastPeriod18e CollatzConjecture.FastPeriod18f

theorem check2_18 : check2 18 = true := check2_of fun r hr => by
  have h18 : r < 262144 := by simpa using hr
  rcases Nat.lt_or_ge r 32768 with h0 | h0
  · exact of_chunk c18_0 (by omega) (by omega)
  rcases Nat.lt_or_ge r 65536 with h1 | h1
  · exact of_chunk c18_1 h0 (by omega)
  rcases Nat.lt_or_ge r 98304 with h2 | h2
  · exact of_chunk c18_2 h1 (by omega)
  rcases Nat.lt_or_ge r 131072 with h3 | h3
  · exact of_chunk c18_3 h2 (by omega)
  rcases Nat.lt_or_ge r 163840 with h4 | h4
  · exact of_chunk c18_4 h3 (by omega)
  rcases Nat.lt_or_ge r 196608 with h5 | h5
  · exact of_chunk c18_5 h4 (by omega)
  rcases Nat.lt_or_ge r 212992 with h6' | h6'
  · exact of_chunk c18_6 h5 (by omega)
  rcases Nat.lt_or_ge r 229376 with h6 | h6
  · exact of_chunk c18_6b h6' (by omega)
  · exact of_chunk c18_7 h6 (by omega)

theorem no_cycle_le_18 {p x : ℕ} (hp1 : 1 ≤ p) (hp : p ≤ 18) (hx0 : 0 < x)
    (hx : shortcutStep^[p] x = x) : x ≤ 2 := by
  rcases Nat.lt_or_ge p 18 with h | h
  · exact FastPeriod17.no_cycle_le_17 hp1 (by omega) hx0 hx
  · have : p = 18 := by omega
    subst this
    exact small_of_check2 hp1 check2_18 hx0 hx

end CollatzConjecture.FastPeriod18
