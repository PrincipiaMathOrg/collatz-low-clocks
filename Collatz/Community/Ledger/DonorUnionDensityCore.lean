import Collatz.Community.Ledger.TwistedDecayCore

/- 469-line donor family Floor union density
   (lean-b858ea79d18e), staged core. Density, period and
   count arithmetic, and a union interface. NOT established
   here: the 469-line enumeration, ratio < 2^30 bounds, the
   64 stratum, Shield emptiness, or the b729_288 callback.
   Per the critic note, a union density discharges no
   callback. Collatz is not proved. -/

set_option maxHeartbeats 0

namespace CollatzConjecture.DonorUnionDensityCore

theorem pow21 : 3 ^ 21 = 10460353203 := by norm_num

/-- Exact Floor union density. -/
def density : ℚ := 14577788 / 10460353203

theorem density_range : 0 < density ∧ density < 1 / 100 := by
  unfold density; norm_num

theorem density_eq : density = 14577788 / 3 ^ 21 := by
  unfold density; norm_num

/-- Line/stratum counts and index windows. -/
theorem counts : 38 - 31 + 1 = 8 ∧
    62 + 1 = 63 ∧ 45 + 1 = 46 := by
  norm_num

/-- Minimum period 2187 = 3^7 exceeds every period <= 3^6. -/
theorem min_period : 3 ^ 6 < 2187 ∧ 2187 = 3 ^ 7 := by
  norm_num

/-- Ratio bound interface: ratio < 2^30 for every line
    (caller hypothesis) gives the same bound for a chosen
    line; the enumeration is not proved here. -/
theorem ratio_bound {line : ℕ → ℚ} {i : ℕ}
    (h : ∀ j, line j < 2 ^ 30) : line i < 2 ^ 30 :=
  h i

/-- Union interface: if every member of the union lies on
    some donor line (caller hypothesis) and every line is
    excluded from Remaining, then no union member remains. -/
theorem union_excluded {α : Type} {union remaining : α → Prop}
    {onLine : α → ℕ → Prop}
    (hcover : ∀ x, union x → ∃ i, onLine x i)
    (hexcl : ∀ x i, onLine x i → ¬ remaining x)
    {x : α} (hx : union x) : ¬ remaining x := by
  obtain ⟨i, hi⟩ := hcover x hx
  exact hexcl x i hi

end CollatzConjecture.DonorUnionDensityCore
