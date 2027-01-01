import Collatz.Community.Ledger.TriplingNineStackedThree

/-!
# Clock-20 tariff iff (n-e7a5bef5c5)

Assembly: for the three crossed clock-20 rows, donor
`c = C + 3^13 * (q / 2^20)`, `q = 3^4215 * w`, `terminal v = 1 + 4^4215 * w`,
`old c < old (buyer v) ↔ Free c`. Plus the 20 paid / 44 charged unit phases.
-/

namespace CollatzConjecture.Ray40Clock20TariffPhases
open TriplingNineStackedThree (Free Bottom)
open private free_mod from Collatz.Community.Ledger.TriplingNineStackedThree

set_option exponentiation.threshold 30000
set_option maxRecDepth 50000
set_option maxHeartbeats 60000000

/-- The 20 paid (Free) unit phases mod 576. -/
theorem free_unit_phases {c : ℕ} (hc : c % 9 = 1) :
    Free c ↔ c % 576 ∈ [10, 46, 82, 91, 118, 154, 190, 235, 244, 298,
      334, 370, 379, 406, 442, 460, 478, 523, 532, 568] := by
  have finite : ∀ i : Fin 576, i.val % 9 = 1 →
      (Free i.val ↔ i.val ∈ [10, 46, 82, 91, 118, 154, 190, 235, 244, 298,
        334, 370, 379, 406, 442, 460, 478, 523, 532, 568]) := by decide +kernel
  have h := finite ⟨c % 576, Nat.mod_lt _ (by decide)⟩ (by have h9 : c % 576 % 9 = c % 9 := Nat.mod_mod_of_dvd c (by decide); exact h9.trans hc)
  rwa [free_mod] at h

/-- The 44 charged (non-Free) unit phases mod 576. -/
theorem charged_unit_phases {c : ℕ} (hc : c % 9 = 1) :
    ¬ Free c ↔ c % 576 ∈ [1, 19, 28, 37, 55, 64, 73, 100, 109, 127, 136, 145,
      163, 172, 181, 199, 208, 217, 226, 253, 262, 271, 280, 289, 307, 316,
      325, 343, 352, 361, 388, 397, 415, 424, 433, 451, 469, 487, 496, 505,
      514, 541, 550, 559] := by
  have finite : ∀ i : Fin 576, i.val % 9 = 1 →
      (¬ Free i.val ↔ i.val ∈ [1, 19, 28, 37, 55, 64, 73, 100, 109, 127, 136,
        145, 163, 172, 181, 199, 208, 217, 226, 253, 262, 271, 280, 289, 307,
        316, 325, 343, 352, 361, 388, 397, 415, 424, 433, 451, 469, 487, 496,
        505, 514, 541, 550, 559]) := by decide +kernel
  have h := finite ⟨c % 576, Nat.mod_lt _ (by decide)⟩ (by have h9 : c % 576 % 9 = c % 9 := Nat.mod_mod_of_dvd c (by decide); exact h9.trans hc)
  rwa [free_mod] at h


#print axioms free_unit_phases
#print axioms charged_unit_phases

end CollatzConjecture.Ray40Clock20TariffPhases
