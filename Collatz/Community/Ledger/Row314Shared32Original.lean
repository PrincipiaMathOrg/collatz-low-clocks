import Collatz.Community.Ledger.Row314RunOneSourceOriginalClient

namespace CollatzConjecture.Row314Shared32Original
open Row314CommonRank (Below parent)
open Row314RunOneSourceOriginalClient (Witness funded_of_witness selected_stock subray)

abbrev source (t : ℕ) := 104845689586796338 + 519400496868360192*t

/-- The three issuer tables cover the full original raw progression, including index zero. -/
theorem combine
    (exact32 : ∀ t : ℕ, Witness (104845689586796338 + 1038800993736720384*t))
    (exact33 : ∀ t : ℕ, Witness (1663047180191876914 + 2077601987473440768*t))
    (shared34 : ∀ t : ℕ, Witness (624246186455156530 + 2077601987473440768*t))
    (t : ℕ) : Witness (source t) := by
  by_cases even : t % 2 = 0
  · have e : source t = 104845689586796338 + 1038800993736720384*(t/2) := by
      unfold source
      omega
    rw [e]
    exact exact32 (t/2)
  · by_cases one : t % 4 = 1
    · have e : source t = 624246186455156530 + 2077601987473440768*(t/4) := by
        unfold source
        omega
      rw [e]
      exact shared34 (t/4)
    · have e : source t = 1663047180191876914 + 2077601987473440768*(t/4) := by
        unfold source
        omega
      rw [e]
      exact exact33 (t/4)

theorem original (offers : ∀ t, Witness (source t))
    {P : ℕ → Prop} (inv : ∀ x, P x ↔ P (shortcutStep x)) (n : ℕ)
    (prior : Below Row314CriticalOriginal.old P (3536083691794 + 4947802324992*n)) :
    ThreeLowPairRank.Q P (3536083691794 + 4947802324992*n) := by
  have eqn : 3536083691794 + 4947802324992*n = 82+576*(14923+16384*(374696+524288*n)) := by omega
  rw [eqn] at prior ⊢
  apply subray (r := 105832) (by decide +kernel) (by decide +kernel) (by decide +kernel) _ inv n prior
  intro h k hit
  have addr : parent h = source k := by unfold source; omega
  have price := selected_stock (105832 + 524288*k)
  have src : 273737926450+990677827584*(105832+524288*k) = source k := by unfold source; omega
  rw [src] at price
  exact funded_of_witness addr price (offers k)

#print axioms combine
#print axioms original
end CollatzConjecture.Row314Shared32Original
