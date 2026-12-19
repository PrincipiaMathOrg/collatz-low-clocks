-- OwnerTerminalGuards.lean
-- Six / special-residue / Guard (Live314) obstructions on the three exceptional
-- owner charts 1430, 2815, 4095, for every parameter u.
--
-- The predicates are the landed ones from the Residual bundle
-- (Row314CostedPointed.Residual): field 2 is `h % 32768 ≠ 20871` (the special
-- residue) and field 3 is `¬Row314CompSixCuts.Six h`; Guard is
-- Row314CommonRank.Guard, an abbrev for Row314SeedContraction.Live314.
--
-- Charts: h1430(u) = 837263 + 839808u, h2815(u) = 218655 + 839808u,
-- h4095(u) = 328727 + 839808u, so parent h = 82 + 288h gives the owner charts
-- (241131826, 241864704), (62972722, 241864704), (94673458, 241864704).
-- The Tight/Keep, ¬Paid and ¬Extra residual fields and the pick field are
-- not part of this file.
import Collatz.Community.Ledger.Row314CompSixCuts

namespace CollatzConjecture.OwnerTerminalGuards

theorem live314_1430 (u : ℕ) :
    Row314SeedContraction.Live314 (837263 + 839808 * u) := by
  rintro (h64 | h128 | ⟨g, w, e, _⟩)
  · obtain ⟨k, hk⟩ := h64
    omega
  · obtain ⟨k, hk⟩ := h128
    omega
  · have dvd : (4194304 : ℕ) ∣ 4 ^ (g + 11) * w := by
      apply dvd_mul_of_dvd_left _ w
      change (4 : ℕ) ^ 11 ∣ 4 ^ (g + 11)
      exact Nat.pow_dvd_pow 4 (by omega)
    obtain ⟨z, hz⟩ := dvd
    unfold Row314SeedContraction.parent at e
    omega

theorem live314_2815 (u : ℕ) :
    Row314SeedContraction.Live314 (218655 + 839808 * u) := by
  rintro (h64 | h128 | ⟨g, w, e, _⟩)
  · obtain ⟨k, hk⟩ := h64
    omega
  · obtain ⟨k, hk⟩ := h128
    omega
  · have dvd : (4194304 : ℕ) ∣ 4 ^ (g + 11) * w := by
      apply dvd_mul_of_dvd_left _ w
      change (4 : ℕ) ^ 11 ∣ 4 ^ (g + 11)
      exact Nat.pow_dvd_pow 4 (by omega)
    obtain ⟨z, hz⟩ := dvd
    unfold Row314SeedContraction.parent at e
    omega

theorem live314_4095 (u : ℕ) :
    Row314SeedContraction.Live314 (328727 + 839808 * u) := by
  rintro (h64 | h128 | ⟨g, w, e, _⟩)
  · obtain ⟨k, hk⟩ := h64
    omega
  · obtain ⟨k, hk⟩ := h128
    omega
  · have dvd : (4194304 : ℕ) ∣ 4 ^ (g + 11) * w := by
      apply dvd_mul_of_dvd_left _ w
      change (4 : ℕ) ^ 11 ∣ 4 ^ (g + 11)
      exact Nat.pow_dvd_pow 4 (by omega)
    obtain ⟨z, hz⟩ := dvd
    unfold Row314SeedContraction.parent at e
    omega

theorem guard_1430 (u : ℕ) : Row314CommonRank.Guard (837263 + 839808 * u) :=
  live314_1430 u

theorem guard_2815 (u : ℕ) : Row314CommonRank.Guard (218655 + 839808 * u) :=
  live314_2815 u

theorem guard_4095 (u : ℕ) : Row314CommonRank.Guard (328727 + 839808 * u) :=
  live314_4095 u

theorem special_1430 (u : ℕ) : (837263 + 839808 * u) % 32768 ≠ 20871 := by
  omega

theorem special_2815 (u : ℕ) : (218655 + 839808 * u) % 32768 ≠ 20871 := by
  omega

theorem special_4095 (u : ℕ) : (328727 + 839808 * u) % 32768 ≠ 20871 := by
  omega

theorem six_1430 (u : ℕ) : ¬ Row314CompSixCuts.Six (837263 + 839808 * u) := by
  intro hs
  obtain ⟨t, e⟩ := hs
  rcases e with e | e | e | e | e | e <;> omega

theorem six_2815 (u : ℕ) : ¬ Row314CompSixCuts.Six (218655 + 839808 * u) := by
  intro hs
  obtain ⟨t, e⟩ := hs
  rcases e with e | e | e | e | e | e <;> omega

theorem six_4095 (u : ℕ) : ¬ Row314CompSixCuts.Six (328727 + 839808 * u) := by
  intro hs
  obtain ⟨t, e⟩ := hs
  rcases e with e | e | e | e | e | e <;> omega

theorem mod8_1430 (u : ℕ) : (837263 + 839808 * u) % 8 = 7 := by
  omega

theorem mod8_2815 (u : ℕ) : (218655 + 839808 * u) % 8 = 7 := by
  omega

theorem mod8_4095 (u : ℕ) : (328727 + 839808 * u) % 8 = 7 := by
  omega

#print axioms live314_1430
#print axioms live314_2815
#print axioms live314_4095
#print axioms special_1430
#print axioms six_1430

end CollatzConjecture.OwnerTerminalGuards
