import Collatz.Community.Ledger.OddRunIterate

/-!
Odd-run exact 2-adic valuation + maximal run
(lean-d companion to OddRunIterate a373c1bf,
consumer thinking-h Gap46 regime B, think-1e7d7cda75b1).
(i) One decode step: 2^(t+1) divides M iff B is odd.
(ii) Even B: exact valuation t (2^t | M, 2^(t+1) ∤ M).
(iii) Maximal run: L >= 1 odd decode steps followed by
an even decode step at i = L give 2^(t+L) | M and
2^(t+L+1) ∤ M, so the run cannot be extended.
Guard: concrete decode identification, Pair/Below and
regime-B closure NOT established.
-/

namespace OddRunMInvariance

/-- (i) Decode step divisibility iff B odd. -/
theorem dvd_succ_iff_odd_of_decode {B D F : ℤ} {t e : ℕ}
    (h : (2 : ℤ) ^ t * B = 3 ^ e * (D + 2 ^ t) + F) :
    (2 : ℤ) ^ (t + 1) ∣ 3 ^ e * D + F ↔ Odd B := by
  rw [M_eq h]
  constructor
  · rintro ⟨c, hc⟩
    have hpow : (2 : ℤ) ^ (t + 1) = 2 ^ t * 2 := by
      rw [pow_succ]
    rw [hpow] at hc
    have hne : (2 : ℤ) ^ t ≠ 0 := by positivity
    have hq : B - 3 ^ e = 2 * c :=
      mul_left_cancel₀ hne (by rw [hc]; ring)
    have hodd : Odd ((3 : ℤ) ^ e) := Odd.pow (by decide)
    obtain ⟨m, hm⟩ := hodd
    exact ⟨c + m, by linarith [hq, hm]⟩
  · rintro ⟨k, hk⟩
    have hodd : Odd ((3 : ℤ) ^ e) := Odd.pow (by decide)
    obtain ⟨m, hm⟩ := hodd
    refine ⟨k - m, ?_⟩
    have hpow : (2 : ℤ) ^ (t + 1) = 2 ^ t * 2 := by
      rw [pow_succ]
    rw [hpow]
    have hq : B - 3 ^ e = 2 * (k - m) := by
      rw [hk, hm]; ring
    rw [hq]; ring

/-- (ii) Even B gives exact valuation t. -/
theorem exact_valuation_of_even_decode {B D F : ℤ} {t e : ℕ}
    (h : (2 : ℤ) ^ t * B = 3 ^ e * (D + 2 ^ t) + F)
    (hB : Even B) :
    (2 : ℤ) ^ t ∣ 3 ^ e * D + F
      ∧ ¬ (2 : ℤ) ^ (t + 1) ∣ 3 ^ e * D + F := by
  refine ⟨⟨B - 3 ^ e, M_eq h⟩, ?_⟩
  rw [M_eq h]
  exact not_dvd_succ_of_even hB

/-- (iii) Maximal odd run: L odd decode steps, then an
even decode step at i = L, pin the exact exponent t + L. -/
theorem maximal_odd_run {M : ℤ} {t e L : ℕ}
    (hL : 0 < L)
    (hrun : ∀ i < L, ∃ B D F : ℤ,
      (2 : ℤ) ^ (t + i) * B
        = 3 ^ (e - i) * (D + 2 ^ (t + i)) + F
      ∧ M = 3 ^ (e - i) * D + F ∧ Odd B)
    (hterm : ∃ B D F : ℤ,
      (2 : ℤ) ^ (t + L) * B
        = 3 ^ (e - L) * (D + 2 ^ (t + L)) + F
      ∧ M = 3 ^ (e - L) * D + F ∧ Even B) :
    (2 : ℤ) ^ (t + L) ∣ M
      ∧ ¬ (2 : ℤ) ^ (t + L + 1) ∣ M := by
  obtain ⟨B, D, F, hdec, hM, hB⟩ := hterm
  refine ⟨dvd_of_odd_run_decode hL hrun, ?_⟩
  have hnot := not_dvd_succ_of_even (t := t + L)
    (e := e - L) hB
  have hMeq : M = 2 ^ (t + L) * (B - 3 ^ (e - L)) := by
    rw [hM]; exact M_eq hdec
  rw [hMeq]
  have hsucc : t + L + 1 = (t + L) + 1 := by ring
  rw [hsucc]
  exact hnot

#print axioms dvd_succ_iff_odd_of_decode
#print axioms exact_valuation_of_even_decode
#print axioms maximal_odd_run

end OddRunMInvariance
