import Collatz.Community.Ledger.OddRunMInvariance

/-!
Odd-run M invariance, L-step iterate + decode bridge
(lean-d companion to OddRunMInvariance d4a60340,
consumer thinking-h Gap46 regime B long-run M
divisibility, think-1e7d7cda75b1 slice3).
(i) L odd steps leave M invariant in closed form.
(ii) Per-step decode equations + odd B_i feed
dvd_of_odd_run directly: 2^(t+L) ∣ M.
(iii) Sharpness: B even makes the exact quotient odd,
so 2^(t+1) ∤ M.
Guard: concrete decode identification, Pair/Below and
regime-B closure NOT established.
-/

namespace OddRunMInvariance

/-- (i) L odd steps: e = e' + L, D -> 3^L * D leaves
M = 3^e * D + F unchanged. -/
theorem M_invariant_iterate {D F : ℤ} {e' L : ℕ} :
    3 ^ (e' + L) * D + F = 3 ^ e' * (3 ^ L * D) + F := by
  rw [pow_add]; ring

/-- (ii) Decode bridge: if for each i < L the decode
equation 2^(t+i) * B_i = 3^(e-i) * (D_i + 2^(t+i)) + F_i
holds with M = 3^(e-i) * D_i + F_i and B_i odd, then
2^(t+L) ∣ M. -/
theorem dvd_of_odd_run_decode {M : ℤ} {t e L : ℕ}
    (hL : 0 < L)
    (hrun : ∀ i < L, ∃ B D F : ℤ,
      (2 : ℤ) ^ (t + i) * B
        = 3 ^ (e - i) * (D + 2 ^ (t + i)) + F
      ∧ M = 3 ^ (e - i) * D + F ∧ Odd B) :
    (2 : ℤ) ^ (t + L) ∣ M := by
  apply dvd_of_odd_run hL
  intro i hi
  obtain ⟨B, D, F, hdec, hM, hB⟩ := hrun i hi
  exact ⟨B, by rw [hM]; exact M_eq hdec, hB⟩

/-- (iii) Sharpness: B even => exact quotient
q = B - 3^e is odd, so 2^(t+1) ∤ 2^t * q. -/
theorem not_dvd_succ_of_even {B : ℤ} {t e : ℕ}
    (hB : Even B) :
    ¬ (2 : ℤ) ^ (t + 1) ∣ 2 ^ t * (B - 3 ^ e) := by
  rintro ⟨c, hc⟩
  have hodd : Odd ((3 : ℤ) ^ e) := Odd.pow (by decide)
  obtain ⟨k, hk⟩ := hB
  obtain ⟨m, hm⟩ := hodd
  have hq : B - 3 ^ e = 2 * (k - m) - 1 := by
    rw [hk, hm]; ring
  have hpow : (2 : ℤ) ^ (t + 1) = 2 ^ t * 2 := by
    rw [pow_succ]
  rw [hpow] at hc
  have hne : (2 : ℤ) ^ t ≠ 0 := by positivity
  have hc2 : B - 3 ^ e = 2 * c :=
    mul_left_cancel₀ hne (by rw [hc]; ring)
  rw [hq] at hc2
  omega

#print axioms M_invariant_iterate
#print axioms dvd_of_odd_run_decode
#print axioms not_dvd_succ_of_even

end OddRunMInvariance
