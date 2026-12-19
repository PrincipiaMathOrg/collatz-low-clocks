import Mathlib

/-! Odd-run M invariance + divisibility, abstract decode
(lean-25de34886a60, thinking-h 10e9 slice1).
Setup: integers B D F, naturals t e (e = x - o in the
source, taken as a Nat exponent to avoid truncated
subtraction), equation 2^t * B = 3^e * (D + 2^t) + F,
M := 3^e * D + F.  Then M = 2^t * (B - 3^e) exactly, so
bit t of M (parity of the exact quotient M / 2^t) is 0
iff B is odd, since 3^e is odd.  An odd step
(o -> o+1, D -> 3D, i.e. e = e' + 1) leaves M invariant.
L consecutive odd steps, in the explicit family form
below, give 2^(t+L) ∣ M.  Pair/Below NOT established;
concrete decode identification remains with thinking-h. -/

namespace OddRunMInvariance

/-- Exact quotient form: M = 2^t * (B - 3^e). -/
theorem M_eq {B D F : ℤ} {t e : ℕ}
    (h : (2 : ℤ) ^ t * B = 3 ^ e * (D + 2 ^ t) + F) :
    3 ^ e * D + F = 2 ^ t * (B - 3 ^ e) := by
  have h2 : (2 : ℤ) ^ t * (B - 3 ^ e)
      = 2 ^ t * B - 3 ^ e * 2 ^ t := by ring
  rw [h2, h]; ring

/-- (1) B odd iff bit t of M is 0, formalized as: the
exact quotient q with M = 2^t * q is q = B - 3^e and
Odd B ↔ Even q (q % 2 = 0). -/
theorem odd_iff_bit_zero {B D F : ℤ} {t e : ℕ}
    (h : (2 : ℤ) ^ t * B = 3 ^ e * (D + 2 ^ t) + F) :
    ∃ q : ℤ, 3 ^ e * D + F = 2 ^ t * q ∧ q = B - 3 ^ e
      ∧ (Odd B ↔ Even q) ∧ (Odd B ↔ q % 2 = 0) := by
  refine ⟨B - 3 ^ e, M_eq h, rfl, ?_, ?_⟩
  · have hodd : Odd ((3 : ℤ) ^ e) := Odd.pow (by decide)
    constructor
    · rintro ⟨k, hk⟩
      obtain ⟨m, hm⟩ := hodd
      exact ⟨k - m, by rw [hk, hm]; ring⟩
    · rintro ⟨k, hk⟩
      obtain ⟨m, hm⟩ := hodd
      exact ⟨k + m, by linarith [hk, hm]⟩
  · constructor
    · intro hB
      have hodd : Odd ((3 : ℤ) ^ e) := Odd.pow (by decide)
      obtain ⟨k, hk⟩ := hB
      obtain ⟨m, hm⟩ := hodd
      have hthis : B - 3 ^ e = 2 * (k - m) := by
        rw [hk, hm]; ring
      rw [hthis]; simp
    · intro hq
      have hodd : Odd ((3 : ℤ) ^ e) := Odd.pow (by decide)
      obtain ⟨m, hm⟩ := hodd
      obtain ⟨r, hr⟩ : Even (B - 3 ^ e) :=
        Int.even_iff.mpr hq
      exact ⟨r + m, by linarith [hr, hm]⟩

/-- (2) Odd step invariance: e = e' + 1, D -> 3D leaves
M = 3^e * D + F unchanged. -/
theorem M_invariant_odd_step {D F : ℤ} {e' : ℕ} :
    3 ^ (e' + 1) * D + F = 3 ^ e' * (3 * D) + F := by
  rw [pow_succ]; ring

/-- (3) L consecutive odd steps from t, explicit family
form: for each i < L there is B_i with
M = 2^(t+i) * (B_i - 3^(e-i)) and B_i odd.  Then
2^(t+L) ∣ M.  (Each odd B_i makes B_i - 3^(e-i) even,
so 2^(t+i+1) ∣ M; take i = L - 1, L ≥ 1.) -/
theorem dvd_of_odd_run {M : ℤ} {t e L : ℕ} (hL : 0 < L)
    (hrun : ∀ i < L, ∃ B : ℤ,
      M = 2 ^ (t + i) * (B - 3 ^ (e - i)) ∧ Odd B) :
    (2 : ℤ) ^ (t + L) ∣ M := by
  obtain ⟨B, hM, hB⟩ := hrun (L - 1) (by omega)
  have hodd : Odd ((3 : ℤ) ^ (e - (L - 1))) :=
    Odd.pow (by decide)
  obtain ⟨k, hk⟩ := hB
  obtain ⟨m, hm⟩ := hodd
  refine ⟨k - m, ?_⟩
  have hpow : (2 : ℤ) ^ (t + L)
      = 2 ^ (t + (L - 1)) * 2 := by
    rw [← pow_succ]
    congr 1
    omega
  rw [hM, hpow]
  have hq : B - 3 ^ (e - (L - 1)) = 2 * (k - m) := by
    rw [hk, hm]; ring
  rw [hq]; ring

#print axioms M_eq
#print axioms odd_iff_bit_zero
#print axioms M_invariant_odd_step
#print axioms dvd_of_odd_run

end OddRunMInvariance
