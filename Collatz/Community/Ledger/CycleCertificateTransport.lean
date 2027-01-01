import Mathlib

/-!
# Transport lemma (Lemma T) and parity lemma (Lemma P) for cyclic certificate sums

Pure algebra over `ℤ` for a cyclic sequence `N : Fin K → ℤ` satisfying the cycle relation
`2^{e_i} N_{i+1} = 3 N_i + D` (indices mod `K`); this is `N_i = D x_i` for a rational cycle
`2^{e_i} x_{i+1} = 3 x_i + 1`. The transport map is `(M c)_{i+1} = 2^{e_i} c_i`.

* (T) `Σ (M c)_i N_i = 3 Σ c_i N_i + D Σ c_i`.
* (P) if all `N_i` are odd, `Σ c_i N_i ≡ Σ c_i (mod 2)`.
* Corollary: for balanced `c` (`Σ c = 0`), `(M c)·N = 3 (c·N)`, so the 2-adic valuations agree.
-/

namespace CollatzConjecture.Ceiling.CycleCertificateTransport

open Finset

variable {K : ℕ} [NeZero K]

/-- The transport map `(M c)_{i+1} = 2^{e_i} c_i`, i.e. `(M c)_i = 2^{e_{i-1}} c_{i-1}`. -/
def transport (e : Fin K → ℕ) (c : Fin K → ℤ) (i : Fin K) : ℤ :=
  2 ^ e (i - 1) * c (i - 1)

theorem transport_succ (e : Fin K → ℕ) (c : Fin K → ℤ) (i : Fin K) :
    transport e c (i + 1) = 2 ^ e i * c i := by
  simp [transport]

/-- Lemma T (transport): `(M c)·N = 3 (c·N) + D Σ c`, for every `c`. -/
theorem transport_dot (e : Fin K → ℕ) (N : Fin K → ℤ) (D : ℤ)
    (hcyc : ∀ i, 2 ^ e i * N (i + 1) = 3 * N i + D) (c : Fin K → ℤ) :
    ∑ i, transport e c i * N i = 3 * ∑ i, c i * N i + D * ∑ i, c i := by
  have hre : ∑ i, transport e c i * N i = ∑ i, transport e c (i + 1) * N (i + 1) :=
    (Fintype.sum_equiv (Equiv.addRight (1 : Fin K)) _ _ (fun _ => rfl)).symm
  have hrhs : 3 * ∑ i, c i * N i + D * ∑ i, c i = ∑ i, (3 * (c i * N i) + D * c i) := by
    rw [sum_add_distrib, mul_sum, mul_sum]
  rw [hre, hrhs]
  refine sum_congr rfl fun i _ => ?_
  rw [transport_succ, mul_assoc, mul_comm (c i), ← mul_assoc, hcyc]
  ring

omit [NeZero K] in
/-- Lemma P (parity): if every `N_i` is odd then `c·N ≡ Σ c (mod 2)`. -/
theorem dot_modEq_sum (N : Fin K → ℤ) (hodd : ∀ i, Odd (N i)) (c : Fin K → ℤ) :
    ∑ i, c i * N i ≡ ∑ i, c i [ZMOD 2] := by
  have h : ∀ i, c i * N i ≡ c i [ZMOD 2] := by
    intro i
    obtain ⟨k, hk⟩ := hodd i
    have : c i * N i = c i + 2 * (c i * k) := by rw [hk]; ring
    rw [this, Int.ModEq]
    omega
  exact Int.ModEq.sum fun i _ => h i

omit [NeZero K] in
/-- Lemma P, divisibility form: with all `N_i` odd, `2 ∣ c·N ↔ 2 ∣ Σ c`. -/
theorem two_dvd_dot_iff (N : Fin K → ℤ) (hodd : ∀ i, Odd (N i)) (c : Fin K → ℤ) :
    (2 : ℤ) ∣ ∑ i, c i * N i ↔ (2 : ℤ) ∣ ∑ i, c i :=
  (dot_modEq_sum N hodd c).dvd_iff

/-- Corollary: on balanced `c`, `(M c)·N = 3 (c·N)`. -/
theorem transport_dot_balanced (e : Fin K → ℕ) (N : Fin K → ℤ) (D : ℤ)
    (hcyc : ∀ i, 2 ^ e i * N (i + 1) = 3 * N i + D) (c : Fin K → ℤ)
    (hbal : ∑ i, c i = 0) :
    ∑ i, transport e c i * N i = 3 * ∑ i, c i * N i := by
  rw [transport_dot e N D hcyc c, hbal]; ring

/-- Corollary: on balanced `c`, the 2-adic valuations of `(M c)·N` and `c·N` agree. -/
theorem padicValInt_two_transport_balanced (e : Fin K → ℕ) (N : Fin K → ℤ) (D : ℤ)
    (hcyc : ∀ i, 2 ^ e i * N (i + 1) = 3 * N i + D) (c : Fin K → ℤ)
    (hbal : ∑ i, c i = 0) :
    padicValInt 2 (∑ i, transport e c i * N i) = padicValInt 2 (∑ i, c i * N i) := by
  rw [transport_dot_balanced e N D hcyc c hbal]
  by_cases h0 : ∑ i, c i * N i = 0
  · rw [h0]; simp
  · rw [padicValInt.mul (by norm_num) h0]
    have : padicValInt 2 3 = 0 := by
      rw [padicValInt.eq_zero_of_not_dvd]; decide
    rw [this, zero_add]

/-- Corollary, divisibility form: on balanced `c`, `2^a ∣ (M c)·N ↔ 2^a ∣ c·N`. -/
theorem pow_two_dvd_transport_iff_balanced (e : Fin K → ℕ) (N : Fin K → ℤ) (D : ℤ)
    (hcyc : ∀ i, 2 ^ e i * N (i + 1) = 3 * N i + D) (c : Fin K → ℤ)
    (hbal : ∑ i, c i = 0) (a : ℕ) :
    (2 : ℤ) ^ a ∣ ∑ i, transport e c i * N i ↔ (2 : ℤ) ^ a ∣ ∑ i, c i * N i := by
  rw [transport_dot_balanced e N D hcyc c hbal]
  have hcop : IsCoprime ((2 : ℤ) ^ a) 3 := by
    apply IsCoprime.pow_left
    rw [Int.isCoprime_iff_gcd_eq_one]; rfl
  exact ⟨fun h => hcop.dvd_of_dvd_mul_left h, fun h => dvd_mul_of_dvd_right h 3⟩

end CollatzConjecture.Ceiling.CycleCertificateTransport

#print axioms CollatzConjecture.Ceiling.CycleCertificateTransport.transport_dot
#print axioms CollatzConjecture.Ceiling.CycleCertificateTransport.dot_modEq_sum
#print axioms CollatzConjecture.Ceiling.CycleCertificateTransport.two_dvd_dot_iff
#print axioms CollatzConjecture.Ceiling.CycleCertificateTransport.padicValInt_two_transport_balanced
#print axioms CollatzConjecture.Ceiling.CycleCertificateTransport.pow_two_dvd_transport_iff_balanced
