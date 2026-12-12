import Collatz.Community.Ledger.PhaseSixCompactCert

/-!
# Phase-six contacts at every exponent `a = 11 g + 9 + r` (even `a`)

Part `lean-56fafdd2b4a0`, on top of `PhaseSixCompactCert` (certificate of note `n-58bacb8fcf`,
statements of note `n-42e81f6f37`). With `w = 3^(a-9) u` and `Z = 3^(7g+3) u`: for every `g` and
`r < 11` with `a = 11 g + 9 + r` even there is a residue `b` modulo `2^K`, `17 ≤ K ≤ 23`, such that
every `u` with `w ≡ b (mod 2^K)` has the direct contact `T^K (243 w - 1) = T^K (w - 1)` and, when
`Z ≥ 2^17`, the terminal contact `T^(r+21) (16 v - 17) = T^(r+17) (27 v - 17)` at `v = 2^r Z`.
-/

namespace CollatzConjecture.PhaseSixCompactCert

open Function

private theorem pow_mix (A E u : ℕ) : 3 * (3 ^ A * u) * 3 ^ E = 3 ^ (1 + A + E) * u := by
  rw [pow_add, pow_add, pow_one]; ring

/-- **Contacts at every even exponent `a = 11 g + 9 + r`.** The parity hypothesis `(g + r) % 2 = 1`
says that `a` is even. -/
theorem phaseSix_exponent_contact (g r : ℕ) (hr : r < 11) (hpar : (g + r) % 2 = 1) :
    ∃ K b, 17 ≤ K ∧ K ≤ 23 ∧ b % 2 = 1 ∧ b < 2 ^ K ∧
      ∀ u, 3 ^ (11 * g + r) * u % 2 ^ K = b →
        shortcutStep^[K] (243 * (3 ^ (11 * g + r) * u) - 1) =
            shortcutStep^[K] (3 ^ (11 * g + r) * u - 1) ∧
          (131072 ≤ 3 ^ (7 * g + 3) * u →
            shortcutStep^[r + 21] (16 * (2 ^ r * (3 ^ (7 * g + 3) * u)) - 17) =
              shortcutStep^[r + 17] (27 * (2 ^ r * (3 ^ (7 * g + 3) * u)) - 17)) := by
  obtain ⟨N, hN⟩ : ∃ N, N = 11 * g + 1 + r := ⟨_, rfl⟩
  obtain ⟨E, hE⟩ : ∃ E, E = 7 * g + 3 + 32767 * N := ⟨_, rfl⟩
  have hE8 : E % 8 = (6 + 3 * r) % 8 := by omega
  obtain ⟨K, b, h1, h2, h3, h4, hd, ht⟩ := phaseSix_orbit_contact r E hr hE8
  refine ⟨K, b, h1, h2, h3, h4, ?_⟩
  intro u hu
  obtain ⟨W, hW⟩ : ∃ W, W = 3 ^ (11 * g + r) * u := ⟨_, rfl⟩
  obtain ⟨Z, hZd⟩ : ∃ Z, Z = 3 ^ (7 * g + 3) * u := ⟨_, rfl⟩
  rw [← hW] at hu ⊢
  rw [← hZd]
  constructor
  · have hdm : W = b + 2 ^ K * (W / 2 ^ K) := by
      have h := Nat.mod_add_div W (2 ^ K)
      rw [hu] at h
      exact h.symm
    have hdW := hd (W / 2 ^ K)
    rw [← hdm] at hdW
    exact hdW
  · intro hZ
    obtain ⟨d, hKd⟩ : ∃ d, K = 17 + d := ⟨K - 17, by omega⟩
    have hdv : 131072 ∣ 2 ^ K := ⟨2 ^ d, by rw [hKd, pow_add]; norm_num⟩
    have hb17 : b % 131072 = W % 131072 := by
      rw [← hu]; exact Nat.mod_mod_of_dvd W hdv
    have m1 : 3 * b * 3 ^ E ≡ 3 * W * 3 ^ E [MOD 131072] :=
      (Nat.ModEq.mul_left 3 hb17).mul_right _
    have hx : 7 * g + 3 + 32768 * N = 1 + (11 * g + r) + E := by omega
    have e : 3 * W * 3 ^ E = 3 ^ (7 * g + 3 + 32768 * N) * u := by
      rw [hW, pow_mix, hx]
    have m2 : 3 ^ (7 * g + 3 + 32768 * N) * u ≡ 3 ^ (7 * g + 3) * u [MOD 131072] :=
      Nat.ModEq.mul_right u (pow_period_shift (7 * g + 3) N)
    rw [e] at m1
    have hmod : Z % 131072 = 3 * b * 3 ^ E % 131072 := by
      rw [hZd]; exact (m1.trans m2).symm
    have hZeq : Z = 131072 + 3 * b * 3 ^ E % 131072 + 131072 * (Z / 131072 - 1) := by
      have h := Nat.mod_add_div Z 131072
      omega
    have htZ := ht (Z / 131072 - 1)
    rw [← hZeq] at htZ
    exact htZ

end CollatzConjecture.PhaseSixCompactCert
