import Collatz.Community.Ledger.PhaseSixExponent

/-!
# Phase six: a cofactor `u ≡ 1 (mod 9)` in the band `(2^(4g-2), 2^(4g-1))` for every phase

Part `lean-56fafdd2b4a0` (notes `n-42e81f6f37`, `n-58bacb8fcf`). From `phaseSix_exponent_contact`:
the residue `b` of `w = 3^(a-9) u` modulo `2^K` is pulled back to a residue of `u` (3 is a unit),
joined with `u ≡ 1 (mod 9)` by the Chinese remainder theorem, and placed in the band, which is
wider than `2 * 9 * 2^23`. The direct contact persists from clock `K` to clock 23, and both
contacts hold for every `v ≡ u (mod 2^23)`.
-/

namespace CollatzConjecture.PhaseSixCompactCert

open Function TowerJumpIsCollatz

/-- A solution of `3^n c ≡ b (mod 2^K)`. -/
theorem pow_three_solve (n K b : ℕ) (hK : 1 ≤ K) : ∃ c, 3 ^ n * c % 2 ^ K = b % 2 ^ K := by
  have hco : Nat.Coprime (3 ^ n) (2 ^ K) := Nat.Coprime.pow n K (by norm_num)
  have h1 : 1 < 2 ^ K :=
    calc 1 < 2 ^ 1 := by norm_num
      _ ≤ 2 ^ K := Nat.pow_le_pow_right (by norm_num) hK
  obtain ⟨m, _, hm⟩ := Nat.exists_mul_mod_eq_one_of_coprime hco h1
  refine ⟨m * b, ?_⟩
  have e : 3 ^ n * (m * b) = 3 ^ n * m * b := by ring
  rw [e, Nat.mul_mod, hm, one_mul, Nat.mod_mod]

/-- Every residue class modulo `M` meets the open interval `(L, 2L)` when `2 M ≤ L`. -/
theorem band_pick (M L k : ℕ) (hM : 0 < M) (h : 2 * M ≤ L) :
    ∃ u, u % M = k % M ∧ L < u ∧ u < 2 * L := by
  have h1 := Nat.div_add_mod L M
  have h2 := Nat.mod_lt L hM
  have h3 : M * (L / M + 1) = M * (L / M) + M := by ring
  have h4 := Nat.mod_lt k hM
  refine ⟨k % M + M * (L / M + 1), ?_, ?_, ?_⟩
  · rw [Nat.add_mul_mod_self_left, Nat.mod_mod]
  · omega
  · omega

/-- A contact at clock `K` persists to every later clock. -/
theorem iterate_persist (f : ℕ → ℕ) (K n x y : ℕ) (hK : K ≤ n) (h : f^[K] x = f^[K] y) :
    f^[n] x = f^[n] y := by
  obtain ⟨d, rfl⟩ : ∃ d, n = d + K := ⟨n - K, by omega⟩
  rw [Function.iterate_add_apply, Function.iterate_add_apply, h]

/-- **A cofactor in the band for every phase.** For `g ≥ 8`, `r < 11` with `a = 11 g + 9 + r` even
there is `u ≡ 1 (mod 9)` with `2^(4g-2) < u < 2^(4g-1)` such that every `v ≡ u (mod 2^23)` has the
direct contact at clock 23, `T^23 (243 w - 1) = T^23 (w - 1)` for `w = 3^(a-9) v`, and (when
`Z = 3^(7g+3) v ≥ 2^17`) the terminal contact `T^(r+21) (16 x - 17) = T^(r+17) (27 x - 17)` at
`x = 2^r Z`. -/
theorem phaseSix_band_witness (g r : ℕ) (hg : 8 ≤ g) (hr : r < 11) (hpar : (g + r) % 2 = 1) :
    ∃ u, 2 ^ (4 * g - 2) < u ∧ u < 2 ^ (4 * g - 1) ∧ u % 9 = 1 ∧
      ∀ v, v % 2 ^ 23 = u % 2 ^ 23 →
        shortcutStep^[23] (243 * (3 ^ (11 * g + r) * v) - 1) =
            shortcutStep^[23] (3 ^ (11 * g + r) * v - 1) ∧
          (131072 ≤ 3 ^ (7 * g + 3) * v →
            shortcutStep^[r + 21] (16 * (2 ^ r * (3 ^ (7 * g + 3) * v)) - 17) =
              shortcutStep^[r + 17] (27 * (2 ^ r * (3 ^ (7 * g + 3) * v)) - 17)) := by
  obtain ⟨K, b, h1, h2, _, h4, hc⟩ := phaseSix_exponent_contact g r hr hpar
  obtain ⟨c, hc0⟩ := pow_three_solve (11 * g + r) K b (by omega)
  have hco : Nat.Coprime (2 ^ K) 9 := Nat.Coprime.pow_left K (by norm_num)
  obtain ⟨k, hk1, hk2⟩ := Nat.chineseRemainder hco c 1
  have hP : 2 ^ K ≤ 8388608 :=
    calc 2 ^ K ≤ 2 ^ 23 := Nat.pow_le_pow_right (by norm_num) h2
      _ = 8388608 := by norm_num
  have hPpos : 0 < 2 ^ K := pow_pos (by norm_num) K
  have hL : 268435456 ≤ 2 ^ (4 * g - 2) :=
    calc (268435456 : ℕ) = 2 ^ 28 := by norm_num
      _ ≤ 2 ^ (4 * g - 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hLL : 2 ^ (4 * g - 1) = 2 * 2 ^ (4 * g - 2) := by
    have e : 4 * g - 1 = (4 * g - 2) + 1 := by omega
    rw [e, pow_succ]; ring
  obtain ⟨P, hPd⟩ : ∃ P, P = 2 ^ K := ⟨_, rfl⟩
  obtain ⟨L, hLd⟩ : ∃ L, L = 2 ^ (4 * g - 2) := ⟨_, rfl⟩
  rw [← hPd] at hP hPpos hk1 hco
  rw [← hLd] at hL hLL ⊢
  obtain ⟨u, hu1, hu2, hu3⟩ := band_pick (P * 9) L k (by omega) (by omega)
  have hm : u ≡ k [MOD P * 9] := hu1
  refine ⟨u, hu2, by omega, ?_, ?_⟩
  · have h9 : u % 9 = 1 % 9 := (Nat.ModEq.of_mul_left P hm).trans hk2
    omega
  · intro v hv
    have hdv : 2 ^ K ∣ 2 ^ 23 := pow_dvd_pow 2 h2
    have hvK : v % 2 ^ K = u % 2 ^ K := by
      rw [← Nat.mod_mod_of_dvd v hdv, hv, Nat.mod_mod_of_dvd u hdv]
    have huK : u ≡ c [MOD P] := (Nat.ModEq.of_mul_right 9 hm).trans hk1
    rw [hPd] at huK
    have hvK' : v ≡ u [MOD 2 ^ K] := hvK
    have hvc : v ≡ c [MOD 2 ^ K] := hvK'.trans huK
    have e1 : 3 ^ (11 * g + r) * v ≡ 3 ^ (11 * g + r) * c [MOD 2 ^ K] :=
      Nat.ModEq.mul_left _ hvc
    have e2 : 3 ^ (11 * g + r) * v % 2 ^ K = 3 ^ (11 * g + r) * c % 2 ^ K := e1
    have hvb : 3 ^ (11 * g + r) * v % 2 ^ K = b := by
      rw [e2, hc0, Nat.mod_eq_of_lt h4]
    obtain ⟨hd, ht⟩ := hc v hvb
    exact ⟨iterate_persist _ K 23 _ _ h2 hd, ht⟩

/-- The same with the exponent `a = 11 g + 9 + r` written out: `w = 3^(a-9) v`. Every
`a = 806 + 54 s` is of this form with `g ≥ 72`. -/
theorem phaseSix_band_witness_exponent (a g r : ℕ) (ha : a % 2 = 0) (hag : a = 11 * g + 9 + r)
    (hr : r < 11) (hg : 8 ≤ g) :
    ∃ u, 2 ^ (4 * g - 2) < u ∧ u < 2 ^ (4 * g - 1) ∧ u % 9 = 1 ∧
      ∀ v, v % 2 ^ 23 = u % 2 ^ 23 →
        shortcutStep^[23] (243 * (3 ^ (a - 9) * v) - 1) = shortcutStep^[23] (3 ^ (a - 9) * v - 1) ∧
          (131072 ≤ 3 ^ (7 * g + 3) * v →
            shortcutStep^[r + 21] (16 * (2 ^ r * (3 ^ (7 * g + 3) * v)) - 17) =
              shortcutStep^[r + 17] (27 * (2 ^ r * (3 ^ (7 * g + 3) * v)) - 17)) := by
  have e : 11 * g + r = a - 9 := by omega
  have h := phaseSix_band_witness g r hg hr (by omega)
  rw [e] at h
  exact h

end CollatzConjecture.PhaseSixCompactCert
