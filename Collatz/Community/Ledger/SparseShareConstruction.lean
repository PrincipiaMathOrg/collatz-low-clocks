import Collatz.Community.Ledger.TriplingFullHorizonBallotCensus
import Collatz.Community.Ledger.TriplingFullHorizonSparseOccupancy

/-! # Live sources in one residue class with a prescribed parity prefix

Findings note n-9044d722f8 (part lean-ae00542d3a0a), section 3 (B). The class is
`n ≡ 18464871 (mod 2^8 * 3^11)`: its members are the `4c - 1` for parents `c = 10 + 144k`
with `k ≡ 12374 (mod 3^9)` and `k ≡ 1 (mod 4)`; their first eight shortcut parities are
`11101111`.

`exists_class_live`: for every residue `x` whose first `m` parity prefixes satisfy
`2^j < 2 * 3^(odd count)`, some member of the class, with parameter in `[2^(m+33), 2^(m+34))`,
is live and continues after its eight forced steps with the first `m` parities of `x`.
The construction (forced prefix, prescribed word, 33 odd letters, CRT) is the one of
n-7713d80952 and n-60d84439a0; the prescribed middle word is what the counting needs. -/

namespace CollatzConjecture.SparseShare

open Function FullHorizonOccupancy

/-- An odd coefficient reaches the class of zero modulo a power of two. -/
theorem dyadic_dvd (a b k : ℕ) (ha : Odd a) : ∃ r < 2 ^ k, 2 ^ k ∣ b + a * r := by
  induction k with
  | zero => exact ⟨0, by simp, by simp⟩
  | succ k ih =>
    obtain ⟨r, hr, u, hu⟩ := ih
    rcases Nat.even_or_odd u with he | ho
    · obtain ⟨j, hj⟩ := he
      refine ⟨r, by rw [pow_succ]; omega, j, ?_⟩
      rw [hu, hj, pow_succ]
      ring
    · obtain ⟨j, hj⟩ := ho.add_odd ha
      refine ⟨r + 2 ^ k, by rw [pow_succ]; omega, j, ?_⟩
      calc
        b + a * (r + 2 ^ k) = (b + a * r) + 2 ^ k * a := by ring
        _ = 2 ^ k * (u + a) := by rw [hu]; ring
        _ = 2 ^ (k + 1) * j := by rw [hj, pow_succ]; ring

/-- An odd coefficient reaches every class modulo a power of two. -/
theorem dyadic_modEq (a b z k : ℕ) (ha : Odd a) :
    ∃ r < 2 ^ k, b + a * r ≡ z [MOD 2 ^ k] := by
  obtain ⟨c, hc⟩ : ∃ c, 2 ^ k = c + 1 := Nat.exists_eq_succ_of_ne_zero (by positivity)
  obtain ⟨r, hr, w, hw⟩ := dyadic_dvd a (b + z * c) k ha
  refine ⟨r, hr, ?_⟩
  have e : b + a * r + 2 ^ k * z = 2 ^ k * w + z := by
    rw [← hw, hc]
    ring
  have h1 : b + a * r + 2 ^ k * z ≡ b + a * r [MOD 2 ^ k] :=
    Nat.add_mul_mod_self_left _ _ _
  have h2 : 2 ^ k * w + z ≡ z [MOD 2 ^ k] := Nat.mul_add_mod _ _ _
  have h3 : b + a * r + 2 ^ k * z ≡ z [MOD 2 ^ k] := by
    rw [e]
    exact h2
  exact h1.symm.trans h3

theorem slope_103 : shortcutSlope 8 103 = 2187 := by decide

theorem prefix_103 : ∀ i ≤ 8, 2 ^ i ≤ shortcutSlope i 103 := by decide

/-- A prefix with `2^j < 2 * slope` loses at most a factor two. -/
theorem half_of_prefix {j x y : ℕ} (hxy : y ≡ x [MOD 2 ^ j])
    (hx : 2 ^ j < 2 * shortcutSlope j x) : y ≤ 2 * shortcutStep^[j] y := by
  have hs : shortcutSlope j y = shortcutSlope j x := slope_eq_of_modEq hxy
  have hb := shortcutSlope_mul_le_shortcutIterate j y
  rw [hs] at hb
  have h1 : (2 ^ j + 1) * y ≤ 2 ^ j * (2 * shortcutStep^[j] y) := by
    calc
      (2 ^ j + 1) * y ≤ (2 * shortcutSlope j x) * y := Nat.mul_le_mul_right y (by omega)
      _ = 2 * (shortcutSlope j x * y) := by ring
      _ ≤ 2 * (2 ^ j * shortcutStep^[j] y) := Nat.mul_le_mul_left 2 hb
      _ = 2 ^ j * (2 * shortcutStep^[j] y) := by ring
  have h2 : 2 ^ j * y ≤ 2 ^ j * (2 * shortcutStep^[j] y) :=
    (Nat.mul_le_mul_right y (Nat.le_succ _)).trans h1
  exact Nat.le_of_mul_le_mul_left h2 (by positivity)

set_option maxHeartbeats 1000000 in
/-- **Construction.** A live member of the class with the prescribed middle word. -/
theorem exists_class_live (m x : ℕ)
    (hx : ∀ j, 1 ≤ j → j ≤ m → 2 ^ j < 2 * shortcutSlope j x) :
    ∃ t, 2 ^ (m + 33) ≤ t ∧ t < 2 * 2 ^ (m + 33) ∧ Live (18464871 + 45349632 * t) ∧
      shortcutStep^[8] (18464871 + 45349632 * t) ≡ x [MOD 2 ^ m] := by
  obtain ⟨y0, hy0⟩ : ∃ y0, y0 = shortcutStep^[8] 18464871 := ⟨_, rfl⟩
  obtain ⟨A, hA⟩ : ∃ A, A = shortcutSlope 8 18464871 * 177147 := ⟨_, rfl⟩
  have hAodd : Odd A := by
    rw [hA, shortcutSlope_eq_three_pow]
    exact ((show Odd (3 : ℕ) by decide).pow).mul (by decide)
  obtain ⟨t1, ht1, h1⟩ := dyadic_modEq A y0 x m hAodd
  obtain ⟨y1, hy1⟩ : ∃ y1, y1 = y0 + A * t1 := ⟨_, rfl⟩
  rw [← hy1] at h1
  have hSodd : Odd (shortcutSlope m y1 * A) := by
    rw [shortcutSlope_eq_three_pow]
    exact ((show Odd (3 : ℕ) by decide).pow).mul hAodd
  obtain ⟨t2, ht2, h2⟩ :=
    dyadic_dvd (shortcutSlope m y1 * A) (shortcutStep^[m] y1 + 1) 33 hSodd
  obtain ⟨p, hp⟩ : ∃ p, p = 2 ^ m := ⟨_, rfl⟩
  have hp1 : 1 ≤ p := by rw [hp]; exact Nat.one_le_two_pow
  have hpow : 2 ^ (m + 33) = p * 8589934592 := by rw [hp, pow_add]; norm_num
  have ht2' : t2 < 8589934592 := lt_of_lt_of_eq ht2 (by norm_num)
  rw [← hp] at ht1
  obtain ⟨T, hT⟩ : ∃ T, T = t1 + p * (t2 + 8589934592) := ⟨_, rfl⟩
  have hmul : p * (t2 + 8589934592) = p * t2 + p * 8589934592 := Nat.mul_add _ _ _
  have hmono : p * t2 + p ≤ p * 8589934592 := by
    have := Nat.mul_le_mul_left p (show t2 + 1 ≤ 8589934592 by omega)
    rwa [Nat.mul_add, Nat.mul_one] at this
  have hTlo : p * 8589934592 ≤ T := by omega
  have hThi : T < 2 * (p * 8589934592) := by omega
  -- the eighth iterate
  have h8 : shortcutStep^[8] (18464871 + 45349632 * T) = y1 + 2 ^ m * (A * (t2 + 8589934592)) := by
    have e1 : 18464871 + 45349632 * T = 18464871 + 2 ^ 8 * (177147 * T) := by ring
    rw [e1, shortcutIterate_add_pow, ← hy0, hy1, hA, hT, hp]
    ring
  have hmod256 : 18464871 + 45349632 * T ≡ 103 [MOD 2 ^ 8] := by
    unfold Nat.ModEq
    omega
  have hclass : shortcutStep^[8] (18464871 + 45349632 * T) ≡ x [MOD 2 ^ m] := by
    rw [h8]
    exact (show y1 + 2 ^ m * (A * (t2 + 8589934592)) ≡ y1 [MOD 2 ^ m] from
      Nat.add_mul_mod_self_left _ _ _).trans h1
  have hdiv : 2 ^ 33 ∣ shortcutStep^[m + 8] (18464871 + 45349632 * T) + 1 := by
    rw [iterate_add_apply, h8, shortcutIterate_add_pow]
    have e2 : shortcutStep^[m] y1 + shortcutSlope m y1 * (A * (t2 + 8589934592)) + 1 =
        (shortcutStep^[m] y1 + 1 + shortcutSlope m y1 * A * t2) +
          2 ^ 33 * (shortcutSlope m y1 * A) := by ring
    rw [e2]
    exact Dvd.dvd.add h2 (dvd_mul_right _ _)
  have hn : 0 < 18464871 + 45349632 * T := by omega
  have hpre : ∀ i ≤ m + 8, 18464871 + 45349632 * T ≤
      shortcutStep^[i] (18464871 + 45349632 * T) := by
    intro i hi
    by_cases h8i : i ≤ 8
    · exact prefix_no_drop (hmod256.of_dvd (pow_dvd_pow 2 h8i)) (prefix_103 i h8i)
    · obtain ⟨j, rfl⟩ : ∃ j, i = j + 8 := ⟨i - 8, by omega⟩
      rw [iterate_add_apply]
      have hj : shortcutStep^[8] (18464871 + 45349632 * T) ≡ x [MOD 2 ^ j] :=
        hclass.of_dvd (pow_dvd_pow 2 (by omega))
      have hhalf := half_of_prefix hj (hx j (by omega) (by omega))
      have hfirst := shortcutSlope_mul_le_shortcutIterate 8 (18464871 + 45349632 * T)
      rw [slope_eq_of_modEq hmod256, slope_103] at hfirst
      omega
  have hsize : 18464871 + 45349632 * T < 2 ^ (m + 60) := by
    have e3 : 2 ^ (m + 60) = p * 8589934592 * 134217728 := by
      rw [hp, show m + 60 = m + 33 + 27 by omega, pow_add, pow_add]
      norm_num
    rw [e3]
    omega
  have hlog : Nat.log2 (18464871 + 45349632 * T) + 1 ≤ m + 8 + 33 + 19 := by
    have := (Nat.log2_lt (by omega)).2 hsize
    omega
  have hlive : Live (18464871 + 45349632 * T) :=
    And.intro hn (full_horizon_of_odd_tail hn hpre hdiv hlog (by norm_num))
  exact ⟨T, by rw [hpow]; exact hTlo, by rw [hpow]; exact hThi, hlive, hclass⟩

end CollatzConjecture.SparseShare
