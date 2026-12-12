import Collatz.Community.Ledger.TriplingPhysicalBitHorizonTail
import Mathlib

namespace CollatzConjecture.TriplingPhysicalBitHorizonRate
open Function Filter Topology
open CollatzConjecture.TriplingPhysicalBitHorizonWords
open CollatzConjecture.TriplingPhysicalBitHorizonCount
open CollatzConjecture.TriplingPhysicalBitHorizonSandwich
open CollatzConjecture.TriplingPhysicalBitHorizonLowerDensity
open CollatzConjecture.TriplingPhysicalBitHorizonTail
open Classical

/-! The physical density of mixed inverse returns through the original binary horizon, with the
power saving `N ^ (49/50)`, for both original upper endpoints `a ∈ {6, 9}`, `K = 196609`, every
progression `B = 10 + 144 * (r + q * n)` with `q ≥ 1`, and both wallets. The level is chosen with
`3 ^ (10 M) ≤ N ^ 9 < 3 ^ (10 (M + 1))`; the period error `3 ^ M ≤ N ^ (9/10)` then suffices and
the tail is controlled by `40 ^ 45 > 3 * 39 ^ 45` and `39 ^ 50 < 2 ^ 49 * 20 ^ 50`. -/

private theorem affine' (a r q m n : ℕ) (ap : 0 < a) :
    2 ^ m * (a * (10 + 144 * (r + q * n)) - 1)
      = 2 ^ m * (a * (10 + 144 * r) - 1) + 2 ^ m * (a * (144 * q)) * n := by
  have h1 : a * (10 + 144 * (r + q * n)) = a * (10 + 144 * r) + a * (144 * q) * n := by ring
  have h2 : 1 ≤ a * (10 + 144 * r) := Nat.mul_pos ap (by omega)
  have h3 : a * (10 + 144 * (r + q * n)) - 1 = (a * (10 + 144 * r) - 1) + a * (144 * q) * n := by
    rw [h1]; omega
  rw [h3]; ring

/-- Each word's actual residue on `n`: a word compatible at one parent `x₀` of the progression
is compatible exactly on the class of `x₀` modulo `3 ^ o / gcd (3 ^ o) (144 * a * q)`. -/
theorem cong_class {a q : ℕ} (r : ℕ) (ap : 0 < a) (w : List Bool) {x₀ : ℕ}
    (h₀ : cong a r q w x₀) (n : ℕ) :
    cong a r q w n ↔ n ≡ x₀ [MOD 3 ^ odds w / Nat.gcd (3 ^ odds w) (144 * a * q)] := by
  have form : ∀ k, cong a r q w k ↔
      2 ^ w.length * (a * (10 + 144 * r) - 1) + 2 ^ w.length * (a * (144 * q)) * k ≡
        offset w [MOD 3 ^ odds w] := by
    intro k
    show 2 ^ w.length * (a * (10 + 144 * (r + q * k)) - 1) ≡ offset w [MOD 3 ^ odds w] ↔ _
    rw [affine' a r q w.length k ap]
  have hg : Nat.gcd (3 ^ odds w) (2 ^ w.length * (a * (144 * q))) =
      Nat.gcd (3 ^ odds w) (144 * a * q) := by
    rw [Nat.Coprime.gcd_mul_left_cancel_right (a * (144 * q))
      (Nat.Coprime.pow w.length (odds w) (by decide : Nat.Coprime 2 3)),
      show a * (144 * q) = 144 * a * q by ring]
  rw [← hg]
  exact (form n).trans (one_class (by positivity) ((form x₀).mp h₀) n)

/-- Raising the level from `M` to `M'` adds at most the tail mass and a vanishing rounding term. -/
theorem lowDensity_step {a q : ℕ} (r : ℕ) (ap : 0 < a) (qp : 0 < q) {M M' : ℕ} (h : M ≤ M') :
    lowDensity a r q M' ≤ lowDensity a r q M
      + 40 * ((a * (144 * q) : ℕ) : ℝ) * (39 / 40 : ℝ) ^ (M + 1)
      + 39 / 19 * (13 / 20 : ℝ) ^ M' := by
  obtain ⟨J, rfl⟩ : ∃ J, M' = M + J := ⟨M' - M, by omega⟩
  have h1 := count_le_of_imp_or (lowAt a r q (M + J)) (lowAt a r q M) (highUpTo a r q M J) 0
    (fun n _ hl => by
      obtain ⟨w, hlen, hc, hg⟩ := hl
      by_cases hle : w.length ≤ M
      · exact Or.inl ⟨w, hle, hc, hg⟩
      · exact Or.inr ⟨w, by omega, hlen, hc,
          le_trans (Nat.le_mul_of_pos_left _ (Nat.mul_pos ap (by norm_num))) hg⟩) (3 ^ (M + J))
  have hper : Nat.count (lowAt a r q M) (3 ^ (M + J)) =
      3 ^ J * Nat.count (lowAt a r q M) (3 ^ M) := by
    rw [← count_period (lowAt a r q M) (3 ^ M) (lowAt_period r q ap M) (3 ^ J), ← pow_add,
      add_comm J M]
  have h1' : Nat.count (lowAt a r q (M + J)) (3 ^ (M + J)) ≤
      3 ^ J * Nat.count (lowAt a r q M) (3 ^ M) +
        Nat.count (highUpTo a r q M J) (3 ^ (M + J)) := by
    rw [← hper]; omega
  have h1R : (Nat.count (lowAt a r q (M + J)) (3 ^ (M + J)) : ℝ) ≤
      (3 : ℝ) ^ J * (Nat.count (lowAt a r q M) (3 ^ M) : ℝ) +
        (Nat.count (highUpTo a r q M J) (3 ^ (M + J)) : ℝ) := by
    exact_mod_cast h1'
  have h2 := highUpTo_count r ap qp M (3 ^ (M + J)) J
  have hG0 : (0 : ℝ) ≤ ((a * (144 * q) : ℕ) : ℝ) := Nat.cast_nonneg _
  unfold lowDensity dens
  generalize ((a * (144 * q) : ℕ) : ℝ) = G at h2 hG0 ⊢
  push_cast at h2 ⊢
  generalize (Nat.count (lowAt a r q (M + J)) (3 ^ (M + J)) : ℝ) = cJ at h1R ⊢
  generalize (Nat.count (lowAt a r q M) (3 ^ M) : ℝ) = c at h1R ⊢
  generalize (Nat.count (highUpTo a r q M J) (3 ^ (M + J)) : ℝ) = hh at h1R h2
  have hW : (3 : ℝ) ^ (M + J) = 3 ^ M * 3 ^ J := pow_add 3 M J
  have ey : (39 / 20 : ℝ) ^ (M + 1 + J) = (39 / 20) ^ (M + J) * (39 / 20) := by
    rw [show M + 1 + J = M + J + 1 by omega, pow_succ]
  have ez : (13 / 20 : ℝ) ^ (M + J) * (3 : ℝ) ^ (M + J) = (39 / 20) ^ (M + J) := by
    rw [← mul_pow]; norm_num
  have hx0 : (0 : ℝ) ≤ 3 ^ (M + J) * G * (40 * (39 / 40 : ℝ) ^ (M + 1 + J)) :=
    mul_nonneg (mul_nonneg (by positivity) hG0) (by positivity)
  have e1 : c / 3 ^ M * 3 ^ (M + J) = c * 3 ^ J := by
    rw [hW]; field_simp
  have expand : (c / 3 ^ M + 40 * G * (39 / 40 : ℝ) ^ (M + 1) + 39 / 19 * (13 / 20 : ℝ) ^ (M + J))
      * 3 ^ (M + J) = c * 3 ^ J + 40 * G * (39 / 40 : ℝ) ^ (M + 1) * 3 ^ (M + J)
        + 39 / 19 * (39 / 20 : ℝ) ^ (M + J) := by
    rw [add_mul, add_mul, e1, mul_assoc (39 / 19 : ℝ), ez]
  rw [div_le_iff₀ (by positivity), expand]
  rw [ey] at h2
  nlinarith [h1R, h2, hx0]

/-- The limit exceeds the level-`M` density by at most the tail mass `40 * G * (39/40)^(M+1)`. -/
theorem mu_le {a q : ℕ} (r : ℕ) (ap : 0 < a) (qp : 0 < q) (M : ℕ) :
    mu a r q ≤ lowDensity a r q M + 40 * ((a * (144 * q) : ℕ) : ℝ) * (39 / 40 : ℝ) ^ (M + 1) := by
  have ht : Tendsto (fun M' : ℕ => lowDensity a r q M
      + 40 * ((a * (144 * q) : ℕ) : ℝ) * (39 / 40 : ℝ) ^ (M + 1) + 39 / 19 * (13 / 20 : ℝ) ^ M')
      atTop (𝓝 (lowDensity a r q M
        + 40 * ((a * (144 * q) : ℕ) : ℝ) * (39 / 40 : ℝ) ^ (M + 1) + 39 / 19 * 0)) :=
    ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).const_mul
      (39 / 19 : ℝ)).const_add _
  have hle := le_of_tendsto_of_tendsto (mu_tendsto r q ap) ht
    (Filter.eventually_atTop.mpr ⟨M, fun M' h => lowDensity_step r ap qp h⟩)
  rw [mul_zero, add_zero] at hle
  exact hle

private theorem rpow_helper {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (h : x ^ 50 ≤ y ^ 49) :
    x ≤ y ^ ((49 : ℝ) / 50) := by
  have h1 : (x ^ 50) ^ (((50 : ℕ) : ℝ)⁻¹) = x := Real.pow_rpow_inv_natCast hx (by norm_num)
  have h2 : (y ^ 49) ^ (((50 : ℕ) : ℝ)⁻¹) = y ^ ((49 : ℝ) / 50) := by
    rw [← Real.rpow_natCast y 49, ← Real.rpow_mul hy]
    norm_num
  rw [← h1, ← h2]
  exact Real.rpow_le_rpow (by positivity) h (by positivity)

private theorem three_le : (3 : ℝ) ≤ (40 / 39 : ℝ) ^ 45 := by
  rw [div_pow, le_div_iff₀ (by positivity)]
  norm_num

private theorem pow_le_two : (39 / 20 : ℝ) ^ 50 ≤ (2 : ℝ) ^ 49 := by
  rw [div_pow, div_le_iff₀ (by positivity)]
  norm_num

private theorem choose_M (N : ℕ) (hN : 1 ≤ N) :
    ∃ M : ℕ, (3 ^ M) ^ 10 ≤ N ^ 9 ∧ N ^ 9 < (3 ^ (M + 1)) ^ 10 := by
  refine ⟨Nat.log 3 (N ^ 9) / 10, ?_, ?_⟩
  · have h1 : 3 ^ Nat.log 3 (N ^ 9) ≤ N ^ 9 := Nat.pow_log_le_self 3 (pow_ne_zero 9 (by omega))
    have h2 : (3 ^ (Nat.log 3 (N ^ 9) / 10)) ^ 10 ≤ 3 ^ Nat.log 3 (N ^ 9) := by
      rw [← pow_mul]
      exact Nat.pow_le_pow_right (by norm_num) (Nat.div_mul_le_self _ _)
    exact h2.trans h1
  · have h1 : N ^ 9 < 3 ^ (Nat.log 3 (N ^ 9) + 1) := Nat.lt_pow_succ_log_self (by norm_num) _
    have h2 : 3 ^ (Nat.log 3 (N ^ 9) + 1) ≤ (3 ^ (Nat.log 3 (N ^ 9) / 10 + 1)) ^ 10 := by
      rw [← pow_mul]
      exact Nat.pow_le_pow_right (by norm_num) (by omega)
    exact lt_of_lt_of_le h1 h2

set_option maxRecDepth 8000 in
set_option linter.constructorNameAsVariable false in
/-- Two-sided count with the power saving: both physical counts are within
`C * N ^ (49/50)` of `N * mu`. -/
theorem count_rate {a r q : ℕ} (ha : a = 6 ∨ a = 9) (hq : 1 ≤ q) :
    ∃ C : ℝ, ∀ N : ℕ, 1 ≤ N →
      (N : ℝ) * mu a r q - C * (N : ℝ) ^ ((49 : ℝ) / 50) ≤ (Nat.count (strictAt a r q) N : ℝ) ∧
      (Nat.count (strictAt a r q) N : ℝ) ≤ (Nat.count (weakAt a r q) N : ℝ) ∧
      (Nat.count (weakAt a r q) N : ℝ) ≤ (N : ℝ) * mu a r q + C * (N : ℝ) ^ ((49 : ℝ) / 50) := by
  have ap : 0 < a := by omega
  refine ⟨196610 + 40 * ((a * (144 * q) : ℕ) : ℝ)
    + 20 / 19 * (((4 * (10 + 144 * (r + q)) : ℕ) : ℝ)) ^ ((49 : ℝ) / 50), fun N hN => ?_⟩
  obtain ⟨M, hM1, hM2⟩ := choose_M N hN
  have hNR : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hN0 : (0 : ℝ) ≤ (N : ℝ) := by linarith
  have hM1R : ((3 : ℝ) ^ M) ^ 10 ≤ (N : ℝ) ^ 9 := by exact_mod_cast hM1
  have hM2R : (N : ℝ) ^ 9 < ((3 : ℝ) ^ (M + 1)) ^ 10 := by exact_mod_cast hM2
  -- the period error
  have b1 : (3 : ℝ) ^ M ≤ (N : ℝ) ^ ((49 : ℝ) / 50) := by
    refine rpow_helper (by positivity) hN0 ?_
    calc ((3 : ℝ) ^ M) ^ 50 = (((3 : ℝ) ^ M) ^ 10) ^ 5 := by ring
      _ ≤ ((N : ℝ) ^ 9) ^ 5 := pow_le_pow_left₀ (by positivity) hM1R 5
      _ = (N : ℝ) ^ 45 := by ring
      _ ≤ (N : ℝ) ^ 49 := pow_le_pow_right₀ hNR (by norm_num)
  -- the tail mass
  have b2 : (N : ℝ) * (39 / 40 : ℝ) ^ (M + 1) ≤ (N : ℝ) ^ ((49 : ℝ) / 50) := by
    refine rpow_helper (by positivity) hN0 ?_
    have hz3 : (3 : ℝ) ^ (M + 1) ≤ ((40 / 39 : ℝ) ^ (M + 1)) ^ 45 := by
      rw [pow_right_comm]
      exact pow_le_pow_left₀ (by norm_num) three_le (M + 1)
    have hN45 : (N : ℝ) ^ 45 < (((40 / 39 : ℝ) ^ (M + 1)) ^ 50) ^ 45 := by
      calc (N : ℝ) ^ 45 = ((N : ℝ) ^ 9) ^ 5 := by ring
        _ < (((3 : ℝ) ^ (M + 1)) ^ 10) ^ 5 := pow_lt_pow_left₀ hM2R (by positivity) (by norm_num)
        _ = ((3 : ℝ) ^ (M + 1)) ^ 50 := by ring
        _ ≤ (((40 / 39 : ℝ) ^ (M + 1)) ^ 45) ^ 50 := pow_le_pow_left₀ (by positivity) hz3 50
        _ = (((40 / 39 : ℝ) ^ (M + 1)) ^ 50) ^ 45 := pow_right_comm _ _ _
    have hNz : (N : ℝ) < ((40 / 39 : ℝ) ^ (M + 1)) ^ 50 := by
      by_contra hcon
      have hcon' : ((40 / 39 : ℝ) ^ (M + 1)) ^ 50 ≤ (N : ℝ) := not_lt.mp hcon
      have hpow := pow_le_pow_left₀ (by positivity) hcon' 45
      linarith
    have hxz : (40 / 39 : ℝ) ^ (M + 1) * (39 / 40 : ℝ) ^ (M + 1) = 1 := by
      rw [← mul_pow]; norm_num
    have hNx : (N : ℝ) * ((39 / 40 : ℝ) ^ (M + 1)) ^ 50 ≤ 1 := by
      calc (N : ℝ) * ((39 / 40 : ℝ) ^ (M + 1)) ^ 50
          ≤ ((40 / 39 : ℝ) ^ (M + 1)) ^ 50 * ((39 / 40 : ℝ) ^ (M + 1)) ^ 50 :=
            mul_le_mul_of_nonneg_right hNz.le (by positivity)
        _ = 1 := by rw [← mul_pow, hxz, one_pow]
    calc ((N : ℝ) * (39 / 40 : ℝ) ^ (M + 1)) ^ 50
        = (N : ℝ) ^ 49 * ((N : ℝ) * ((39 / 40 : ℝ) ^ (M + 1)) ^ 50) := by ring
      _ ≤ (N : ℝ) ^ 49 * 1 := mul_le_mul_of_nonneg_left hNx (by positivity)
      _ = (N : ℝ) ^ 49 := mul_one _
  -- the rounding of the tail words
  have h3N : 3 ^ M ≤ N := by
    by_contra! bad
    have t1 := Nat.pow_lt_pow_left bad (by norm_num : 10 ≠ 0)
    have t2 : N ^ 9 ≤ N ^ 10 := Nat.pow_le_pow_right hN (by norm_num)
    omega
  have hNB : N ≤ 10 + 144 * (r + q * N) := by
    have := Nat.le_mul_of_pos_left N hq
    omega
  have hMH : M ≤ (10 + 144 * (r + q * N)).log2 :=
    (Nat.le_log2 (by omega)).mpr
      (le_trans (Nat.pow_le_pow_left (by norm_num) M) (le_trans h3N hNB))
  have h2H : 2 ^ (10 + 144 * (r + q * N)).log2 ≤ 10 + 144 * (r + q * N) :=
    (Nat.le_log2 (by omega)).mp (Nat.le_refl _)
  have hBn : 10 + 144 * (r + q * N) ≤ (10 + 144 * (r + q)) * N := by
    have h1 : r ≤ r * N := Nat.le_mul_of_pos_right r hN
    have h2 : (10 + 144 * (r + q)) * N = 10 * N + 144 * (r * N) + 144 * (q * N) := by ring
    omega
  have up := weak_count_upper_explicit (r := r) ha hq M N
  have hexp : M + 1 + ((10 + 144 * (r + q * N)).log2 + 1 - M)
      = (10 + 144 * (r + q * N)).log2 + 2 := by omega
  rw [hexp] at up
  generalize (10 + 144 * (r + q * N)).log2 = H at up h2H
  have c2n : 2 ^ (H + 2) ≤ 4 * (10 + 144 * (r + q)) * N := by
    have e1 : 2 ^ (H + 2) = 4 * 2 ^ H := by ring
    have e2 : 4 * (10 + 144 * (r + q)) * N = 4 * ((10 + 144 * (r + q)) * N) := by ring
    omega
  have c2 : (2 : ℝ) ^ (H + 2) ≤ ((4 * (10 + 144 * (r + q)) : ℕ) : ℝ) * (N : ℝ) := by
    exact_mod_cast c2n
  have hβ : (0 : ℝ) ≤ ((4 * (10 + 144 * (r + q)) : ℕ) : ℝ) := Nat.cast_nonneg _
  have b3 : (39 / 20 : ℝ) ^ (H + 2) ≤
      (((4 * (10 + 144 * (r + q)) : ℕ) : ℝ)) ^ ((49 : ℝ) / 50) * (N : ℝ) ^ ((49 : ℝ) / 50) := by
    rw [← Real.mul_rpow hβ hN0]
    refine rpow_helper (by positivity) (mul_nonneg hβ hN0) ?_
    calc ((39 / 20 : ℝ) ^ (H + 2)) ^ 50 = ((39 / 20 : ℝ) ^ 50) ^ (H + 2) := pow_right_comm _ _ _
      _ ≤ ((2 : ℝ) ^ 49) ^ (H + 2) := pow_le_pow_left₀ (by positivity) pow_le_two _
      _ = ((2 : ℝ) ^ (H + 2)) ^ 49 := pow_right_comm _ _ _
      _ ≤ (((4 * (10 + 144 * (r + q)) : ℕ) : ℝ) * (N : ℝ)) ^ 49 :=
          pow_le_pow_left₀ (by positivity) c2 49
  have lo := strict_count_lower (r := r) ha hq M N
  have dle := lowDensity_le_mu a r q M
  have mle := mu_le r ap hq M
  have sw : (Nat.count (strictAt a r q) N : ℝ) ≤ (Nat.count (weakAt a r q) N : ℝ) := by
    have h : Nat.count (strictAt a r q) N ≤ Nat.count (weakAt a r q) N :=
      Nat.count_mono_left fun n _ hs => paidStrict_paid hs
    exact_mod_cast h
  have hG0 : (0 : ℝ) ≤ ((a * (144 * q) : ℕ) : ℝ) := Nat.cast_nonneg _
  have hP0 : (0 : ℝ) ≤ (N : ℝ) ^ ((49 : ℝ) / 50) := Real.rpow_nonneg hN0 _
  have hR0 : (0 : ℝ) ≤ (((4 * (10 + 144 * (r + q)) : ℕ) : ℝ)) ^ ((49 : ℝ) / 50) :=
    Real.rpow_nonneg hβ _
  generalize ((a * (144 * q) : ℕ) : ℝ) = G at up mle hG0 ⊢
  generalize (((4 * (10 + 144 * (r + q)) : ℕ) : ℝ)) ^ ((49 : ℝ) / 50) = R at b3 hR0 ⊢
  generalize (N : ℝ) ^ ((49 : ℝ) / 50) = P at b1 b2 b3 hP0 ⊢
  generalize (39 / 40 : ℝ) ^ (M + 1) = x at up mle b2
  generalize (39 / 20 : ℝ) ^ (H + 2) = y at up b3
  generalize (3 : ℝ) ^ M = t at up lo b1
  generalize lowDensity a r q M = d at up lo dle mle
  generalize mu a r q = m at dle mle ⊢
  generalize (Nat.count (strictAt a r q) N : ℝ) = s at lo sw ⊢
  generalize (Nat.count (weakAt a r q) N : ℝ) = wk at up sw ⊢
  generalize (N : ℝ) = n at hN0 b2 up lo ⊢
  have hNd : n * d ≤ n * m := mul_le_mul_of_nonneg_left dle hN0
  have hNm : n * m ≤ n * (d + 40 * G * x) := mul_le_mul_of_nonneg_left mle hN0
  have hG2 : 40 * G * (n * x) ≤ 40 * G * P := mul_le_mul_of_nonneg_left b2 (by positivity)
  have hRP : 0 ≤ R * P := mul_nonneg hR0 hP0
  have hGP : 0 ≤ G * P := mul_nonneg hG0 hP0
  refine ⟨?_, sw, ?_⟩
  · nlinarith [lo, hNm, hG2, b1, hRP, hGP]
  · nlinarith [up, hNd, hG2, b1, b3, hRP, hGP]

/-- The physical density theorem. For `a ∈ {6, 9}`, `K = 196609`, `r ≥ 0`, `q ≥ 1` and
`B(n) = 10 + 144 * (r + q * n)`, let `P(n)` say that some `y > 0` and `m ≤ ⌊log₂ B(n)⌋ + 1`
satisfy `K * y ≤ B(n)` and `T^[m] y = a * B(n) - 1`. Then there are `μ ∈ [0, 1]` and `C` with
`|#{n < N : P(n)} - N * μ| ≤ C * N ^ (49/50)` for every `N ≥ 1`; `μ` is the limit of the monotone
sequence of densities of the finite unions of paying word classes; the same `μ` and `C` serve the
strict wallet `K * y < B(n)`. -/
theorem physical_density {a r q : ℕ} (ha : a = 6 ∨ a = 9) (hq : 1 ≤ q) :
    ∃ μ C : ℝ, 0 ≤ μ ∧ μ ≤ 1 ∧ Monotone (lowDensity a r q) ∧
      Tendsto (lowDensity a r q) atTop (𝓝 μ) ∧
      ∀ N : ℕ, 1 ≤ N →
        |(Nat.count (fun n => ∃ y m, 0 < y ∧ m ≤ (10 + 144 * (r + q * n)).log2 + 1 ∧
            196609 * y ≤ 10 + 144 * (r + q * n) ∧
            shortcutStep^[m] y = a * (10 + 144 * (r + q * n)) - 1) N : ℝ) - (N : ℝ) * μ|
          ≤ C * (N : ℝ) ^ ((49 : ℝ) / 50) ∧
        |(Nat.count (fun n => ∃ y m, 0 < y ∧ m ≤ (10 + 144 * (r + q * n)).log2 + 1 ∧
            196609 * y < 10 + 144 * (r + q * n) ∧
            shortcutStep^[m] y = a * (10 + 144 * (r + q * n)) - 1) N : ℝ) - (N : ℝ) * μ|
          ≤ C * (N : ℝ) ^ ((49 : ℝ) / 50) := by
  obtain ⟨C, hC⟩ := count_rate (r := r) ha hq
  refine ⟨mu a r q, C, mu_nonneg a r q, mu_le_one a r q, lowDensity_mono r q (by omega),
    mu_tendsto r q (by omega), fun N hN => ?_⟩
  obtain ⟨h1, h2, h3⟩ := hC N hN
  have hw : Nat.count (fun n => ∃ y m, 0 < y ∧ m ≤ (10 + 144 * (r + q * n)).log2 + 1 ∧
      196609 * y ≤ 10 + 144 * (r + q * n) ∧
      shortcutStep^[m] y = a * (10 + 144 * (r + q * n)) - 1) N = Nat.count (weakAt a r q) N :=
    le_antisymm (Nat.count_mono_left fun n _ h => h) (Nat.count_mono_left fun n _ h => h)
  have hs : Nat.count (fun n => ∃ y m, 0 < y ∧ m ≤ (10 + 144 * (r + q * n)).log2 + 1 ∧
      196609 * y < 10 + 144 * (r + q * n) ∧
      shortcutStep^[m] y = a * (10 + 144 * (r + q * n)) - 1) N = Nat.count (strictAt a r q) N :=
    le_antisymm (Nat.count_mono_left fun n _ h => h) (Nat.count_mono_left fun n _ h => h)
  rw [hw, hs]
  constructor
  · rw [abs_le]; constructor <;> linarith
  · rw [abs_le]; constructor <;> linarith

#print axioms cong_class
#print axioms mu_le
#print axioms count_rate
#print axioms physical_density
end CollatzConjecture.TriplingPhysicalBitHorizonRate
