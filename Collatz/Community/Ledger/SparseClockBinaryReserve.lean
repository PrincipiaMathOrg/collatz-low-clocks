import Collatz.Ledger.ShortcutDualFlux
import Mathlib


namespace CollatzConjecture
namespace SparseClockBinaryReserve

/-! ## One-step lemmas, from the public dual-parent characterisation of `shortcutStep`.
No foreign definition is unfolded anywhere in this file. -/

private theorem stepEven (n k : ℕ) (h : n = 2 * k) : shortcutStep n = k :=
  shortcutStep_eq_iff_dual_parents.2 (Or.inl h)

private theorem stepOdd (n k m : ℕ) (h : n = 2 * k + 1) (hm : 3 * k + 2 = m) :
    shortcutStep n = m :=
  shortcutStep_eq_iff_dual_parents.2 (Or.inr ⟨by omega, by omega⟩)

/-- One shortcut step never loses more than a factor two. -/
private theorem le_two_mul_step (n : ℕ) : n ≤ 2 * shortcutStep n := by
  rcases shortcutStep_eq_iff_dual_parents.1 (rfl : shortcutStep n = shortcutStep n) with
    h | ⟨-, h⟩
  · omega
  · omega

/-- The halving reserve: `k` steps cannot divide a point by more than `2 ^ k`. -/
private theorem le_two_pow_mul_iterate (k : ℕ) : ∀ n : ℕ, n ≤ 2 ^ k * shortcutStep^[k] n := by
  induction k with
  | zero => intro n; simp
  | succ k ih =>
      intro n
      have h1 : n ≤ 2 * shortcutStep n := le_two_mul_step n
      have h2 : shortcutStep n ≤ 2 ^ k * shortcutStep^[k] (shortcutStep n) := ih (shortcutStep n)
      have h3 : (2:ℕ) * (2 ^ k * shortcutStep^[k] (shortcutStep n))
          = 2 ^ (k + 1) * shortcutStep^[k + 1] n := by
        rw [Function.iterate_succ_apply]; ring
      omega

/-- The long odd run `2 ^ h * m - 1 ↦ 3 ^ h * m - 1`, proved inline from `stepOdd`
so that the import surface stays at one module. -/
private theorem oddRun : ∀ (h m : ℕ), 0 < m → shortcutStep^[h] (2 ^ h * m - 1) = 3 ^ h * m - 1 := by
  intro h
  induction h with
  | zero => intro m _; simp
  | succ h ih =>
      intro m hm
      obtain ⟨A, hA⟩ : ∃ A, 2 ^ h * m = A := ⟨_, rfl⟩
      have hApos : 0 < A := by rw [← hA]; positivity
      have e1 : (2:ℕ) ^ (h + 1) * m = 2 * A := by rw [← hA]; ring
      have e2 : (2:ℕ) ^ h * (3 * m) = 3 * A := by rw [← hA]; ring
      have hstep : shortcutStep (2 ^ (h + 1) * m - 1) = 2 ^ h * (3 * m) - 1 :=
        stepOdd _ (A - 1) _ (by omega) (by omega)
      rw [Function.iterate_succ_apply, hstep, ih (3 * m) (by omega)]
      have e3 : (3:ℕ) ^ h * (3 * m) = 3 ^ (h + 1) * m := by ring
      rw [e3]

/-! ## The forced six-step head of the family. -/

private theorem sixSteps (R : ℕ) : shortcutStep^[6] (39 + 576 * R) = 152 + 2187 * R := by
  have s1 : shortcutStep (39 + 576 * R) = 59 + 864 * R :=
    stepOdd _ (19 + 288 * R) _ (by ring) (by ring)
  have s2 : shortcutStep (59 + 864 * R) = 89 + 1296 * R :=
    stepOdd _ (29 + 432 * R) _ (by ring) (by ring)
  have s3 : shortcutStep (89 + 1296 * R) = 134 + 1944 * R :=
    stepOdd _ (44 + 648 * R) _ (by ring) (by ring)
  have s4 : shortcutStep (134 + 1944 * R) = 67 + 972 * R := stepEven _ _ (by ring)
  have s5 : shortcutStep (67 + 972 * R) = 101 + 1458 * R :=
    stepOdd _ (33 + 486 * R) _ (by ring) (by ring)
  have s6 : shortcutStep (101 + 1458 * R) = 152 + 2187 * R :=
    stepOdd _ (50 + 729 * R) _ (by ring) (by ring)
  show shortcutStep (shortcutStep (shortcutStep (shortcutStep (shortcutStep
    (shortcutStep (39 + 576 * R)))))) = 152 + 2187 * R
  rw [s1, s2, s3, s4, s5, s6]

private theorem sixPrefix (R : ℕ) : ∀ j, j ≤ 6 → 39 + 576 * R ≤ shortcutStep^[j] (39 + 576 * R) := by
  have s1 : shortcutStep (39 + 576 * R) = 59 + 864 * R :=
    stepOdd _ (19 + 288 * R) _ (by ring) (by ring)
  have s2 : shortcutStep (59 + 864 * R) = 89 + 1296 * R :=
    stepOdd _ (29 + 432 * R) _ (by ring) (by ring)
  have s3 : shortcutStep (89 + 1296 * R) = 134 + 1944 * R :=
    stepOdd _ (44 + 648 * R) _ (by ring) (by ring)
  have s4 : shortcutStep (134 + 1944 * R) = 67 + 972 * R := stepEven _ _ (by ring)
  have s5 : shortcutStep (67 + 972 * R) = 101 + 1458 * R :=
    stepOdd _ (33 + 486 * R) _ (by ring) (by ring)
  have s6 : shortcutStep (101 + 1458 * R) = 152 + 2187 * R :=
    stepOdd _ (50 + 729 * R) _ (by ring) (by ring)
  intro j hj
  interval_cases j
  · simp
  · show 39 + 576 * R ≤ shortcutStep (39 + 576 * R)
    rw [s1]; omega
  · show 39 + 576 * R ≤ shortcutStep (shortcutStep (39 + 576 * R))
    rw [s1, s2]; omega
  · show 39 + 576 * R ≤ shortcutStep (shortcutStep (shortcutStep (39 + 576 * R)))
    rw [s1, s2, s3]; omega
  · show 39 + 576 * R ≤ shortcutStep (shortcutStep (shortcutStep (shortcutStep (39 + 576 * R))))
    rw [s1, s2, s3, s4]; omega
  · show 39 + 576 * R ≤ shortcutStep (shortcutStep (shortcutStep (shortcutStep
      (shortcutStep (39 + 576 * R)))))
    rw [s1, s2, s3, s4, s5]; omega
  · show 39 + 576 * R ≤ shortcutStep (shortcutStep (shortcutStep (shortcutStep
      (shortcutStep (shortcutStep (39 + 576 * R))))))
    rw [s1, s2, s3, s4, s5, s6]; omega

/-! ## The two purely arithmetic cores. -/

/-- The single size inequality the binary reserve needs. -/
private theorem sizeCore (n P D g s : ℕ) (hP : 1 ≤ P) (hg : 1 ≤ g) (hs1 : 1 ≤ s)
    (hs2 : s ≤ 486 * g) (hD : 256 * g * P ≤ D) (hn : 27 * n + 35 = 64 * (P * s)) :
    n ^ 2 + 32 * P ≤ 288 * (P * (D * s)) := by
  have hM : 1 ≤ g * (P * s) := Nat.one_le_iff_ne_zero.2 (by positivity)
  have a1 : 729 * n ^ 2 ≤ 1990656 * (g * (P * (P * s))) := by
    have h := Nat.pow_le_pow_left (show 27 * n ≤ 64 * (P * s) by omega) 2
    calc 729 * n ^ 2 = (27 * n) ^ 2 := by ring
      _ ≤ (64 * (P * s)) ^ 2 := h
      _ = 4096 * (P * (P * s)) * s := by ring
      _ ≤ 4096 * (P * (P * s)) * (486 * g) := Nat.mul_le_mul (le_refl _) hs2
      _ = 1990656 * (g * (P * (P * s))) := by ring
  have a2 : P ≤ g * (P * (P * s)) := by
    calc P = P * 1 := by ring
      _ ≤ P * (g * (P * s)) := Nat.mul_le_mul (le_refl _) hM
      _ = g * (P * (P * s)) := by ring
  have a3 : 256 * (g * (P * (P * s))) ≤ P * (D * s) := by
    calc 256 * (g * (P * (P * s))) = P * (256 * g * P * s) := by ring
      _ ≤ P * (D * s) := Nat.mul_le_mul (le_refl _) (Nat.mul_le_mul hD (le_refl s))
  have final : 729 * (n ^ 2 + 32 * P) ≤ 729 * (288 * (P * (D * s))) := by
    have e : 729 * (288 * (P * (D * s))) = 209952 * (P * (D * s)) := by ring
    rw [e]
    linarith
  exact Nat.le_of_mul_le_mul_left final (by norm_num)

/-- Turning the size inequality into the reserve inequality at a given halving depth. -/
private theorem reserveCore (N P D Z s : ℕ) (hP : 1 ≤ P)
    (hpow : 64 * (P * Z) ≤ 2 * N)
    (hkey : N ^ 2 + 32 * P ≤ 288 * (P * (D * s))) :
    Z * N + 1 ≤ 9 * (D * s) := by
  have h1 : 32 * (P * Z) ≤ N := by omega
  have h2 : 32 * P * (Z * N) ≤ N * N := by
    calc 32 * P * (Z * N) = 32 * (P * Z) * N := by ring
      _ ≤ N * N := Nat.mul_le_mul h1 (le_refl N)
  have h3 : 32 * P * (Z * N + 1) ≤ 32 * P * (9 * (D * s)) := by
    calc 32 * P * (Z * N + 1) = 32 * P * (Z * N) + 32 * P := by ring
      _ ≤ N * N + 32 * P := by omega
      _ = N ^ 2 + 32 * P := by ring
      _ ≤ 288 * (P * (D * s)) := hkey
      _ = 32 * P * (9 * (D * s)) := by ring
  exact Nat.le_of_mul_le_mul_left h3 (by omega)

/-! ## The nonfalling prefix. -/

/-- With `L` any level satisfying `256 * 3 ^ H * 2 ^ L ≤ 3 ^ L`, `r` in the binary window
`[2 ^ L, 2 ^ (L+1))` carrying the dyadic condition `2 ^ L ∣ 17 + 3 ^ (H+5) * r`, and
`n = 39 + 576 * 3 ^ H * r`, the shortcut orbit of `n` never falls below `n` for the first
`Nat.log2 n + 1` steps. -/
theorem reserve_nonfalling (H L r n : ℕ)
    (hL : 256 * 3 ^ H * 2 ^ L ≤ 3 ^ L)
    (hr1 : 2 ^ L ≤ r) (hr2 : r < 2 ^ (L + 1))
    (hdvd : 2 ^ L ∣ 17 + 3 ^ (H + 5) * r)
    (hn : n = 39 + 576 * 3 ^ H * r) :
    ∀ j, j ≤ Nat.log2 n + 1 → n ≤ shortcutStep^[j] n := by
  obtain ⟨g, hg⟩ : ∃ g, (3:ℕ) ^ H = g := ⟨_, rfl⟩
  obtain ⟨R, hR⟩ : ∃ R, g * r = R := ⟨_, rfl⟩
  have hg1 : 1 ≤ g := by rw [← hg]; exact Nat.one_le_pow _ _ (by norm_num)
  have hP1 : 1 ≤ (2:ℕ) ^ L := Nat.one_le_pow _ _ (by norm_num)
  have hnR : n = 39 + 576 * R := by rw [hn, ← hR, ← hg]; ring
  -- the dyadic datum
  obtain ⟨s, hs⟩ := hdvd
  have hsR : 17 + 243 * R = 2 ^ L * s := by
    rw [← hs, ← hR, ← hg]; ring
  have hs1 : 1 ≤ s := by
    rcases Nat.eq_zero_or_pos s with h | h
    · rw [h, Nat.mul_zero] at hsR; omega
    · exact h
  -- s is at most 486 * 3 ^ H, which is where the window r < 2 ^ (L+1) enters
  have hrr : r + 1 ≤ 2 * 2 ^ L := by rw [pow_succ] at hr2; omega
  have hA1 : 243 * R + 243 * g ≤ 486 * (g * 2 ^ L) := by
    calc 243 * R + 243 * g = 243 * g * (r + 1) := by rw [← hR]; ring
      _ ≤ 243 * g * (2 * 2 ^ L) := Nat.mul_le_mul (le_refl _) hrr
      _ = 486 * (g * 2 ^ L) := by ring
  have hs2 : s ≤ 486 * g := by
    have hmul : 2 ^ L * s ≤ 2 ^ L * (486 * g) := by
      have e : (2:ℕ) ^ L * (486 * g) = 486 * (g * 2 ^ L) := by ring
      rw [e]; omega
    exact Nat.le_of_mul_le_mul_left hmul (by omega)
  -- head of the orbit
  have h6 : shortcutStep^[6] (39 + 576 * R) = 152 + 2187 * R := sixSteps R
  have hn6 : 152 + 2187 * R = 2 ^ L * (9 * s) - 1 := by
    have e : (2:ℕ) ^ L * (9 * s) = 9 * (2 ^ L * s) := by ring
    omega
  -- the run of length L on the dyadic minus-one point
  have hprefix : ∀ i, i ≤ L → 39 + 576 * R ≤ shortcutStep^[i + 6] (39 + 576 * R) := by
    intro i hi
    obtain ⟨d, hd⟩ : ∃ d, L = i + d := ⟨L - i, by omega⟩
    have hsplit : (2:ℕ) ^ L * (9 * s) = 2 ^ i * (2 ^ d * (9 * s)) := by rw [hd]; ring
    have hAeq : (2:ℕ) ^ i * (2 ^ d * (9 * s)) = 153 + 2187 * R := by
      have e : (2:ℕ) ^ i * (2 ^ d * (9 * s)) = 9 * (2 ^ (i + d) * s) := by ring
      rw [e, ← hd, ← hsR]; ring
    have hmono : (2:ℕ) ^ i * (2 ^ d * (9 * s)) ≤ 3 ^ i * (2 ^ d * (9 * s)) :=
      Nat.mul_le_mul (Nat.pow_le_pow_left (by norm_num) i) (le_refl _)
    rw [Function.iterate_add_apply, h6, hn6, hsplit,
      oddRun i (2 ^ d * (9 * s)) (by positivity)]
    omega
  -- the tail value
  have htail : shortcutStep^[L + 6] (39 + 576 * R) = 3 ^ L * (9 * s) - 1 := by
    rw [Function.iterate_add_apply, h6, hn6, oddRun L (9 * s) (by positivity)]
  -- the size inequality
  have hn27 : 27 * (39 + 576 * R) + 35 = 64 * (2 ^ L * s) := by omega
  have hkey : (39 + 576 * R) ^ 2 + 32 * 2 ^ L ≤ 288 * (2 ^ L * (3 ^ L * s)) :=
    sizeCore (39 + 576 * R) (2 ^ L) (3 ^ L) g s hP1 hg1 hs1 hs2 (by rw [← hg]; exact hL) hn27
  -- assemble
  intro j hj
  rw [hnR] at hj ⊢
  rcases Nat.lt_or_ge (L + 6) j with hjgt | hjle
  · obtain ⟨k, rfl⟩ : ∃ k, j = k + (L + 6) := ⟨j - (L + 6), by omega⟩
    have hlog : 2 ^ Nat.log2 (39 + 576 * R) ≤ 39 + 576 * R := Nat.log2_self_le (by omega)
    have hpow : 64 * (2 ^ L * 2 ^ k) ≤ 2 * (39 + 576 * R) := by
      have e : 64 * ((2:ℕ) ^ L * 2 ^ k) = 2 ^ (k + (L + 6)) := by ring
      rw [e]
      calc (2:ℕ) ^ (k + (L + 6)) ≤ 2 ^ (Nat.log2 (39 + 576 * R) + 1) :=
            Nat.pow_le_pow_right (by norm_num) hj
        _ = 2 * 2 ^ Nat.log2 (39 + 576 * R) := by ring
        _ ≤ 2 * (39 + 576 * R) := by omega
    have hres : 2 ^ k * (39 + 576 * R) + 1 ≤ 9 * (3 ^ L * s) :=
      reserveCore (39 + 576 * R) (2 ^ L) (3 ^ L) (2 ^ k) s hP1 hpow hkey
    rw [Function.iterate_add_apply, htail]
    have hhalve : 3 ^ L * (9 * s) - 1
        ≤ 2 ^ k * shortcutStep^[k] (3 ^ L * (9 * s) - 1) := le_two_pow_mul_iterate k _
    have h9 : (3:ℕ) ^ L * (9 * s) = 9 * (3 ^ L * s) := by ring
    have hfin : 2 ^ k * (39 + 576 * R) ≤ 2 ^ k * shortcutStep^[k] (3 ^ L * (9 * s) - 1) := by
      omega
    exact Nat.le_of_mul_le_mul_left hfin (by positivity)
  · rcases Nat.lt_or_ge j 6 with h6lt | h6le
    · exact sixPrefix R j (by omega)
    · obtain ⟨i, rfl⟩ : ∃ i, j = i + 6 := ⟨j - 6, by omega⟩
      exact hprefix i (by omega)

/-! ## The real bound on the parent `B = 10 + 144 * 3 ^ H * r`. -/

/-- With `L` the LEAST level satisfying `256 * 3 ^ H * 2 ^ L ≤ 3 ^ L` and `r` below the top of
the binary window, the parent `B = 10 + 144 * 3 ^ H * r` stays below
`2 ^ 24 * 3 ^ ((1 + log 2 / log (3/2)) * H)`. -/
theorem reserve_real_bound (H L r : ℕ)
    (hL : 256 * 3 ^ H * 2 ^ L ≤ 3 ^ L)
    (hmin : ∀ K, K < L → 3 ^ K < 256 * 3 ^ H * 2 ^ K)
    (hr2 : r < 2 ^ (L + 1)) :
    ((10 + 144 * 3 ^ H * r : ℕ) : ℝ)
      < 2 ^ 24 * (3:ℝ) ^ ((1 + Real.log 2 / Real.log (3 / 2)) * (H : ℝ)) := by
  have hg1 : (1:ℕ) ≤ 3 ^ H := Nat.one_le_pow _ _ (by norm_num)
  have hL1 : 1 ≤ L := by
    rcases Nat.eq_zero_or_pos L with h | h
    · subst h; simp only [pow_zero, Nat.mul_one] at hL; omega
    · exact h
  obtain ⟨L', hL'⟩ : ∃ L', L = L' + 1 := ⟨L - 1, by omega⟩
  have hlpos : 0 < Real.log (3 / 2) := Real.log_pos (by norm_num)
  have hl2 : Real.log (3 / 2) = Real.log 3 - Real.log 2 := by
    rw [Real.log_div (by norm_num) (by norm_num)]
  have h2pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set c := Real.log 2 / Real.log (3 / 2) with hcdef
  have hcl : c * Real.log (3 / 2) = Real.log 2 := by
    rw [hcdef]; exact div_mul_cancel₀ _ (ne_of_gt hlpos)
  have hcpos : 0 < c := by rw [hcdef]; exact div_pos h2pos hlpos
  -- the only transcendental input, number one: log 2 / log (3/2) ≤ 12/7, i.e. 2 ^ 19 ≤ 3 ^ 12
  have hc12 : c ≤ 12 / 7 := by
    have h7 : 7 * Real.log 2 ≤ 12 * Real.log (3 / 2) := by
      have h := Real.log_le_log (show (0:ℝ) < 2 ^ (7:ℕ) by positivity)
        (show (2:ℝ) ^ (7:ℕ) ≤ (3 / 2) ^ (12:ℕ) by norm_num)
      rw [Real.log_pow, Real.log_pow] at h
      push_cast at h
      linarith
    refine le_of_mul_le_mul_right ?_ hlpos
    rw [hcl]
    linarith
  -- the only transcendental input, number two: 3 ^ 14 ≤ 2 ^ 23
  have h314 : 14 * Real.log 3 ≤ 23 * Real.log 2 := by
    have h := Real.log_le_log (show (0:ℝ) < 3 ^ (14:ℕ) by positivity)
      (show (3:ℝ) ^ (14:ℕ) ≤ 2 ^ (23:ℕ) by norm_num)
    rw [Real.log_pow, Real.log_pow] at h
    push_cast at h
    linarith
  have hGpos : (0:ℝ) < (3:ℝ) ^ ((1 + c) * (H : ℝ)) := Real.rpow_pos_of_pos (by norm_num) _
  have hG1 : (1:ℝ) ≤ (3:ℝ) ^ ((1 + c) * (H : ℝ)) :=
    Real.one_le_rpow (by norm_num) (mul_nonneg (by linarith) (Nat.cast_nonneg H))
  -- minimality of L in log form
  have mn : (3:ℝ) ^ (L' : ℕ) < 2 ^ (8:ℕ) * 3 ^ (H : ℕ) * 2 ^ (L' : ℕ) := by
    have h0 : (3:ℕ) ^ L' < 2 ^ 8 * 3 ^ H * 2 ^ L' := by
      have := hmin L' (by omega); simpa using this
    exact_mod_cast h0
  have m1 : (L' : ℝ) * Real.log (3 / 2) < 8 * Real.log 2 + (H : ℝ) * Real.log 3 := by
    have h := Real.log_lt_log (by positivity) mn
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_pow, Real.log_pow, Real.log_pow, Real.log_pow] at h
    push_cast at h
    rw [hl2]
    linarith
  have m2 : (L' : ℝ) * Real.log 2 < (8 * Real.log 2 + (H : ℝ) * Real.log 3) * c := by
    have h := mul_lt_mul_of_pos_right m1 hcpos
    calc (L' : ℝ) * Real.log 2
        = (L' : ℝ) * Real.log (3 / 2) * c := by rw [mul_assoc, mul_comm (Real.log (3/2)) c, hcl]
      _ < (8 * Real.log 2 + (H : ℝ) * Real.log 3) * c := h
  -- the main step
  have hstep : (288 * 3 ^ H * 2 ^ L : ℝ) < 2 ^ 23 * (3:ℝ) ^ ((1 + c) * (H : ℝ)) := by
    have hx : (0:ℝ) < 288 * 3 ^ H * 2 ^ L := by positivity
    have hy : (0:ℝ) < 2 ^ 23 * (3:ℝ) ^ ((1 + c) * (H : ℝ)) := by positivity
    rw [← Real.log_lt_log_iff hx hy]
    have e1 : Real.log ((288:ℝ) * 3 ^ H * 2 ^ L)
        = 5 * Real.log 2 + 2 * Real.log 3 + (H : ℝ) * Real.log 3 + (L : ℝ) * Real.log 2 := by
      rw [show (288:ℝ) = 2 ^ (5:ℕ) * 3 ^ (2:ℕ) by norm_num]
      rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
        Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow, Real.log_pow,
        Real.log_pow]
      push_cast
      ring
    have e2 : Real.log ((2:ℝ) ^ 23 * (3:ℝ) ^ ((1 + c) * (H : ℝ)))
        = 23 * Real.log 2 + (1 + c) * (H : ℝ) * Real.log 3 := by
      rw [Real.log_mul (by positivity) (ne_of_gt hGpos), Real.log_rpow (by norm_num),
        show ((2:ℝ) ^ (23:ℕ)) = (2:ℝ) ^ (23:ℕ) from rfl, Real.log_pow]
      push_cast
      ring
    rw [e1, e2]
    have hLcast : (L : ℝ) = (L' : ℝ) + 1 := by rw [hL']; push_cast; ring
    rw [hLcast]
    have h8c : 8 * Real.log 2 * c ≤ 8 * Real.log 2 * (12 / 7) :=
      mul_le_mul_of_nonneg_left hc12 (by positivity)
    nlinarith [m2, h8c, h314, h2pos]
  -- the nat bound on B
  have hrr : r < 2 * 2 ^ L := by rw [pow_succ] at hr2; omega
  have hnat : (10 + 144 * 3 ^ H * r : ℕ) < 10 + 288 * 3 ^ H * 2 ^ L := by
    have hpos : 0 < 144 * 3 ^ H := by positivity
    have : 144 * 3 ^ H * r < 288 * 3 ^ H * 2 ^ L := by
      calc 144 * 3 ^ H * r < 144 * 3 ^ H * (2 * 2 ^ L) := mul_lt_mul_of_pos_left hrr hpos
        _ = 288 * 3 ^ H * 2 ^ L := by ring
    omega
  have hcast : ((10 + 144 * 3 ^ H * r : ℕ) : ℝ) < 10 + 288 * (3:ℝ) ^ H * 2 ^ L := by
    have h := (Nat.cast_lt (α := ℝ)).2 hnat
    push_cast at h ⊢
    linarith
  nlinarith [hstep, hG1, hcast]

/-! ## Non-vacuity: the level and the binary reserve both exist. -/

private theorem pow_ratio : ∀ K : ℕ, 2 ^ K * (K + 2) ≤ 2 * 3 ^ K := by
  intro K
  induction K with
  | zero => norm_num
  | succ K ih =>
      calc (2:ℕ) ^ (K + 1) * (K + 1 + 2) = 2 * (2 ^ K * (K + 3)) := by ring
        _ ≤ 3 * (2 ^ K * (K + 2)) := by
            have e : (3:ℕ) * (2 ^ K * (K + 2)) = 2 * (2 ^ K * (K + 3)) + (2 ^ K * K) := by ring
            omega
        _ ≤ 3 * (2 * 3 ^ K) := Nat.mul_le_mul (le_refl _) ih
        _ = 2 * 3 ^ (K + 1) := by ring

theorem exists_level (H : ℕ) : ∃ L, 256 * 3 ^ H * 2 ^ L ≤ 3 ^ L := by
  refine ⟨512 * 3 ^ H, ?_⟩
  have h := pow_ratio (512 * 3 ^ H)
  have hg1 : (1:ℕ) ≤ 3 ^ H := Nat.one_le_pow _ _ (by norm_num)
  have hP : (1:ℕ) ≤ 2 ^ (512 * 3 ^ H) := Nat.one_le_pow _ _ (by norm_num)
  have e : (2:ℕ) ^ (512 * 3 ^ H) * (512 * 3 ^ H + 2)
      = 2 * (256 * 3 ^ H * 2 ^ (512 * 3 ^ H)) + 2 * 2 ^ (512 * 3 ^ H) := by ring
  omega

/-- The binary window always carries exactly the required dyadic condition. -/
private theorem exists_dyadic (q : ℕ) (hq : q % 2 = 1) :
    ∀ L : ℕ, ∃ r, r < 2 ^ L ∧ 2 ^ L ∣ 17 + q * r := by
  intro L
  induction L with
  | zero => exact ⟨0, by norm_num, by simp⟩
  | succ L ih =>
      obtain ⟨r, hrlt, m, hm⟩ := ih
      obtain ⟨P, hP⟩ : ∃ P, (2:ℕ) ^ L = P := ⟨_, rfl⟩
      have hPs : (2:ℕ) ^ (L + 1) = 2 * P := by rw [← hP]; ring
      rw [hP] at hrlt hm
      rcases Nat.even_or_odd m with he | ho
      · obtain ⟨k, hk⟩ := he
        refine ⟨r, by rw [hPs]; omega, k, ?_⟩
        rw [hPs]
        have e1 : (2:ℕ) * P * k = P * (k + k) := by ring
        have e2 : P * m = P * (k + k) := by rw [hk]
        omega
      · obtain ⟨k, hk⟩ := ho
        obtain ⟨t, ht⟩ : ∃ t, m + q = 2 * t := ⟨(m + q) / 2, by omega⟩
        refine ⟨r + P, by rw [hPs]; omega, t, ?_⟩
        rw [hPs]
        have e1 : q * (r + P) = q * r + P * q := by ring
        have e2 : (2:ℕ) * P * t = P * (2 * t) := by ring
        have e3 : P * (2 * t) = P * (m + q) := by rw [ht]
        have e4 : P * (m + q) = P * m + P * q := by ring
        omega

theorem exists_reserve (H L : ℕ) :
    ∃ r, 2 ^ L ≤ r ∧ r < 2 ^ (L + 1) ∧ 2 ^ L ∣ 17 + 3 ^ (H + 5) * r := by
  obtain ⟨q, hqdef⟩ : ∃ q, (3:ℕ) ^ (H + 5) = q := ⟨_, rfl⟩
  have hq : q % 2 = 1 := by rw [← hqdef, Nat.pow_mod]; norm_num
  obtain ⟨r0, hr0, k, hk⟩ := exists_dyadic q hq L
  obtain ⟨P, hP⟩ : ∃ P, (2:ℕ) ^ L = P := ⟨_, rfl⟩
  rw [hP] at hr0 hk
  refine ⟨r0 + P, by rw [hP]; omega, by rw [pow_succ, hP]; omega, k + q, ?_⟩
  rw [hqdef, hP]
  have e1 : q * (r0 + P) = q * r0 + P * q := by ring
  have e2 : P * (k + q) = P * k + P * q := by ring
  omega

/-- A least level exists, so the hypotheses of the two main theorems are jointly satisfiable
for every `H`. -/
theorem exists_least_level_and_reserve (H : ℕ) :
    ∃ L r, (256 * 3 ^ H * 2 ^ L ≤ 3 ^ L) ∧ (∀ K, K < L → 3 ^ K < 256 * 3 ^ H * 2 ^ K) ∧
      2 ^ L ≤ r ∧ r < 2 ^ (L + 1) ∧ 2 ^ L ∣ 17 + 3 ^ (H + 5) * r := by
  classical
  have hex : ∃ L, 256 * 3 ^ H * 2 ^ L ≤ 3 ^ L := exists_level H
  obtain ⟨r, hr1, hr2, hr3⟩ := exists_reserve H (Nat.find hex)
  refine ⟨Nat.find hex, r, Nat.find_spec hex, fun K hK => ?_, hr1, hr2, hr3⟩
  have h := Nat.find_min hex hK
  omega

/-- The optimized binary reserve, both halves at once. -/
theorem optimized_binary_reserve (H L r n : ℕ)
    (hL : 256 * 3 ^ H * 2 ^ L ≤ 3 ^ L)
    (hmin : ∀ K, K < L → 3 ^ K < 256 * 3 ^ H * 2 ^ K)
    (hr1 : 2 ^ L ≤ r) (hr2 : r < 2 ^ (L + 1))
    (hdvd : 2 ^ L ∣ 17 + 3 ^ (H + 5) * r)
    (hn : n = 39 + 576 * 3 ^ H * r) :
    (∀ j, j ≤ Nat.log2 n + 1 → n ≤ shortcutStep^[j] n) ∧
      ((10 + 144 * 3 ^ H * r : ℕ) : ℝ)
        < 2 ^ 24 * (3:ℝ) ^ ((1 + Real.log 2 / Real.log (3 / 2)) * (H : ℝ)) :=
  ⟨reserve_nonfalling H L r n hL hr1 hr2 hdvd hn, reserve_real_bound H L r hL hmin hr2⟩

end SparseClockBinaryReserve
end CollatzConjecture
