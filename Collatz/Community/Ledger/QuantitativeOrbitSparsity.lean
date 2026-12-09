import Collatz.Ledger.ShortcutOddCountMoment
import Collatz.Reduction
import Collatz.Ledger.LastExit

/-!
# Quantitative sparsity of actual shortcut trajectories and orbit minima

The finite moment is the accepted exact binary moment. All tail parameters
below are proved rational inequalities, with no probabilistic or analytic
input. The trajectory estimate is uniform in the start and in finite sets of
clocks; its only dynamical hypothesis is injectivity of the actual orbit.
-/

namespace CollatzConjecture.QuantitativeOrbitSparsity

open Function Finset

set_option maxRecDepth 10000
set_option maxHeartbeats 20000000

/-- An arbitrary-cutoff version of the exact odd-count Chernoff estimate. -/
theorem oddCount_card_le (h k N : ℕ) (a r : ℝ) (ha : 1 ≤ a) (hr : 0 ≤ r)
    (hmoment : (1 + a) ^ h ≤ (2 : ℝ) ^ h * r * a ^ k) :
    ((((range N).filter fun n => k < shortcutOddCount h n).card : ℕ) : ℝ) ≤
      ((N : ℝ) + 2 ^ h) * r := by
  let B := N / 2 ^ h + 1
  have hp : 0 < (2 : ℕ) ^ h := by positivity
  have hcover : N ≤ 2 ^ h * B := by
    dsimp [B]
    rw [Nat.mul_succ]
    have := Nat.div_add_mod N (2 ^ h)
    have := Nat.mod_lt N hp
    omega
  have hlength : 2 ^ h * B ≤ N + 2 ^ h := by
    dsimp [B]
    rw [Nat.mul_succ]
    have := Nat.mul_div_le N (2 ^ h)
    omega
  have hapos : 0 < a ^ k := pow_pos (by linarith) _
  apply le_of_mul_le_mul_right _ hapos
  calc
    _ = ∑ _n ∈ (range N).filter (fun n => k < shortcutOddCount h n), a ^ k := by
      rw [sum_const, nsmul_eq_mul]
    _ ≤ ∑ n ∈ (range N).filter (fun n => k < shortcutOddCount h n),
        a ^ shortcutOddCount h n := by
      apply sum_le_sum
      intro n hn
      exact pow_le_pow_right₀ ha (mem_filter.mp hn).2.le
    _ ≤ ∑ n ∈ range (2 ^ h * B), a ^ shortcutOddCount h n := by
      apply sum_le_sum_of_subset_of_nonneg
      · intro n hn
        exact mem_range.mpr ((mem_range.mp (mem_filter.mp hn).1).trans_le hcover)
      · intro n _ _
        exact pow_nonneg (by linarith) _
    _ = (B : ℝ) * (1 + a) ^ h := by
      rw [sum_shortcutOddCount_pow_dyadic, nsmul_eq_mul]
    _ ≤ (B : ℝ) * ((2 : ℝ) ^ h * r * a ^ k) :=
      mul_le_mul_of_nonneg_left hmoment (Nat.cast_nonneg _)
    _ = ((2 : ℝ) ^ h * B) * r * a ^ k := by ring
    _ ≤ ((N : ℝ) + 2 ^ h) * r * a ^ k := by
      have hl : (2 : ℝ) ^ h * B ≤ (N : ℝ) + 2 ^ h := by exact_mod_cast hlength
      gcongr

/-- The accepted affine remainder, specialized to an actual upper odd count. -/
theorem low_count_iterate_bound (h k n : ℕ) (hc : shortcutOddCount h n ≤ k) :
    (shortcutStep^[h] n : ℝ) + 1 ≤
      (3 : ℝ) ^ k / 2 ^ h * n + (3 / 2 : ℝ) ^ h := by
  have hb := (shortcutIterate_add_one_bounds h n).2
  have hs : shortcutSlope h n ≤ 3 ^ k := by
    rw [shortcutSlope_eq_three_pow]
    exact Nat.pow_le_pow_right (by decide) hc
  have hbound : (2 : ℝ) ^ h * ((shortcutStep^[h] n : ℝ) + 1) ≤
      (3 : ℝ) ^ k * n + 3 ^ h := by
    have hbR : (2 : ℝ) ^ h * ((shortcutStep^[h] n : ℝ) + 1) ≤
        (shortcutSlope h n : ℝ) * n + 3 ^ h := by exact_mod_cast hb
    exact hbR.trans (by gcongr; exact_mod_cast hs)
  calc
    _ ≤ ((3 : ℝ) ^ k * n + 3 ^ h) / 2 ^ h := by
      apply (le_div_iff₀ (by positivity : (0 : ℝ) < 2 ^ h)).mpr
      simpa only [mul_comm] using hbound
    _ = _ := by rw [add_div, div_pow]; ring

private theorem rational_power_identity (d : ℕ) (hd : 0 < d) (x : ℝ) (hx : 0 ≤ x) :
    (x ^ (((d - 1 : ℕ) : ℝ) / (d : ℝ))) ^ d = x ^ (d - 1) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx]
  have hdn : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  rw [div_mul_cancel₀ _ hdn, Real.rpow_natCast]

private theorem rational_power_bound (d : ℕ) (hd : 0 < d)
    {x C y : ℝ} (hC : 0 ≤ C) (hy : 0 ≤ y)
    (hp : x ^ d ≤ C ^ d * y ^ (d - 1)) :
    x ≤ C * y ^ (((d - 1 : ℕ) : ℝ) / (d : ℝ)) := by
  apply le_of_pow_le_pow_left₀ hd.ne'
    (mul_nonneg hC (Real.rpow_nonneg hy _))
  rw [mul_pow, rational_power_identity d hd y hy]
  exact hp

/-- A checked block envelope is converted into an all-cutoff power bound. -/
theorem tail_envelope_to_power (d m : ℕ) (hd : 0 < d)
    {N B r A K : ℝ} (hN : 0 ≤ N) (hB : 0 ≤ B) (hr : 0 ≤ r)
    (hA : 0 ≤ A) (hK : 0 ≤ K)
    (hupper : N ≤ B ^ (m + 1)) (hroot : B * r ^ d ≤ 1)
    (hconstant : A ^ d * B ≤ K ^ d) :
    A * N * r ^ m ≤ K * N ^ (((d - 1 : ℕ) : ℝ) / (d : ℝ)) := by
  have hrpow : 0 ≤ r ^ d := pow_nonneg hr _
  have hblock : N * (r ^ d) ^ m ≤ B := by
    calc
      _ ≤ B ^ (m + 1) * (r ^ d) ^ m :=
        mul_le_mul_of_nonneg_right hupper (pow_nonneg hrpow _)
      _ = B * (B * r ^ d) ^ m := by rw [mul_pow, pow_succ]; ring
      _ ≤ B * 1 := by
        gcongr
        exact pow_le_one₀ (mul_nonneg hB hrpow) hroot
      _ = B := mul_one _
  apply rational_power_bound d hd hK hN
  have hd' : d - 1 + 1 = d := by omega
  have hNpow : N ^ d = N ^ (d - 1) * N := by
    simpa only [hd'] using (pow_succ N (d - 1))
  have hrd : (r ^ m) ^ d = (r ^ d) ^ m := by
    simp only [← pow_mul]
    rw [Nat.mul_comm]
  calc
    _ = A ^ d * N ^ (d - 1) * (N * (r ^ d) ^ m) := by
      rw [mul_pow, mul_pow, hNpow, hrd]
      ring
    _ ≤ A ^ d * N ^ (d - 1) * B := by gcongr
    _ = (A ^ d * B) * N ^ (d - 1) := by ring
    _ ≤ K ^ d * N ^ (d - 1) := by gcongr

private theorem small_moment :
    (1 + (5 / 3 : ℝ)) ^ 8 ≤ 2 ^ 8 * (777 / 1000 : ℝ) * (5 / 3 : ℝ) ^ 5 := by
  norm_num

private theorem small_root : (256 : ℝ) * (777 / 1000 : ℝ) ^ 22 ≤ 1 := by
  norm_num

private theorem small_drift : (243 / 256 : ℝ) ^ 32 ≤ 1 / 4 := by norm_num

private theorem small_remainder : (3 / 4 : ℝ) ^ 8 ≤ 1 / 4 := by norm_num

theorem small_oddCount_card (m N : ℕ) :
    ((((range N).filter fun n => 5 * m < shortcutOddCount (8 * m) n).card : ℕ) : ℝ) ≤
      ((N : ℝ) + 2 ^ (8 * m)) * (777 / 1000 : ℝ) ^ m := by
  apply oddCount_card_le (8 * m) (5 * m) N (5 / 3) ((777 / 1000) ^ m)
    (by norm_num) (by positivity)
  calc
    _ = ((1 + (5 / 3 : ℝ)) ^ 8) ^ m := by rw [pow_mul]
    _ ≤ ((2 : ℝ) ^ 8 * (777 / 1000) * (5 / 3) ^ 5) ^ m :=
      pow_le_pow_left₀ (by positivity) small_moment m
    _ = _ := by simp only [mul_pow, ← pow_mul]

theorem shortcut_iterate_pos {r : ℕ} (hr : 0 < r) (t : ℕ) :
    0 < shortcutStep^[t] r := by
  obtain ⟨i, hi⟩ := exists_collatzIterate_eq_shortcutIterate t r
  rw [← hi]
  exact iterate_collatzStep_pos hr i

theorem time_set_card_le_height {r M : ℕ} (hr : 0 < r)
    (hinj : Injective (fun t => shortcutStep^[t] r)) (S : Finset ℕ)
    (hle : ∀ t ∈ S, shortcutStep^[t] r ≤ M) : S.card ≤ M := by
  apply (Finset.card_le_card_of_injOn (t := range M)
    (fun t => shortcutStep^[t] r - 1) ?_ ?_).trans_eq (card_range M)
  · intro t ht
    have hp := shortcut_iterate_pos hr t
    apply mem_range.mpr
    change shortcutStep^[t] r - 1 < M
    have := hle t ht
    omega
  · intro i _ j _ he
    change shortcutStep^[i] r - 1 = shortcutStep^[j] r - 1 at he
    have hi := shortcut_iterate_pos hr i
    have hj := shortcut_iterate_pos hr j
    apply hinj
    change shortcutStep^[i] r = shortcutStep^[j] r
    omega

/-- Low-odd-count points at a sufficiently long parity block move below half
the height cutoff. This is an assertion about the actual shortcut map. -/
theorem small_low_count_contract {m n M : ℕ} (hm : 32 ≤ m)
    (hscale : 256 ^ m ≤ M) (hn : n ≤ M)
    (hc : shortcutOddCount (8 * m) n ≤ 5 * m) :
    shortcutStep^[8 * m] n ≤ M / 2 := by
  have hb := low_count_iterate_bound (8 * m) (5 * m) n hc
  have he : (3 : ℝ) ^ (5 * m) / 2 ^ (8 * m) = (243 / 256 : ℝ) ^ m := by
    rw [pow_mul, pow_mul, ← div_pow]
    norm_num
  have heA : (3 / 2 : ℝ) ^ (8 * m) = ((3 / 2 : ℝ) ^ 8) ^ m := by rw [pow_mul]
  rw [he, heA] at hb
  have hσ : (243 / 256 : ℝ) ^ m ≤ 1 / 4 :=
    (pow_le_pow_of_le_one (by norm_num) (by norm_num) hm).trans small_drift
  have hquarter : (1 / 4 : ℝ) ^ m ≤ 1 / 4 := by
    simpa only [pow_one] using
      (pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 1 / 4)
        (by norm_num : (1 / 4 : ℝ) ≤ 1) (show 1 ≤ m by omega))
  have hbaseA : (3 / 2 : ℝ) ^ 8 ≤ 256 * (1 / 4) := by norm_num
  have hA : ((3 / 2 : ℝ) ^ 8) ^ m ≤ (M : ℝ) * (1 / 4) := by
    have hs : (256 : ℝ) ^ m ≤ M := by exact_mod_cast hscale
    calc
      _ ≤ (256 * (1 / 4 : ℝ)) ^ m := pow_le_pow_left₀ (by positivity) hbaseA m
      _ = (256 : ℝ) ^ m * (1 / 4 : ℝ) ^ m := mul_pow _ _ _
      _ ≤ (M : ℝ) * (1 / 4) := mul_le_mul hs hquarter (by positivity) (by positivity)
  have hnR : (n : ℝ) ≤ M := by exact_mod_cast hn
  have hσn : (243 / 256 : ℝ) ^ m * n ≤ (1 / 4 : ℝ) * M := by
    exact mul_le_mul hσ hnR (Nat.cast_nonneg _) (by norm_num)
  have hcast : 2 * (shortcutStep^[8 * m] n + 1) ≤ M := by
    have hh : (2 : ℝ) * ((shortcutStep^[8 * m] n : ℝ) + 1) ≤ M := by
      linarith only [hb, hσn, hA]
    exact_mod_cast hh
  omega

private theorem half_power_bound {x : ℝ} (hx : 0 ≤ x) :
    (x / 2) ^ (21 / 22 : ℝ) ≤ (3 / 4 : ℝ) * x ^ (21 / 22 : ℝ) := by
  apply le_of_pow_le_pow_left₀ (by decide : (22 : ℕ) ≠ 0)
    (by positivity : 0 ≤ (3 / 4 : ℝ) * x ^ (21 / 22 : ℝ))
  have h1 := rational_power_identity 22 (by decide) (x / 2) (by positivity)
  have h2 := rational_power_identity 22 (by decide) x hx
  norm_num only at h1 h2
  rw [h1, mul_pow, h2, div_pow]
  have hnum : (1 / 2 : ℝ) ^ 21 ≤ (3 / 4 : ℝ) ^ 22 := by norm_num
  have hh := mul_le_mul_of_nonneg_right hnum (pow_nonneg hx 21)
  simpa only [div_pow, one_pow, one_div, div_eq_mul_inv, one_mul, inv_pow, mul_comm] using hh

/-- A uniform power saving for every finite set of clocks on every positive
injective shortcut orbit. No exceptional-set or landing estimate is assumed. -/
theorem injective_time_set_card_le (M : ℕ) : ∀ r : ℕ, 0 < r →
    Injective (fun t => shortcutStep^[t] r) → ∀ S : Finset ℕ,
    (∀ t ∈ S, shortcutStep^[t] r ≤ M) →
      (S.card : ℝ) ≤ 4096 * (M : ℝ) ^ (21 / 22 : ℝ) := by
  induction M using Nat.strong_induction_on with
  | ind M ih =>
    intro r hr hinj S hle
    have htriv := time_set_card_le_height hr hinj S hle
    by_cases hzero : M = 0
    · subst M
      have hs : S.card = 0 := by omega
      simp [hs, Real.zero_rpow (by norm_num : (21 / 22 : ℝ) ≠ 0)]
    have hM : 0 < M := by omega
    by_cases hsmall : M < 256 ^ 32
    · have hC : (M : ℝ) ≤ (4096 : ℝ) ^ 22 := by
        have hh : (M : ℝ) ≤ (256 : ℝ) ^ 32 := by exact_mod_cast hsmall.le
        exact hh.trans (by norm_num)
      have hpow : (M : ℝ) ^ 22 ≤ 4096 ^ 22 * (M : ℝ) ^ 21 := by
        calc
          _ = (M : ℝ) ^ 21 * M := by ring
          _ ≤ (M : ℝ) ^ 21 * 4096 ^ 22 :=
            mul_le_mul_of_nonneg_left hC (by positivity)
          _ = _ := by ring
      have hp := rational_power_bound 22 (by decide) (by norm_num : (0 : ℝ) ≤ 4096)
        (Nat.cast_nonneg M) hpow
      exact (Nat.cast_le.mpr htriv).trans (by simpa using hp)
    let m := Nat.log 256 M
    have hscale : 256 ^ m ≤ M := Nat.pow_log_le_self _ hzero
    have hupper : M < 256 ^ (m + 1) := Nat.lt_pow_succ_log_self (by decide) M
    have hm : 32 ≤ m :=
      (Nat.le_log_iff_pow_le (by decide) hzero).mpr (by omega)
    let Bad := S.filter (fun t => 5 * m < shortcutOddCount (8 * m) (shortcutStep^[t] r))
    let Good := S.filter (fun t => ¬5 * m < shortcutOddCount (8 * m) (shortcutStep^[t] r))
    have hbad : (Bad.card : ℝ) ≤ 8 * (M : ℝ) ^ (21 / 22 : ℝ) := by
      have hcard : Bad.card ≤ ((range (M + 1)).filter
          (fun n => 5 * m < shortcutOddCount (8 * m) n)).card := by
        apply Finset.card_le_card_of_injOn (fun t => shortcutStep^[t] r) ?_ hinj.injOn
        intro t ht
        obtain ⟨htS, htB⟩ := mem_filter.mp ht
        apply mem_filter.mpr
        constructor
        · apply mem_range.mpr
          change shortcutStep^[t] r < M + 1
          have := hle t htS
          omega
        · exact htB
      have hsR : (2 : ℝ) ^ (8 * m) ≤ M := by
        have he : (2 : ℕ) ^ (8 * m) = 256 ^ m := by rw [pow_mul]; norm_num
        exact_mod_cast (he ▸ hscale)
      have h3 : (M : ℝ) + 1 + 2 ^ (8 * m) ≤ 3 * M := by
        have h1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
        linarith
      have hfinite : (Bad.card : ℝ) ≤ 3 * M * (777 / 1000 : ℝ) ^ m :=
        (Nat.cast_le.mpr hcard).trans ((small_oddCount_card m (M + 1)).trans (by
          push_cast
          exact mul_le_mul_of_nonneg_right h3 (by positivity)))
      have hp := tail_envelope_to_power 22 m (by decide)
        (Nat.cast_nonneg M) (by norm_num : (0 : ℝ) ≤ 256)
        (by norm_num : (0 : ℝ) ≤ 777 / 1000)
        (by norm_num : (0 : ℝ) ≤ 3) (by norm_num : (0 : ℝ) ≤ 8)
        (show (M : ℝ) ≤ (256 : ℝ) ^ (m + 1) by exact_mod_cast hupper.le)
        small_root (by norm_num : (3 : ℝ) ^ 22 * 256 ≤ 8 ^ 22)
      exact hfinite.trans (by simpa using hp)
    let T := Good.image (fun t => 8 * m + t)
    have hTcard : T.card = Good.card := by
      apply Finset.card_image_of_injective
      intro i j he
      change 8 * m + i = 8 * m + j at he
      omega
    have hTlow : ∀ t ∈ T, shortcutStep^[t] r ≤ M / 2 := by
      intro t ht
      obtain ⟨j, hj, rfl⟩ := mem_image.mp ht
      obtain ⟨hjS, hjG⟩ := mem_filter.mp hj
      rw [iterate_add_apply]
      exact small_low_count_contract hm hscale (hle j hjS) (Nat.le_of_not_gt hjG)
    have hgood : (Good.card : ℝ) ≤ 4096 * ((M / 2 : ℕ) : ℝ) ^ (21 / 22 : ℝ) := by
      rw [← hTcard]
      exact ih (M / 2) (Nat.div_lt_self hM (by decide)) r hr hinj T hTlow
    have hhalf : ((M / 2 : ℕ) : ℝ) ^ (21 / 22 : ℝ) ≤
        (3 / 4 : ℝ) * (M : ℝ) ^ (21 / 22 : ℝ) := by
      have hdiv : ((M / 2 : ℕ) : ℝ) ≤ (M : ℝ) / 2 := by
        apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr
        have hh : (2 : ℝ) * (M / 2 : ℕ) ≤ M := by
          exact_mod_cast (show 2 * (M / 2) ≤ M from Nat.mul_div_le _ _)
        simpa only [mul_comm] using hh
      exact (Real.rpow_le_rpow (Nat.cast_nonneg _) hdiv (by norm_num)).trans
        (half_power_bound (Nat.cast_nonneg M))
    have hparts : (Bad.card : ℝ) + Good.card = S.card := by
      exact_mod_cast (Finset.card_filter_add_card_filter_not (s := S)
        (fun t => 5 * m < shortcutOddCount (8 * m) (shortcutStep^[t] r)))
    have hp0 : 0 ≤ (M : ℝ) ^ (21 / 22 : ℝ) := Real.rpow_nonneg (Nat.cast_nonneg _) _
    have hgood' := hgood.trans (mul_le_mul_of_nonneg_left hhalf (by norm_num : (0 : ℝ) ≤ 4096))
    linarith only [hbad, hgood', hparts, hp0]

/- These elementary simulation bridges are private supporting arguments.
The same qualitative bridge is already established in UnboundedShortcutInjective;
the direct bounded-state version here keeps this arithmetic module independent
of the unrelated population-exception definitions imported by that module. -/
private theorem ordinary_le_of_shortcut_bound (B k : ℕ) : ∀ r : ℕ,
    (∀ s, shortcutStep^[s] r ≤ B) → collatzStep^[k] r ≤ 3 * B + 1 := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro r hB
    cases k with
    | zero =>
      have hh := hB 0
      simp only [iterate_zero_apply] at hh ⊢
      omega
    | succ k =>
      have hB' : ∀ s, shortcutStep^[s] (shortcutStep r) ≤ B := by
        intro s
        simpa only [iterate_succ_apply] using hB (s + 1)
      by_cases he : Even r
      · have hs : collatzStep r = shortcutStep r := by simp [collatzStep, shortcutStep, he]
        rw [iterate_succ_apply, hs]
        exact ih k (by omega) (shortcutStep r) hB'
      · cases k with
        | zero =>
          have hh := hB 0
          simp only [iterate_zero_apply] at hh
          change collatzStep r ≤ 3 * B + 1
          rw [collatzStep, if_neg he]
          omega
        | succ k =>
          have heven : Even (3 * r + 1) := by rw [Nat.even_iff] at he ⊢; omega
          have hs : collatzStep^[2] r = shortcutStep r := by
            simp only [show (2 : ℕ) = 1 + 1 from rfl, iterate_add_apply, iterate_one,
              collatzStep, ite_eq_right he, ite_eq_left heven, shortcutStep]
          change collatzStep^[k + 2] r ≤ 3 * B + 1
          rw [iterate_add_apply, hs]
          exact ih k (by omega) (shortcutStep r) hB'

private theorem shortcut_unbounded {r : ℕ}
    (hu : ∀ B, ∃ j, B < collatzStep^[j] r) :
    ∀ B, ∃ j, B < shortcutStep^[j] r := by
  by_contra! hb
  obtain ⟨B, hB⟩ := hb
  obtain ⟨j, hj⟩ := hu (3 * B + 1)
  exact (not_lt_of_ge (ordinary_le_of_shortcut_bound B j r hB)) hj

private theorem shortcut_injective {r : ℕ}
    (hu : ∀ B, ∃ j, B < collatzStep^[j] r) :
    Injective (fun j => shortcutStep^[j] r) := by
  intro i j he
  rcases lt_trichotomy i j with h | h | h
  · obtain ⟨B, hB⟩ := orbit_bounded_of_repeat h he
    obtain ⟨k, hk⟩ := shortcut_unbounded hu B
    exact ((not_lt_of_ge (hB k)) hk).elim
  · exact h
  · obtain ⟨B, hB⟩ := orbit_bounded_of_repeat h he.symm
    obtain ⟨k, hk⟩ := shortcut_unbounded hu B
    exact ((not_lt_of_ge (hB k)) hk).elim

/-- The actual unbounded-orbit form has no supplied injectivity, exceptional-set
estimate, landing hypothesis, or restriction on future minima. -/
theorem unbounded_time_set_card_le {r M : ℕ} (hr : 0 < r)
    (hu : ∀ B, ∃ j, B < collatzStep^[j] r) (S : Finset ℕ)
    (hle : ∀ t ∈ S, shortcutStep^[t] r ≤ M) :
    (S.card : ℝ) ≤ 4096 * (M : ℝ) ^ (21 / 22 : ℝ) :=
  injective_time_set_card_le M r hr (shortcut_injective hu) S hle

/-- Every hypothetical unbounded trajectory crosses any height cutoff within
this explicit sublinear number of shortcut steps, including when it starts
already above the cutoff. -/
theorem exists_first_crossing_le {r X : ℕ} (hr : 0 < r)
    (hu : ∀ B, ∃ j, B < collatzStep^[j] r) :
    ∃ j : ℕ, (j : ℝ) ≤ 4096 * (X : ℝ) ^ (21 / 22 : ℝ) ∧
      X < shortcutStep^[j] r ∧ ∀ i < j, shortcutStep^[i] r ≤ X := by
  have hex := shortcut_unbounded hu X
  let j := Nat.find hex
  have hp : ∀ i < j, shortcutStep^[i] r ≤ X := by
    intro i hi
    exact Nat.le_of_not_gt (Nat.find_min hex hi)
  have hc := unbounded_time_set_card_le hr hu (range j)
    (fun i hi => hp i (mem_range.mp hi))
  exact ⟨j, by simpa only [card_range] using hc, Nat.find_spec hex, hp⟩

#print axioms oddCount_card_le
#print axioms low_count_iterate_bound
#print axioms tail_envelope_to_power
#print axioms small_oddCount_card
#print axioms time_set_card_le_height
#print axioms small_low_count_contract
#print axioms injective_time_set_card_le
#print axioms unbounded_time_set_card_le
#print axioms exists_first_crossing_le

end CollatzConjecture.QuantitativeOrbitSparsity
