import Mathlib
import Collatz.Community.Ledger.TerrasScaled
import Collatz.Community.Ledger.ShortcutBasics
import Collatz.Community.Ledger.NoShortCollatzCycle

/-! # Almost every start falls below `n^c` for every `c > log 3 / log 4` (Korec)

`TerrasScaled.density_zero_mul` gives an iterate below `n / M` for almost every `n`, with `M`
fixed. Here the iterate is below a fixed power of `n`.

* `iterate_lt`: `T^k x < 3^e (x / 2^k + 1)`, with `e` the number of odd steps among the first
  `k`. On a class `r + 2^k q`, `r < 2^k`, this gives `T^k (r + 2^k q) < 3^e (q + 1)`.
* `heavy s k`: the residues `r < 2^k` with `(s+1) k ≤ (2s+1) e`. Weighting a residue by
  `(s+1)^e s^(k-e)` gives total `(2s+1)^k` (`pair_weight_sum`), hence
  `heavy_count`: `#heavy^(2s+1) · ((s+1)^(s+1) s^s)^k ≤ ((2s+1)^(2s+1))^k`.
  Since `(2s+1)^(2s+1) < 2^(2s+1) (s+1)^(s+1) s^s` for `s ≥ 1`, `#heavy / 2^k → 0`
  (`heavy_ratio`).
* For `c > log 3 / log 4` pick `s` with `(s+1) log 3 < (2s+1) c log 2`. A start
  `2^k ≤ n < 2^(k+J+1)` whose residue modulo `2^k` is not heavy has
  `T^k n < 3^e 2^(J+1) ≤ 2^(kc) ≤ n^c` once `k` is large (`good_drop`).

`density_zero`: the starts `n < N` with `n^c ≤ T^j n` for every `j` have density `0`.
`density_zero_collatz`: the same for `collatzStep`.

`power_saving`: the exceptional set is smaller than a power of `N`. There are `E ≥ 1` and `C`,
depending on `c`, with `#{n < N : n^c ≤ T^j n for every j}^E ≤ C N^(E-1)`, i.e. at most
`C^(1/E) N^(1 - 1/E)` exceptions. Here the level `k` grows with `N`: for
`2^(k+J) ≤ N < 2^(k+J+1)` with `J + 1 ≈ (k + J + 1)/(t + 1)`, `t` fixed, the small starts
number `2^k ≤ 4 N^(t/(t+1))` and the heavy classes, whose share at level `k` is at most
`2^(-k/((2s+1)u))` (`exists_heavy_exponent`), contain at most `2 N^(1 - t/((2s+1)u(t+1)))`
starts. -/

namespace CollatzConjecture.KorecDensity

open CollatzConjecture Finset Filter Topology TerrasBadCount

/-- `T^k x < 3^e (x / 2^k + 1)`, where `e` counts the odd steps among the first `k`. -/
theorem iterate_lt : ∀ k x : ℕ, shortcutStep^[k] x < 3 ^ odd k x * (x / 2 ^ k + 1)
  | 0, x => by simp [TerrasBadCount.odd]
  | k + 1, x => by
    have ho : odd (k + 1) x = odd k (shortcutStep x) + x % 2 := by
      exact Finset.sum_range_succ' (fun i => shortcutStep^[i] x % 2) k
    have ih := iterate_lt k (shortcutStep x)
    have hP : 0 < 2 ^ k := by positivity
    rw [Function.iterate_succ_apply, ho]
    generalize hq : x / 2 ^ (k + 1) = q
    rw [pow_add, mul_assoc]
    refine lt_of_lt_of_le ih (Nat.mul_le_mul_left _ ?_)
    rcases Nat.mod_two_eq_zero_or_one x with h | h
    · have h2 : 2 * shortcutStep x = x := two_mul_shortcutStep_of_mod_two_eq_zero h
      rw [h, pow_zero, one_mul]
      have h1 : shortcutStep x / 2 ^ k * 2 ^ k ≤ shortcutStep x := Nat.div_mul_le_self _ _
      have h3 : shortcutStep x / 2 ^ k ≤ q := by
        rw [← hq, Nat.le_div_iff_mul_le (by positivity), pow_succ]
        nlinarith [h1, h2]
      omega
    · have h2 : 2 * shortcutStep x = 3 * x + 1 := two_mul_shortcutStep_of_mod_two_eq_one h
      rw [h, pow_one]
      have hx : x < 2 ^ (k + 1) * (q + 1) := by
        rw [← hq]
        exact Nat.lt_mul_div_succ x (by positivity)
      rw [pow_succ] at hx
      have h3 : shortcutStep x / 2 ^ k < 3 * (q + 1) := by
        rw [Nat.div_lt_iff_lt_mul hP]
        nlinarith [hx, h2]
      omega

/-- Weighting a residue with `e` odd steps by `a^e b^(k-e)` gives total `(a+b)^k`. -/
theorem pair_weight_sum (a b k : ℕ) :
    ∑ n ∈ range (2 ^ k), a ^ odd k n * b ^ (k - odd k n) = (a + b) ^ k := by
  rw [← sum_fiberwise_of_maps_to (g := fun n => odd k n) (t := range (k + 1))
    (fun n _ => mem_range.2 (Nat.lt_succ_of_le (odd_le k n)))]
  have h : ∀ e ∈ range (k + 1), ∑ n ∈ (range (2 ^ k)).filter (fun n => odd k n = e),
      a ^ odd k n * b ^ (k - odd k n) = k.choose e * (a ^ e * b ^ (k - e)) := by
    intro e _
    rw [sum_congr rfl (g := fun _ => a ^ e * b ^ (k - e))
      (fun n hn => by simp only [(mem_filter.1 hn).2]), sum_const, smul_eq_mul]
    congr 1
    exact ParityVectorCount.card_odd_count k e
  rw [sum_congr rfl h, add_pow]
  exact sum_congr rfl fun e _ => by rw [Nat.cast_id]; ring

/-- Residues below `2^k` whose first `k` steps have at least the share `(s+1)/(2s+1)` of odd
steps. -/
abbrev heavy (s k : ℕ) : Finset ℕ :=
  (range (2 ^ k)).filter fun r => (s + 1) * k ≤ (2 * s + 1) * odd k r

/-- The weight `(s+1)^e s^(k-e)` of a residue with `e` odd steps. -/
abbrev wt (s k n : ℕ) : ℕ := (s + 1) ^ odd k n * s ^ (k - odd k n)

theorem pair_weight_heavy {s k e : ℕ} (h : (s + 1) * k ≤ (2 * s + 1) * e) (he : e ≤ k) :
    ((s + 1) ^ (s + 1) * s ^ s) ^ k ≤ ((s + 1) ^ e * s ^ (k - e)) ^ (2 * s + 1) := by
  obtain ⟨d, hd⟩ : ∃ d, (2 * s + 1) * e = (s + 1) * k + d := ⟨_, (Nat.add_sub_cancel' h).symm⟩
  have hR : (2 * s + 1) * (k - e) + (2 * s + 1) * e = (s + 1) * k + s * k := by
    rw [← Nat.mul_add, Nat.sub_add_cancel he]
    ring
  have e1 : (2 * s + 1) * (k - e) + d = s * k := by omega
  calc ((s + 1) ^ (s + 1) * s ^ s) ^ k = (s + 1) ^ ((s + 1) * k) * s ^ (s * k) := by
        rw [mul_pow, ← pow_mul, ← pow_mul]
    _ = (s + 1) ^ ((s + 1) * k) * (s ^ ((2 * s + 1) * (k - e)) * s ^ d) := by
        rw [← pow_add, e1]
    _ ≤ (s + 1) ^ ((s + 1) * k) * (s ^ ((2 * s + 1) * (k - e)) * (s + 1) ^ d) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.le_succ s) d))
    _ = (s + 1) ^ ((2 * s + 1) * e) * s ^ ((2 * s + 1) * (k - e)) := by
        rw [hd, pow_add]
        ring
    _ = ((s + 1) ^ e * s ^ (k - e)) ^ (2 * s + 1) := by
        rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm e, mul_comm (k - e)]

/-- The heavy residues at level `k` satisfy
`#heavy^(2s+1) · ((s+1)^(s+1) s^s)^k ≤ ((2s+1)^(2s+1))^k`. -/
theorem heavy_count (s k : ℕ) :
    (heavy s k).card ^ (2 * s + 1) * ((s + 1) ^ (s + 1) * s ^ s) ^ k ≤
      ((2 * s + 1) ^ (2 * s + 1)) ^ k := by
  rcases (heavy s k).eq_empty_or_nonempty with h | h
  · rw [h, card_empty, zero_pow (by omega), zero_mul]
    exact Nat.zero_le _
  obtain ⟨n₀, hn₀, hmin⟩ := (heavy s k).exists_min_image (wt s k) h
  have hsum : (heavy s k).card * wt s k n₀ ≤ (s + 1 + s) ^ k := calc
    (heavy s k).card * wt s k n₀ = ∑ _n ∈ heavy s k, wt s k n₀ := by rw [sum_const, smul_eq_mul]
    _ ≤ ∑ n ∈ heavy s k, wt s k n := sum_le_sum hmin
    _ ≤ ∑ n ∈ range (2 ^ k), wt s k n := sum_le_sum_of_subset (filter_subset _ _)
    _ = (s + 1 + s) ^ k := pair_weight_sum (s + 1) s k
  have hw : ((s + 1) ^ (s + 1) * s ^ s) ^ k ≤ wt s k n₀ ^ (2 * s + 1) :=
    pair_weight_heavy (mem_filter.1 hn₀).2 (odd_le k n₀)
  calc (heavy s k).card ^ (2 * s + 1) * ((s + 1) ^ (s + 1) * s ^ s) ^ k
      ≤ (heavy s k).card ^ (2 * s + 1) * wt s k n₀ ^ (2 * s + 1) := Nat.mul_le_mul_left _ hw
    _ = ((heavy s k).card * wt s k n₀) ^ (2 * s + 1) := (mul_pow _ _ _).symm
    _ ≤ ((s + 1 + s) ^ k) ^ (2 * s + 1) := Nat.pow_le_pow_left hsum _
    _ = ((2 * s + 1) ^ (2 * s + 1)) ^ k := by
        rw [← pow_mul, ← pow_mul, mul_comm k, show s + 1 + s = 2 * s + 1 by omega]

private theorem bern (D : ℝ) (hD : 0 ≤ D) (n : ℕ) :
    (D + 1 - n) * (D + 1) ^ n ≤ (D + 1) * D ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h1 : (0:ℝ) ≤ (D + 1) ^ n := by positivity
    have h2 : (0:ℝ) ≤ (n:ℝ) := Nat.cast_nonneg n
    have h3 := mul_le_mul_of_nonneg_left ih hD
    have h4 := mul_nonneg h2 h1
    push_cast
    rw [pow_succ, pow_succ]
    nlinarith [h3, h4]

private theorem rho_lt {s : ℕ} (hs : 1 ≤ s) :
    ((2:ℝ) * s + 1) ^ (2 * s + 1) <
      2 ^ (2 * s + 1) * (((s:ℝ) + 1) ^ (s + 1) * (s:ℝ) ^ s) := by
  have hx : (1:ℝ) ≤ s := by exact_mod_cast hs
  have hD : (0:ℝ) < 4 * (s:ℝ) * ((s:ℝ) + 1) := by
    have := mul_pos (show (0:ℝ) < s by linarith) (show (0:ℝ) < (s:ℝ) + 1 by linarith)
    linarith
  have hb := bern (4 * (s:ℝ) * ((s:ℝ) + 1)) hD.le s
  have hsq : (2 * (s:ℝ) + 1) ^ 2 = 4 * (s:ℝ) * ((s:ℝ) + 1) + 1 := by ring
  have hL : (2 * (s:ℝ) + 1) ^ (2 * s + 1) =
      (2 * (s:ℝ) + 1) * (4 * (s:ℝ) * ((s:ℝ) + 1) + 1) ^ s := by
    rw [pow_succ, pow_mul, hsq]
    exact mul_comm _ _
  have h4 : (4 * (s:ℝ) * ((s:ℝ) + 1)) ^ s = ((2:ℝ) ^ 2) ^ s * (s:ℝ) ^ s * ((s:ℝ) + 1) ^ s := by
    rw [mul_pow, mul_pow]
    norm_num
  have hR : (2:ℝ) ^ (2 * s + 1) * (((s:ℝ) + 1) ^ (s + 1) * (s:ℝ) ^ s) =
      2 * ((s:ℝ) + 1) * (4 * (s:ℝ) * ((s:ℝ) + 1)) ^ s := by
    rw [h4, pow_succ, pow_mul]
    ring
  rw [hL, hR]
  have hpos : (0:ℝ) < 4 * (s:ℝ) * ((s:ℝ) + 1) + 1 - s := by nlinarith [sq_nonneg (s:ℝ)]
  have hDs : (0:ℝ) < (4 * (s:ℝ) * ((s:ℝ) + 1)) ^ s := pow_pos hD s
  refine lt_of_mul_lt_mul_right ?_ hpos.le
  have h1 := mul_le_mul_of_nonneg_left hb (show (0:ℝ) ≤ 2 * (s:ℝ) + 1 by linarith)
  have h2 := mul_pos hDs (show (0:ℝ) < 2 * (s:ℝ) ^ 2 + 2 * (s:ℝ) + 1 by nlinarith [sq_nonneg (s:ℝ)])
  nlinarith [h1, h2]

private theorem frac_bound {a V W : ℝ} (B k : ℕ) (hW : 0 < W) (h : a ^ B * W ^ k ≤ V ^ k) :
    (a / 2 ^ k) ^ B ≤ (V / (2 ^ B * W)) ^ k := by
  have hP : (0:ℝ) < (2 ^ B) ^ k := by positivity
  have hWk : (0:ℝ) < W ^ k := pow_pos hW k
  have e1 : ((2:ℝ) ^ k) ^ B = (2 ^ B) ^ k := by rw [← pow_mul, ← pow_mul, mul_comm]
  rw [div_pow, e1, div_pow, mul_pow, div_le_iff₀ hP, div_mul_eq_mul_div,
    le_div_iff₀ (mul_pos hP hWk)]
  calc a ^ B * ((2 ^ B) ^ k * W ^ k) = a ^ B * W ^ k * (2 ^ B) ^ k := by ring
    _ ≤ V ^ k * (2 ^ B) ^ k := mul_le_mul_of_nonneg_right h hP.le

/-- The heavy residues have proportion tending to `0`. -/
theorem heavy_ratio {s : ℕ} (hs : 1 ≤ s) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ k in atTop, ((heavy s k).card : ℝ) / 2 ^ k < δ := by
  have hs' : (0:ℝ) < s := by exact_mod_cast hs
  have hWpos : (0:ℝ) < ((s:ℝ) + 1) ^ (s + 1) * (s:ℝ) ^ s :=
    mul_pos (pow_pos (by linarith) _) (pow_pos hs' _)
  have hden : (0:ℝ) < 2 ^ (2 * s + 1) * (((s:ℝ) + 1) ^ (s + 1) * (s:ℝ) ^ s) :=
    mul_pos (by positivity) hWpos
  have hρ0 : (0:ℝ) ≤ ((2:ℝ) * s + 1) ^ (2 * s + 1) /
      (2 ^ (2 * s + 1) * (((s:ℝ) + 1) ^ (s + 1) * (s:ℝ) ^ s)) :=
    div_nonneg (by positivity) hden.le
  have hρ1 : ((2:ℝ) * s + 1) ^ (2 * s + 1) /
      (2 ^ (2 * s + 1) * (((s:ℝ) + 1) ^ (s + 1) * (s:ℝ) ^ s)) < 1 :=
    (div_lt_one hden).2 (rho_lt hs)
  have hT := tendsto_pow_atTop_nhds_zero_of_lt_one hρ0 hρ1
  filter_upwards [hT.eventually (gt_mem_nhds (show (0:ℝ) < δ ^ (2 * s + 1) by positivity))]
    with k hk
  by_contra hge
  push Not at hge
  have hnat : ((heavy s k).card : ℝ) ^ (2 * s + 1) * (((s:ℝ) + 1) ^ (s + 1) * (s:ℝ) ^ s) ^ k ≤
      (((2:ℝ) * s + 1) ^ (2 * s + 1)) ^ k := by
    exact_mod_cast heavy_count s k
  have hx := frac_bound (2 * s + 1) k hWpos hnat
  have h3 := pow_le_pow_left₀ hδ.le hge (2 * s + 1)
  linarith

/-- A count covered by the small starts and the heavy classes. -/
theorem cover {s k J N : ℕ} (P : ℕ → Prop) [DecidablePred P]
    (hP : ∀ r q, r < 2 ^ k → 1 ≤ q → q + 1 ≤ 2 ^ (J + 1) →
      (2 * s + 1) * odd k r < (s + 1) * k → ¬P (r + 2 ^ k * q))
    (hN : N ≤ 2 ^ k * 2 ^ (J + 1)) :
    ((range N).filter P).card ≤ 2 ^ k + (heavy s k).card * (N / 2 ^ k + 1) := by
  have hpos : 0 < 2 ^ k := by positivity
  have key : (range N).filter P ⊆ range (2 ^ k) ∪
      ((heavy s k ×ˢ range (N / 2 ^ k + 1)).image fun x : ℕ × ℕ => x.1 + 2 ^ k * x.2) := by
    intro n hn
    rw [mem_filter, mem_range] at hn
    rw [mem_union]
    by_cases hsmall : n < 2 ^ k
    · exact Or.inl (mem_range.2 hsmall)
    · right
      obtain ⟨r, q, hr, rfl⟩ : ∃ r q, r < 2 ^ k ∧ n = r + 2 ^ k * q :=
        ⟨n % 2 ^ k, n / 2 ^ k, Nat.mod_lt _ hpos, (Nat.mod_add_div n _).symm⟩
      have hnN := hn.1
      have hq1 : 1 ≤ q := by
        rcases Nat.eq_zero_or_pos q with h0 | h0
        · subst h0
          omega
        · exact h0
      have hqN : 2 ^ k * q ≤ N := by omega
      have hq2 : q + 1 ≤ 2 ^ (J + 1) := by
        by_contra hgt
        have h1 : 2 ^ k * 2 ^ (J + 1) ≤ 2 ^ k * q := Nat.mul_le_mul_left _ (by omega)
        omega
      by_cases hb : (s + 1) * k ≤ (2 * s + 1) * odd k r
      · refine mem_image.2 ⟨(r, q), mem_product.2 ⟨mem_filter.2 ⟨mem_range.2 hr, hb⟩, ?_⟩, rfl⟩
        exact mem_range.2 (Nat.lt_succ_of_le
          ((Nat.le_div_iff_mul_le hpos).2 (by rw [mul_comm]; exact hqN)))
      · exact absurd hn.2 (hP r q hr hq1 hq2 (not_le.1 hb))
  calc ((range N).filter P).card ≤ _ := card_le_card key
    _ ≤ (range (2 ^ k)).card + _ := card_union_le _ _
    _ ≤ 2 ^ k + (heavy s k ×ˢ range (N / 2 ^ k + 1)).card := by
        rw [card_range]
        exact Nat.add_le_add_left card_image_le _
    _ = 2 ^ k + (heavy s k).card * (N / 2 ^ k + 1) := by rw [card_product, card_range]

/-- A start `2^k ≤ n < 2^(k+J+1)` whose residue modulo `2^k` is not heavy falls below `n^c`
after `k` steps, once `k` is large enough for `s`, `J` and `c`. -/
theorem good_drop {s k J r q : ℕ} {c : ℝ} (hr : r < 2 ^ k) (hq1 : 1 ≤ q)
    (hq2 : q + 1 ≤ 2 ^ (J + 1)) (hg : (2 * s + 1) * odd k r < (s + 1) * k) (hc0 : 0 ≤ c)
    (hk : (2 * (s:ℝ) + 1) * ((J:ℝ) + 1) * Real.log 2 + ((s:ℝ) + 1) * k * Real.log 3 ≤
      (2 * (s:ℝ) + 1) * (c * k * Real.log 2)) :
    ((shortcutStep^[k] (r + 2 ^ k * q) : ℕ) : ℝ) < ((r + 2 ^ k * q : ℕ) : ℝ) ^ c := by
  have hnat : shortcutStep^[k] (r + 2 ^ k * q) < 3 ^ odd k r * 2 ^ (J + 1) := by
    have h := iterate_lt k r
    rw [Nat.div_eq_of_lt hr] at h
    rw [shortcutIterate_add_pow, ParityVectorBijection.slope_eq_three_pow_sum]
    calc shortcutStep^[k] r + 3 ^ odd k r * q < 3 ^ odd k r * (0 + 1) + 3 ^ odd k r * q :=
          Nat.add_lt_add_right h _
      _ = 3 ^ odd k r * (q + 1) := by ring
      _ ≤ 3 ^ odd k r * 2 ^ (J + 1) := Nat.mul_le_mul_left _ hq2
  have hreal : ((shortcutStep^[k] (r + 2 ^ k * q) : ℕ) : ℝ) <
      (3:ℝ) ^ odd k r * 2 ^ (J + 1) := by exact_mod_cast hnat
  have hL3 : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
  have hgR : (2 * (s:ℝ) + 1) * ((odd k r : ℕ) : ℝ) ≤ ((s:ℝ) + 1) * k := by
    exact_mod_cast hg.le
  have h1 : (2 * (s:ℝ) + 1) * ((odd k r : ℕ) : ℝ) * Real.log 3 ≤
      ((s:ℝ) + 1) * k * Real.log 3 := mul_le_mul_of_nonneg_right hgR hL3
  have key : ((odd k r : ℕ) : ℝ) * Real.log 3 + ((J:ℝ) + 1) * Real.log 2 ≤
      c * k * Real.log 2 := by
    have h2s : (0:ℝ) < 2 * (s:ℝ) + 1 := by positivity
    refine le_of_mul_le_mul_left ?_ h2s
    linarith
  have hJc : ((J + 1 : ℕ) : ℝ) = (J:ℝ) + 1 := by simp
  have h3 : (3:ℝ) ^ odd k r * 2 ^ (J + 1) ≤ ((2:ℝ) ^ k) ^ c := by
    rw [← Real.exp_log (show (0:ℝ) < 3 ^ odd k r * 2 ^ (J + 1) by positivity),
      Real.rpow_def_of_pos (show (0:ℝ) < 2 ^ k by positivity)]
    refine Real.exp_le_exp.2 ?_
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow, Real.log_pow,
      hJc]
    linarith
  have h4 : ((2:ℝ) ^ k) ^ c ≤ ((r + 2 ^ k * q : ℕ) : ℝ) ^ c := by
    refine Real.rpow_le_rpow (by positivity) ?_ hc0
    have h5 : 2 ^ k ≤ r + 2 ^ k * q := calc
      2 ^ k = 2 ^ k * 1 := (mul_one _).symm
      _ ≤ 2 ^ k * q := Nat.mul_le_mul_left _ hq1
      _ ≤ r + 2 ^ k * q := Nat.le_add_left _ _
    exact_mod_cast h5
  exact lt_of_lt_of_le hreal (h3.trans h4)

private theorem exists_s {c : ℝ} (hc : Real.log 3 / Real.log 4 < c) :
    ∃ s : ℕ, 1 ≤ s ∧ ((s:ℝ) + 1) * Real.log 3 < (2 * (s:ℝ) + 1) * (c * Real.log 2) := by
  have hL2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4:ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    norm_num
  have hc' : Real.log 3 < c * (2 * Real.log 2) := by
    rw [h4, div_lt_iff₀ (by linarith)] at hc
    exact hc
  have ha : 0 < 2 * (c * Real.log 2) - Real.log 3 := by linarith
  obtain ⟨m, hm⟩ := exists_nat_gt
    ((Real.log 3 - c * Real.log 2) / (2 * (c * Real.log 2) - Real.log 3))
  rw [div_lt_iff₀ ha] at hm
  refine ⟨m + 1, by omega, ?_⟩
  push_cast
  nlinarith [ha, hm]

open Classical in
/-- **Korec's theorem.** For every `c > log 3 / log 4`, the starts `n < N` all of whose shortcut
iterates are at least `n^c` have density `0`: almost every `n` has an iterate below `n^c`. -/
theorem density_zero (c : ℝ) (hc : Real.log 3 / Real.log 4 < c) :
    Tendsto (fun N : ℕ =>
      (((range N).filter fun n : ℕ =>
        ∀ j, (n:ℝ) ^ c ≤ ((shortcutStep^[j] n : ℕ) : ℝ)).card : ℝ) / N)
      atTop (𝓝 0) := by
  have hL3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hc0 : 0 ≤ c := (lt_trans (div_pos hL3 (Real.log_pos (by norm_num))) hc).le
  obtain ⟨s, hs, hη⟩ := exists_s hc
  rw [Metric.tendsto_atTop]
  intro ε hε
  have h2 : Tendsto (fun J : ℕ => ((1:ℝ) / 2) ^ J) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  obtain ⟨J, hJ⟩ := (h2.eventually (gt_mem_nhds (show (0:ℝ) < ε / 2 by positivity))).exists
  obtain ⟨K2, hK2⟩ := (heavy_ratio hs (show (0:ℝ) < ε / 8 by positivity)).exists_forall_of_atTop
  have hηpos : 0 < (2 * (s:ℝ) + 1) * (c * Real.log 2) - ((s:ℝ) + 1) * Real.log 3 := by linarith
  obtain ⟨K1, hK1⟩ := exists_nat_ge ((2 * (s:ℝ) + 1) * ((J:ℝ) + 1) * Real.log 2 /
    ((2 * (s:ℝ) + 1) * (c * Real.log 2) - ((s:ℝ) + 1) * Real.log 3))
  rw [div_le_iff₀ hηpos] at hK1
  refine ⟨2 ^ (max K1 K2 + J), fun N hN => ?_⟩
  have hNpos : 0 < N := lt_of_lt_of_le (by positivity) hN
  obtain ⟨L, hL1, hL2⟩ : ∃ L, 2 ^ L ≤ N ∧ N < 2 ^ (L + 1) :=
    ⟨Nat.log 2 N, Nat.pow_log_le_self 2 hNpos.ne', Nat.lt_pow_succ_log_self (by norm_num) N⟩
  have hLge : max K1 K2 + J < L + 1 := by
    by_contra hcon
    have h8 := Nat.pow_le_pow_right (show 0 < 2 by norm_num) (not_lt.1 hcon)
    have h9 : 2 ^ (max K1 K2 + J) ≤ N := hN
    omega
  have hK1L : K1 + J ≤ max K1 K2 + J := Nat.add_le_add_right (le_max_left K1 K2) J
  have hK2L : K2 + J ≤ max K1 K2 + J := Nat.add_le_add_right (le_max_right K1 K2) J
  obtain ⟨k, hkL⟩ : ∃ k, L = k + J := ⟨L - J, by omega⟩
  have hkK1 : K1 ≤ k := by omega
  have hkK2 : K2 ≤ k := by omega
  have hcond : (2 * (s:ℝ) + 1) * ((J:ℝ) + 1) * Real.log 2 + ((s:ℝ) + 1) * k * Real.log 3 ≤
      (2 * (s:ℝ) + 1) * (c * k * Real.log 2) := by
    have h5 : (K1:ℝ) * ((2 * (s:ℝ) + 1) * (c * Real.log 2) - ((s:ℝ) + 1) * Real.log 3) ≤
        k * ((2 * (s:ℝ) + 1) * (c * Real.log 2) - ((s:ℝ) + 1) * Real.log 3) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hkK1) hηpos.le
    nlinarith [h5, hK1]
  have hcount := cover (s := s) (k := k) (J := J) (N := N)
    (fun n : ℕ => ∀ j, (n:ℝ) ^ c ≤ ((shortcutStep^[j] n : ℕ) : ℝ))
    (fun r q hr hq1 hq2 hg hP =>
      absurd (hP k) (not_le.2 (good_drop hr hq1 hq2 hg hc0 hcond)))
    (by rw [← pow_add, show k + (J + 1) = L + 1 by omega]; exact hL2.le)
  have hbad := hK2 k hkK2
  have hNr : (0:ℝ) < N := by exact_mod_cast hNpos
  have h2k : (0:ℝ) < 2 ^ k := by positivity
  have h2J : (0:ℝ) < 2 ^ J := by positivity
  have hkN : (2:ℝ) ^ k * 2 ^ J ≤ N := by
    rw [← pow_add, ← hkL]
    exact_mod_cast hL1
  rw [div_pow, one_pow, div_lt_iff₀ h2J] at hJ
  have hsmall : (2:ℝ) ^ k < ε / 2 * N := calc
    (2:ℝ) ^ k = 2 ^ k * 1 := (mul_one _).symm
    _ < 2 ^ k * (ε / 2 * 2 ^ J) := mul_lt_mul_of_pos_left hJ h2k
    _ = ε / 2 * (2 ^ k * 2 ^ J) := by ring
    _ ≤ ε / 2 * N := mul_le_mul_of_nonneg_left hkN (by positivity)
  have h2kN : (2:ℝ) ^ k ≤ N :=
    le_trans (le_mul_of_one_le_right h2k.le (one_le_pow₀ (by norm_num))) hkN
  have hB : ((heavy s k).card : ℝ) ≤ ε / 8 * 2 ^ k := by
    rw [div_lt_iff₀ h2k] at hbad
    exact hbad.le
  have hQ : ((N / 2 ^ k : ℕ) : ℝ) * 2 ^ k ≤ N := by
    exact_mod_cast Nat.div_mul_le_self N (2 ^ k)
  have hcR : (((range N).filter fun n : ℕ =>
      ∀ j, (n:ℝ) ^ c ≤ ((shortcutStep^[j] n : ℕ) : ℝ)).card : ℝ) ≤
      2 ^ k + ((heavy s k).card : ℝ) * (((N / 2 ^ k : ℕ) : ℝ) + 1) := by
    exact_mod_cast hcount
  have hprod : ((heavy s k).card : ℝ) * (((N / 2 ^ k : ℕ) : ℝ) + 1) ≤
      ε / 8 * 2 ^ k * (((N / 2 ^ k : ℕ) : ℝ) + 1) :=
    mul_le_mul_of_nonneg_right hB (by positivity)
  have h6 : ε / 8 * (((N / 2 ^ k : ℕ) : ℝ) * 2 ^ k + 2 ^ k) ≤ ε / 8 * ((N:ℝ) + N) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have h7 : 0 < ε * N := mul_pos hε hNr
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity), div_lt_iff₀ hNr]
  nlinarith [hcR, hprod, h6, hsmall, h7]

open Classical in
/-- **Korec's theorem for `collatzStep`.** For every `c > log 3 / log 4`, almost every `n` has
a Collatz iterate below `n^c`. -/
theorem density_zero_collatz (c : ℝ) (hc : Real.log 3 / Real.log 4 < c) :
    Tendsto (fun N : ℕ =>
      (((range N).filter fun n : ℕ =>
        ∀ j, (n:ℝ) ^ c ≤ ((collatzStep^[j] n : ℕ) : ℝ)).card : ℝ) / N)
      atTop (𝓝 0) := by
  refine squeeze_zero (fun N => by positivity) (fun N => ?_) (density_zero c hc)
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  refine Nat.cast_le.2 (card_le_card fun n hn => ?_)
  simp only [mem_filter] at hn ⊢
  refine ⟨hn.1, fun j => ?_⟩
  obtain ⟨i, hi⟩ := NoShortCollatzCycle.shortcut_in_orbit n j
  rw [hi]
  exact hn.2 i

/-! ## Power saving -/

/-- The heavy share decays geometrically: for some `u ≥ 1`,
`#heavy^((2s+1)u) · 2^k ≤ (2^k)^((2s+1)u)` at every level `k`. -/
theorem exists_heavy_exponent {s : ℕ} (hs : 1 ≤ s) :
    ∃ u : ℕ, 0 < u ∧ ∀ k,
      (heavy s k).card ^ ((2 * s + 1) * u) * 2 ^ k ≤ (2 ^ k) ^ ((2 * s + 1) * u) := by
  have hs' : (0:ℝ) < s := by exact_mod_cast hs
  have hWpos : (0:ℝ) < ((s:ℝ) + 1) ^ (s + 1) * (s:ℝ) ^ s :=
    mul_pos (pow_pos (by linarith) _) (pow_pos hs' _)
  have hden : (0:ℝ) < 2 ^ (2 * s + 1) * (((s:ℝ) + 1) ^ (s + 1) * (s:ℝ) ^ s) :=
    mul_pos (by positivity) hWpos
  have hρ0 : (0:ℝ) ≤ ((2:ℝ) * s + 1) ^ (2 * s + 1) /
      (2 ^ (2 * s + 1) * (((s:ℝ) + 1) ^ (s + 1) * (s:ℝ) ^ s)) :=
    div_nonneg (by positivity) hden.le
  have hρ1 : ((2:ℝ) * s + 1) ^ (2 * s + 1) /
      (2 ^ (2 * s + 1) * (((s:ℝ) + 1) ^ (s + 1) * (s:ℝ) ^ s)) < 1 :=
    (div_lt_one hden).2 (rho_lt hs)
  have hT := tendsto_pow_atTop_nhds_zero_of_lt_one hρ0 hρ1
  obtain ⟨u0, hu0⟩ :=
    (hT.eventually (gt_mem_nhds (show (0:ℝ) < 1 / 2 by norm_num))).exists_forall_of_atTop
  refine ⟨u0 + 1, Nat.succ_pos _, fun k => ?_⟩
  have hu := hu0 (u0 + 1) (Nat.le_succ _)
  have hnat : ((heavy s k).card : ℝ) ^ (2 * s + 1) * (((s:ℝ) + 1) ^ (s + 1) * (s:ℝ) ^ s) ^ k ≤
      (((2:ℝ) * s + 1) ^ (2 * s + 1)) ^ k := by
    exact_mod_cast heavy_count s k
  have hx := frac_bound (2 * s + 1) k hWpos hnat
  have h2k : (0:ℝ) < 2 ^ k := by positivity
  have hP : (0:ℝ) < ((2:ℝ) ^ k) ^ ((2 * s + 1) * (u0 + 1)) := pow_pos h2k _
  have h1 : (((heavy s k).card : ℝ) / 2 ^ k) ^ ((2 * s + 1) * (u0 + 1)) ≤ 1 / 2 ^ k := by
    calc (((heavy s k).card : ℝ) / 2 ^ k) ^ ((2 * s + 1) * (u0 + 1))
        = ((((heavy s k).card : ℝ) / 2 ^ k) ^ (2 * s + 1)) ^ (u0 + 1) := pow_mul _ _ _
      _ ≤ ((((2:ℝ) * s + 1) ^ (2 * s + 1) /
          (2 ^ (2 * s + 1) * (((s:ℝ) + 1) ^ (s + 1) * (s:ℝ) ^ s))) ^ k) ^ (u0 + 1) :=
          pow_le_pow_left₀ (by positivity) hx _
      _ = ((((2:ℝ) * s + 1) ^ (2 * s + 1) /
          (2 ^ (2 * s + 1) * (((s:ℝ) + 1) ^ (s + 1) * (s:ℝ) ^ s))) ^ (u0 + 1)) ^ k :=
          pow_right_comm _ _ _
      _ ≤ (1 / 2) ^ k := pow_le_pow_left₀ (pow_nonneg hρ0 _) hu.le k
      _ = 1 / 2 ^ k := one_div_pow _ _
  rw [div_pow, div_le_iff₀ hP, one_div, ← div_eq_inv_mul, le_div_iff₀ h2k] at h1
  exact_mod_cast h1

theorem add_pow_le_two_pow (X Y E : ℕ) : (X + Y) ^ E ≤ 2 ^ E * (X ^ E + Y ^ E) := by
  rcases le_total X Y with h | h
  · calc (X + Y) ^ E ≤ (2 * Y) ^ E := Nat.pow_le_pow_left (by omega) E
      _ = 2 ^ E * Y ^ E := mul_pow 2 Y E
      _ ≤ 2 ^ E * (X ^ E + Y ^ E) := Nat.mul_le_mul_left _ (Nat.le_add_left _ _)
  · calc (X + Y) ^ E ≤ (2 * X) ^ E := Nat.pow_le_pow_left (by omega) E
      _ = 2 ^ E * X ^ E := mul_pow 2 X E
      _ ≤ 2 ^ E * (X ^ E + Y ^ E) := Nat.mul_le_mul_left _ (Nat.le_add_right _ _)

theorem pow_cancel {Y M E t : ℕ} (ht : t ≤ E) (hM : 0 < M) (h : Y ^ E * M ^ t ≤ M ^ E) :
    Y ^ E ≤ M ^ (E - t) := by
  have e : M ^ E = M ^ (E - t) * M ^ t := by rw [← pow_add, Nat.sub_add_cancel ht]
  rw [e] at h
  exact Nat.le_of_mul_le_mul_right h (pow_pos hM t)

theorem pow_lift {Y D k L t : ℕ} (hYD : Y ^ D * 2 ^ k ≤ (2 ^ (L + 1)) ^ D)
    (hk2 : t * (L + 1) ≤ k * (t + 1)) :
    Y ^ (D * (t + 1)) * (2 ^ (L + 1)) ^ t ≤ (2 ^ (L + 1)) ^ (D * (t + 1)) := by
  calc Y ^ (D * (t + 1)) * (2 ^ (L + 1)) ^ t = Y ^ (D * (t + 1)) * 2 ^ (t * (L + 1)) := by ring
    _ ≤ Y ^ (D * (t + 1)) * 2 ^ (k * (t + 1)) :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) hk2)
    _ = (Y ^ D * 2 ^ k) ^ (t + 1) := by ring
    _ ≤ ((2 ^ (L + 1)) ^ D) ^ (t + 1) := Nat.pow_le_pow_left hYD _
    _ = (2 ^ (L + 1)) ^ (D * (t + 1)) := by ring

/-- The arithmetic of the two contributions: with `2^L ≤ N`, `L = k + J`,
`J + 1 = ⌊(L+1)/(t+1)⌋` and `h^D 2^k ≤ (2^k)^D`, a count `≤ 2^k + h 2^(J+1)` has
`E`-th power at most `2^E (4^(tD) + 2^E) N^(E-1)`, `E = D (t+1)`. -/
theorem count_pow_le {t D L k J h N cnt : ℕ} (ht : 1 ≤ t) (hD : 1 ≤ D) (hkJ : k + J = L)
    (h1 : (t + 1) * (J + 1) ≤ L + 1) (h2 : L + 1 < (t + 1) * (J + 1 + 1)) (hNL : 2 ^ L ≤ N)
    (hh : h ^ D * 2 ^ k ≤ (2 ^ k) ^ D) (hcnt : cnt ≤ 2 ^ k + h * 2 ^ (J + 1)) :
    cnt ^ (D * (t + 1)) ≤
      2 ^ (D * (t + 1)) * (4 ^ (t * D) + 2 ^ (D * (t + 1))) * N ^ (D * (t + 1) - 1) := by
  have e : (k + J) * (t + 1) = L * (t + 1) := by rw [hkJ]
  have hk1 : k * (t + 1) ≤ L * t + 2 * t := by nlinarith [e, h2]
  have hk2 : t * (L + 1) ≤ k * (t + 1) := by nlinarith [e, h1]
  have hN0 : 0 < N := lt_of_lt_of_le (by positivity) hNL
  have hE : t + 1 ≤ D * (t + 1) := Nat.le_mul_of_pos_left _ (by omega)
  have hE1 : t * D + 1 ≤ D * (t + 1) := by nlinarith [hD]
  have hX1 : (2 ^ k) ^ (t + 1) ≤ N ^ t * 4 ^ t := by
    calc (2 ^ k) ^ (t + 1) = 2 ^ (k * (t + 1)) := (pow_mul 2 k (t + 1)).symm
      _ ≤ 2 ^ (L * t + 2 * t) := Nat.pow_le_pow_right (by norm_num) hk1
      _ = (2 ^ L) ^ t * (2 ^ 2) ^ t := by rw [pow_add, pow_mul 2 L t, pow_mul 2 2 t]
      _ = (2 ^ L) ^ t * 4 ^ t := by norm_num
      _ ≤ N ^ t * 4 ^ t := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hNL t)
  have hXE : (2 ^ k) ^ (D * (t + 1)) ≤ 4 ^ (t * D) * N ^ (D * (t + 1) - 1) := by
    calc (2 ^ k) ^ (D * (t + 1)) = ((2 ^ k) ^ (t + 1)) ^ D := by
          rw [mul_comm D (t + 1)]
          exact pow_mul (2 ^ k) (t + 1) D
      _ ≤ (N ^ t * 4 ^ t) ^ D := Nat.pow_le_pow_left hX1 D
      _ = 4 ^ (t * D) * N ^ (t * D) := by ring
      _ ≤ 4 ^ (t * D) * N ^ (D * (t + 1) - 1) :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hN0 (by omega))
  have hM : 0 < 2 ^ (L + 1) := by positivity
  have hYD : (h * 2 ^ (J + 1)) ^ D * 2 ^ k ≤ (2 ^ (L + 1)) ^ D := by
    calc (h * 2 ^ (J + 1)) ^ D * 2 ^ k = h ^ D * 2 ^ k * (2 ^ (J + 1)) ^ D := by ring
      _ ≤ (2 ^ k) ^ D * (2 ^ (J + 1)) ^ D := Nat.mul_le_mul_right _ hh
      _ = (2 ^ (L + 1)) ^ D := by
          rw [← hkJ]
          ring
  have hYE2 : (h * 2 ^ (J + 1)) ^ (D * (t + 1)) ≤ (2 ^ (L + 1)) ^ (D * (t + 1) - t) :=
    pow_cancel (by omega) hM (pow_lift hYD hk2)
  have h2N : 2 ^ (L + 1) ≤ 2 * N := by
    calc 2 ^ (L + 1) = 2 * 2 ^ L := by ring
      _ ≤ 2 * N := Nat.mul_le_mul_left 2 hNL
  have hYE : (h * 2 ^ (J + 1)) ^ (D * (t + 1)) ≤
      2 ^ (D * (t + 1)) * N ^ (D * (t + 1) - 1) := by
    calc (h * 2 ^ (J + 1)) ^ (D * (t + 1)) ≤ (2 ^ (L + 1)) ^ (D * (t + 1) - t) := hYE2
      _ ≤ (2 * N) ^ (D * (t + 1) - t) := Nat.pow_le_pow_left h2N _
      _ ≤ (2 * N) ^ (D * (t + 1) - 1) := Nat.pow_le_pow_right (by omega) (by omega)
      _ = 2 ^ (D * (t + 1) - 1) * N ^ (D * (t + 1) - 1) := mul_pow _ _ _
      _ ≤ 2 ^ (D * (t + 1)) * N ^ (D * (t + 1) - 1) :=
          Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) (Nat.sub_le _ _))
  calc cnt ^ (D * (t + 1)) ≤ (2 ^ k + h * 2 ^ (J + 1)) ^ (D * (t + 1)) :=
        Nat.pow_le_pow_left hcnt _
    _ ≤ 2 ^ (D * (t + 1)) *
          ((2 ^ k) ^ (D * (t + 1)) + (h * 2 ^ (J + 1)) ^ (D * (t + 1))) :=
        add_pow_le_two_pow _ _ _
    _ ≤ 2 ^ (D * (t + 1)) * (4 ^ (t * D) * N ^ (D * (t + 1) - 1) +
          2 ^ (D * (t + 1)) * N ^ (D * (t + 1) - 1)) :=
        Nat.mul_le_mul_left _ (Nat.add_le_add hXE hYE)
    _ = 2 ^ (D * (t + 1)) * (4 ^ (t * D) + 2 ^ (D * (t + 1))) * N ^ (D * (t + 1) - 1) := by
        rw [← Nat.add_mul, Nat.mul_assoc]

/-- `count_pow_le` for every `N ≥ 1`: below `2^t` the count is at most `N < 2^t`. -/
theorem final_bound {t D L N cnt : ℕ} (ht : 1 ≤ t) (hD : 1 ≤ D) (hNpos : 0 < N)
    (hL1 : 2 ^ L ≤ N) (hL2 : N < 2 ^ (L + 1)) (hcard : cnt ≤ N)
    (hbig : t ≤ L → ∃ k J h, k + J = L ∧ (t + 1) * (J + 1) ≤ L + 1 ∧
      L + 1 < (t + 1) * (J + 1 + 1) ∧ h ^ D * 2 ^ k ≤ (2 ^ k) ^ D ∧
      cnt ≤ 2 ^ k + h * 2 ^ (J + 1)) :
    cnt ^ (D * (t + 1)) ≤
      (2 ^ (t * (D * (t + 1))) + 2 ^ (D * (t + 1)) * (4 ^ (t * D) + 2 ^ (D * (t + 1)))) *
        N ^ (D * (t + 1) - 1) := by
  have hNE : 0 < N ^ (D * (t + 1) - 1) := pow_pos hNpos _
  rcases Nat.lt_or_ge L t with hLt | hLt
  · have hN2 : N ≤ 2 ^ t :=
      le_trans hL2.le (Nat.pow_le_pow_right (by norm_num) (by omega))
    calc cnt ^ (D * (t + 1)) ≤ (2 ^ t) ^ (D * (t + 1)) :=
          Nat.pow_le_pow_left (le_trans hcard hN2) _
      _ = 2 ^ (t * (D * (t + 1))) := (pow_mul _ _ _).symm
      _ ≤ 2 ^ (t * (D * (t + 1))) + 2 ^ (D * (t + 1)) * (4 ^ (t * D) + 2 ^ (D * (t + 1))) :=
          Nat.le_add_right _ _
      _ ≤ (2 ^ (t * (D * (t + 1))) + 2 ^ (D * (t + 1)) * (4 ^ (t * D) + 2 ^ (D * (t + 1)))) *
          N ^ (D * (t + 1) - 1) := Nat.le_mul_of_pos_right _ hNE
  · obtain ⟨k, J, h, hkJ, h1, h2, hh, hc⟩ := hbig hLt
    exact le_trans (count_pow_le ht hD hkJ h1 h2 hL1 hh hc)
      (Nat.mul_le_mul_right _ (Nat.le_add_left _ _))

open Classical in
/-- **Korec's theorem with a power saving.** For every `c > log 3 / log 4` there are `E ≥ 1`
and `C` such that the starts `n < N` all of whose shortcut iterates are at least `n^c` number
at most `C^(1/E) N^(1 - 1/E)`: their count `A` satisfies `A^E ≤ C N^(E-1)`. -/
theorem power_saving (c : ℝ) (hc : Real.log 3 / Real.log 4 < c) :
    ∃ E C : ℕ, 0 < E ∧ ∀ N : ℕ,
      ((range N).filter fun n : ℕ =>
        ∀ j, (n:ℝ) ^ c ≤ ((shortcutStep^[j] n : ℕ) : ℝ)).card ^ E ≤ C * N ^ (E - 1) := by
  have hL3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hc0 : 0 ≤ c := (lt_trans (div_pos hL3 (Real.log_pos (by norm_num))) hc).le
  obtain ⟨s, hs, hη⟩ := exists_s hc
  have hηpos : 0 < (2 * (s:ℝ) + 1) * (c * Real.log 2) - ((s:ℝ) + 1) * Real.log 3 := by linarith
  obtain ⟨u, hu, hheavy⟩ := exists_heavy_exponent hs
  obtain ⟨t0, ht0⟩ := exists_nat_ge ((2 * (s:ℝ) + 1) * Real.log 2 /
    ((2 * (s:ℝ) + 1) * (c * Real.log 2) - ((s:ℝ) + 1) * Real.log 3))
  rw [div_le_iff₀ hηpos] at ht0
  have htκ : (2 * (s:ℝ) + 1) * Real.log 2 ≤ ((t0:ℝ) + 1) *
      ((2 * (s:ℝ) + 1) * (c * Real.log 2) - ((s:ℝ) + 1) * Real.log 3) := by
    nlinarith [ht0, hηpos]
  obtain ⟨D, hDdef⟩ : ∃ D, D = (2 * s + 1) * u := ⟨_, rfl⟩
  have hD : 1 ≤ D := by
    rw [hDdef]
    exact Nat.mul_pos (by omega) hu
  rw [← hDdef] at hheavy
  have hE0 : 0 < D * (t0 + 1 + 1) := Nat.mul_pos hD (by omega)
  refine ⟨D * (t0 + 1 + 1), 2 ^ ((t0 + 1) * (D * (t0 + 1 + 1))) +
    2 ^ (D * (t0 + 1 + 1)) * (4 ^ ((t0 + 1) * D) + 2 ^ (D * (t0 + 1 + 1))), hE0, fun N => ?_⟩
  rcases Nat.eq_zero_or_pos N with hN0 | hNpos
  · subst hN0
    rw [range_zero, filter_empty, card_empty, zero_pow hE0.ne']
    exact Nat.zero_le _
  · have hL1 : 2 ^ Nat.log 2 N ≤ N := Nat.pow_log_le_self 2 hNpos.ne'
    have hL2 : N < 2 ^ (Nat.log 2 N + 1) := Nat.lt_pow_succ_log_self (by norm_num) N
    obtain ⟨L, hLdef⟩ : ∃ L, L = Nat.log 2 N := ⟨_, rfl⟩
    rw [← hLdef] at hL1 hL2
    refine final_bound (t := t0 + 1) (L := L) (by omega) hD hNpos hL1 hL2 ?_ (fun hLt => ?_)
    · exact le_trans (card_filter_le _ _) (card_range N).le
    · have hj1 : 0 < (L + 1) / (t0 + 1 + 1) := Nat.div_pos (by omega) (by omega)
      obtain ⟨J, hJ⟩ : ∃ J, (L + 1) / (t0 + 1 + 1) = J + 1 :=
        ⟨(L + 1) / (t0 + 1 + 1) - 1, by omega⟩
      have h1 : (t0 + 1 + 1) * (J + 1) ≤ L + 1 := by
        rw [← hJ]
        exact Nat.mul_div_le _ _
      have h2 : L + 1 < (t0 + 1 + 1) * (J + 1 + 1) := by
        have h := Nat.lt_mul_div_succ (L + 1) (show 0 < t0 + 1 + 1 by omega)
        rw [hJ] at h
        exact h
      have hJL : J ≤ L := by
        have h := Nat.div_le_self (L + 1) (t0 + 1 + 1)
        omega
      obtain ⟨k, hk⟩ : ∃ k, k + J = L := ⟨L - J, by omega⟩
      have htJ : (t0 + 1) * (J + 1) ≤ k := by nlinarith [h1, hk]
      have htJr : ((t0:ℝ) + 1) * ((J:ℝ) + 1) ≤ k := by exact_mod_cast htJ
      have ha : ((J:ℝ) + 1) * ((2 * (s:ℝ) + 1) * Real.log 2) ≤ ((J:ℝ) + 1) * (((t0:ℝ) + 1) *
          ((2 * (s:ℝ) + 1) * (c * Real.log 2) - ((s:ℝ) + 1) * Real.log 3)) :=
        mul_le_mul_of_nonneg_left htκ (by positivity)
      have hb : ((t0:ℝ) + 1) * ((J:ℝ) + 1) *
          ((2 * (s:ℝ) + 1) * (c * Real.log 2) - ((s:ℝ) + 1) * Real.log 3) ≤
          (k:ℝ) * ((2 * (s:ℝ) + 1) * (c * Real.log 2) - ((s:ℝ) + 1) * Real.log 3) :=
        mul_le_mul_of_nonneg_right htJr hηpos.le
      have hcond : (2 * (s:ℝ) + 1) * ((J:ℝ) + 1) * Real.log 2 +
          ((s:ℝ) + 1) * k * Real.log 3 ≤ (2 * (s:ℝ) + 1) * (c * k * Real.log 2) := by
        nlinarith [ha, hb]
      have hcount := cover (s := s) (k := k) (J := J) (N := N)
        (fun n : ℕ => ∀ j, (n:ℝ) ^ c ≤ ((shortcutStep^[j] n : ℕ) : ℝ))
        (fun r q hr hq1 hq2 hg hP =>
          absurd (hP k) (not_le.2 (good_drop hr hq1 hq2 hg hc0 hcond)))
        (by rw [← pow_add, show k + (J + 1) = L + 1 by omega]; exact hL2.le)
      have hdiv : N / 2 ^ k + 1 ≤ 2 ^ (J + 1) := by
        have h : N < 2 ^ k * 2 ^ (J + 1) := by
          rw [← pow_add, show k + (J + 1) = L + 1 by omega]
          exact hL2
        exact Nat.succ_le_of_lt (Nat.div_lt_of_lt_mul h)
      exact ⟨k, J, (heavy s k).card, hk, h1, h2, hheavy k,
        le_trans hcount (Nat.add_le_add_left (Nat.mul_le_mul_left _ hdiv) _)⟩

end CollatzConjecture.KorecDensity
