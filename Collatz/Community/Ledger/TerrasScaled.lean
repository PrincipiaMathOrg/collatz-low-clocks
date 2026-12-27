import Mathlib
import Collatz.Community.Ledger.TerrasBadCount

/-! # Almost every start falls below `n / M` (Terras, scaled)

For fixed `m`, call `r < 2^k` bad if its first `k` shortcut steps have `e` odd steps with
`2^k ≤ 3^(e+m)`. The weight argument of `TerrasBadCount` gives
`bad_count`: `#bad^8 · 1944^k · 2^(8m) ≤ 390625^k · 3^(8m)`, so `#bad / 2^k → 0` as `k → ∞`.
On a good class `r + 2^k t`, `T^k` has slope `3^e` with `3^(e+m) < 2^k`, so
`n ≤ 3^m T^k n` forces `t ≤ 3^m T^k r` (`stuck_count`).

`density_zero`: the starts `n < N` with `n ≤ 3^m T^j n` for every `j` have density `0`.
`density_zero_mul`: for every `M`, almost every `n` has some `j` with `M · T^j n < n`.
`tendsto_zero_of_cover` is the counting-to-density step, stated once for any such cover. -/

namespace CollatzConjecture.TerrasScaled



open CollatzConjecture Finset Filter Topology TerrasBadCount ParityVectorBijection

/-- Residues bad at level `k` with shift `m`. -/
abbrev bad (m k : ℕ) : Finset ℕ := (range (2 ^ k)).filter (fun r => 2 ^ k ≤ 3 ^ (odd k r + m))

theorem weight_bad {k e m : ℕ} (h : 5 * k ≤ 8 * (e + m)) (he : e ≤ k) :
    1944 ^ k * 2 ^ (8 * m) ≤ (3 ^ e * 2 ^ (k - e)) ^ 8 * 3 ^ (8 * m) := by
  obtain ⟨d, hd⟩ : ∃ d, 8 * (e + m) = 5 * k + d := ⟨8 * (e + m) - 5 * k, by omega⟩
  have e1 : 8 * (k - e) + d = 3 * k + 8 * m := by omega
  calc 1944 ^ k * 2 ^ (8 * m) = 3 ^ (5 * k) * 2 ^ (3 * k + 8 * m) := by
        rw [pow_add, show (1944 : ℕ) = 3 ^ 5 * 2 ^ 3 by norm_num, mul_pow, ← pow_mul, ← pow_mul]
        ring
    _ = 3 ^ (5 * k) * (2 ^ (8 * (k - e)) * 2 ^ d) := by rw [← pow_add, e1]
    _ ≤ 3 ^ (5 * k) * (2 ^ (8 * (k - e)) * 3 ^ d) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by norm_num) d))
    _ = 3 ^ (8 * (e + m)) * 2 ^ (8 * (k - e)) := by rw [hd, pow_add]; ring
    _ = (3 ^ e * 2 ^ (k - e)) ^ 8 * 3 ^ (8 * m) := by
        rw [mul_add, pow_add, mul_pow, ← pow_mul, ← pow_mul, mul_comm e 8, mul_comm (k - e) 8]
        ring

theorem bad_count (m k : ℕ) :
    (bad m k).card ^ 8 * 1944 ^ k * 2 ^ (8 * m) ≤ 390625 ^ k * 3 ^ (8 * m) := by
  set B := bad m k
  rcases B.eq_empty_or_nonempty with h | h
  · rw [h]
    simp
  obtain ⟨n₀, hn₀, hmin⟩ := B.exists_min_image (weight k) h
  have hsum : B.card * weight k n₀ ≤ 5 ^ k := calc
    B.card * weight k n₀ = ∑ _n ∈ B, weight k n₀ := by rw [sum_const, smul_eq_mul]
    _ ≤ ∑ n ∈ B, weight k n := sum_le_sum hmin
    _ ≤ ∑ n ∈ range (2 ^ k), weight k n := sum_le_sum_of_subset (filter_subset _ _)
    _ = 5 ^ k := weight_sum k
  have hw : 1944 ^ k * 2 ^ (8 * m) ≤ weight k n₀ ^ 8 * 3 ^ (8 * m) :=
    weight_bad (five_le_eight (mem_filter.1 hn₀).2) (odd_le k n₀)
  calc B.card ^ 8 * 1944 ^ k * 2 ^ (8 * m) = B.card ^ 8 * (1944 ^ k * 2 ^ (8 * m)) := by ring
    _ ≤ B.card ^ 8 * (weight k n₀ ^ 8 * 3 ^ (8 * m)) := Nat.mul_le_mul_left _ hw
    _ = (B.card * weight k n₀) ^ 8 * 3 ^ (8 * m) := by rw [mul_pow]; ring
    _ ≤ (5 ^ k) ^ 8 * 3 ^ (8 * m) := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hsum 8)
    _ = 390625 ^ k * 3 ^ (8 * m) := by rw [← pow_mul, mul_comm k 8, pow_mul]; norm_num

theorem stuck_count (m k N : ℕ) :
    ((range N).filter fun n => n ≤ 3 ^ m * shortcutStep^[k] n).card ≤
      (bad m k).card * (N / 2 ^ k + 1) + ∑ r ∈ range (2 ^ k), (3 ^ m * shortcutStep^[k] r + 1) := by
  set A := (bad m k ×ˢ range (N / 2 ^ k + 1)).image fun x : ℕ × ℕ => x.1 + 2 ^ k * x.2
  set B := ((range (2 ^ k)).sigma fun r => range (3 ^ m * shortcutStep^[k] r + 1)).image
    fun x : (_ : ℕ) × ℕ => x.1 + 2 ^ k * x.2
  have hpos : 0 < 2 ^ k := by positivity
  have key : (range N).filter (fun n => n ≤ 3 ^ m * shortcutStep^[k] n) ⊆ A ∪ B := by
    intro n hn
    rw [mem_filter, mem_range] at hn
    obtain ⟨r, q, hr, rfl⟩ : ∃ r q, r < 2 ^ k ∧ n = r + 2 ^ k * q :=
      ⟨n % 2 ^ k, n / 2 ^ k, Nat.mod_lt _ hpos, (Nat.mod_add_div n _).symm⟩
    rw [mem_union]
    by_cases hb : 2 ^ k ≤ 3 ^ (odd k r + m)
    · left
      have hq : 2 ^ k * q ≤ N := by omega
      refine mem_image.2 ⟨(r, q), mem_product.2 ⟨mem_filter.2 ⟨mem_range.2 hr, hb⟩, ?_⟩, rfl⟩
      exact mem_range.2 (Nat.lt_succ_of_le ((Nat.le_div_iff_mul_le hpos).2 (by rw [mul_comm]; exact hq)))
    · right
      push_neg at hb
      have hs : shortcutSlope k r * 3 ^ m < 2 ^ k := by
        rw [slope_eq_three_pow_sum, ← pow_add]; exact hb
      have h1 := hn.2
      rw [shortcutIterate_add_pow] at h1
      have h2 : (shortcutSlope k r * 3 ^ m + 1) * q ≤ 2 ^ k * q := Nat.mul_le_mul_right q hs
      have h3 : 3 ^ m * (shortcutStep^[k] r + shortcutSlope k r * q) =
          3 ^ m * shortcutStep^[k] r + shortcutSlope k r * 3 ^ m * q := by ring
      rw [h3] at h1
      rw [add_mul, one_mul] at h2
      have hq : q < 3 ^ m * shortcutStep^[k] r + 1 := by
        generalize shortcutSlope k r * 3 ^ m * q = X at *
        generalize 2 ^ k * q = Y at *
        generalize 3 ^ m * shortcutStep^[k] r = Z at *
        omega
      exact mem_image.2 ⟨⟨r, q⟩, mem_sigma.2 ⟨mem_range.2 hr, mem_range.2 hq⟩, rfl⟩
  calc _ ≤ (A ∪ B).card := card_le_card key
    _ ≤ A.card + B.card := card_union_le _ _
    _ ≤ (bad m k ×ˢ range (N / 2 ^ k + 1)).card +
        ((range (2 ^ k)).sigma fun r => range (3 ^ m * shortcutStep^[k] r + 1)).card :=
      Nat.add_le_add card_image_le card_image_le
    _ = _ := by rw [card_product, card_sigma, card_range]; simp only [card_range]

theorem bad_ratio (m : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ k in atTop, ((bad m k).card : ℝ) / 2 ^ k < δ := by
  set c : ℝ := 3 ^ (8 * m) / 2 ^ (8 * m) with hc
  have hρ : Tendsto (fun k : ℕ => c * ((390625 : ℝ) / 497664) ^ k) atTop (𝓝 0) := by
    have := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 390625 / 497664)
      (by norm_num)).const_mul c
    rwa [mul_zero] at this
  filter_upwards [hρ.eventually (gt_mem_nhds (show (0 : ℝ) < δ ^ 8 by positivity))] with k hk
  by_contra hge
  push_neg at hge
  have hnat : ((bad m k).card : ℝ) ^ 8 * 1944 ^ k * 2 ^ (8 * m) ≤ 390625 ^ k * 3 ^ (8 * m) := by
    exact_mod_cast bad_count m k
  have h256 : ((2 : ℝ) ^ k) ^ 8 = 256 ^ k := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
  have h497 : (497664 : ℝ) ^ k = 1944 ^ k * 256 ^ k := by rw [← mul_pow]; norm_num
  have hx : (((bad m k).card : ℝ) / 2 ^ k) ^ 8 ≤ c * ((390625 : ℝ) / 497664) ^ k := by
    rw [div_pow, h256, div_pow, h497, div_le_iff₀ (by positivity)]
    have e : c * ((390625 : ℝ) ^ k / (1944 ^ k * 256 ^ k)) * 256 ^ k =
        390625 ^ k * 3 ^ (8 * m) / (1944 ^ k * 2 ^ (8 * m)) := by
      rw [hc]; field_simp
    rw [e, le_div_iff₀ (by positivity)]
    linarith
  have := pow_le_pow_left₀ hδ.le hge 8
  linarith

/-- Counting to density: a count covered at every level `k` by `(b_k + 1)(N/2^k + 1) + C_k`,
with `b_k / 2^k → 0`, has density `0`. -/
theorem tendsto_zero_of_cover (f b C : ℕ → ℕ)
    (hb : ∀ δ : ℝ, 0 < δ → ∀ᶠ k in atTop, (b k : ℝ) / 2 ^ k < δ)
    (hf : ∀ k N, f N ≤ (b k + 1) * (N / 2 ^ k + 1) + C k) :
    Tendsto (fun N : ℕ => (f N : ℝ) / N) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have h2 : Tendsto (fun k : ℕ => ((1 : ℝ) / 2) ^ k) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  obtain ⟨k, hk1, hk2⟩ := ((hb (ε / 4) (by positivity)).and
    (h2.eventually (gt_mem_nhds (show (0 : ℝ) < ε / 4 by positivity)))).exists
  rw [div_pow, one_pow] at hk2
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (4 * ((b k : ℝ) + 1 + C k) / ε)
  refine ⟨N₀ + 1, fun N hN => ?_⟩
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.2 (by omega)
  have hc : (f N : ℝ) ≤ (b k + 1) * (((N / 2 ^ k : ℕ) : ℝ) + 1) + C k := by exact_mod_cast hf k N
  have hdiv : ((N / 2 ^ k : ℕ) : ℝ) ≤ (N : ℝ) / 2 ^ k := by
    have := Nat.cast_div_le (α := ℝ) (m := N) (n := 2 ^ k)
    simpa using this
  have hD : 4 * ((b k : ℝ) + 1 + C k) < ε * N := by
    have h' : 4 * ((b k : ℝ) + 1 + C k) / ε < N :=
      lt_of_lt_of_le hN₀ (by exact_mod_cast (by omega : N₀ ≤ N))
    rw [div_lt_iff₀ hε] at h'
    linarith
  have hbN : (N : ℝ) * ((b k : ℝ) / 2 ^ k + 1 / 2 ^ k) < N * (ε / 2) :=
    mul_lt_mul_of_pos_left (by linarith) hNpos
  have hb0 : (0 : ℝ) ≤ b k + 1 := by positivity
  have hc' : (f N : ℝ) ≤ N * ((b k : ℝ) / 2 ^ k + 1 / 2 ^ k) + ((b k : ℝ) + 1 + C k) := by
    have := mul_le_mul_of_nonneg_left (add_le_add_right hdiv 1) hb0
    calc (f N : ℝ) ≤ (b k + 1) * (((N / 2 ^ k : ℕ) : ℝ) + 1) + C k := hc
      _ ≤ (b k + 1) * ((N : ℝ) / 2 ^ k + 1) + C k := by linarith
      _ = N * ((b k : ℝ) / 2 ^ k + 1 / 2 ^ k) + ((b k : ℝ) + 1 + C k) := by ring
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity), div_lt_iff₀ hNpos]
  linarith

open Classical in
/-- **Scaled Terras.** The starts `n < N` with `n ≤ 3^m T^j n` for all `j` have density `0`. -/
theorem density_zero (m : ℕ) :
    Tendsto (fun N : ℕ =>
      (((range N).filter fun n => ∀ j, n ≤ 3 ^ m * shortcutStep^[j] n).card : ℝ) / N)
      atTop (𝓝 0) := by
  refine tendsto_zero_of_cover
    (fun N => ((range N).filter fun n => ∀ j, n ≤ 3 ^ m * shortcutStep^[j] n).card)
    (fun k => (bad m k).card) (fun k => ∑ r ∈ range (2 ^ k), (3 ^ m * shortcutStep^[k] r + 1))
    (fun _ hδ => bad_ratio m hδ) fun k N => ?_
  have hsub : ((range N).filter fun n => ∀ j, n ≤ 3 ^ m * shortcutStep^[j] n) ⊆
      (range N).filter fun n => n ≤ 3 ^ m * shortcutStep^[k] n := fun n hn => by
    simp only [mem_filter] at hn ⊢
    exact ⟨hn.1, hn.2 k⟩
  calc _ ≤ _ := card_le_card hsub
    _ ≤ _ := stuck_count m k N
    _ ≤ _ := Nat.add_le_add_right (Nat.mul_le_mul_right _ (Nat.le_succ _)) _

open Classical in
/-- For every `M`, almost every start `n` has an iterate with `M · T^j n < n`. -/
theorem density_zero_mul (M : ℕ) :
    Tendsto (fun N : ℕ =>
      (((range N).filter fun n => ∀ j, n ≤ M * shortcutStep^[j] n).card : ℝ) / N)
      atTop (𝓝 0) := by
  have hM : M ≤ 3 ^ M := by
    induction M with
    | zero => simp
    | succ n ih =>
      have := Nat.one_le_pow n 3 (by norm_num)
      rw [pow_succ]; omega
  refine squeeze_zero (fun N => by positivity) (fun N => ?_) (density_zero M)
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  exact_mod_cast card_le_card fun n hn => by
    simp only [mem_filter] at hn ⊢
    exact ⟨hn.1, fun j => (hn.2 j).trans (Nat.mul_le_mul_right _ hM)⟩

end CollatzConjecture.TerrasScaled
