import Mathlib
import Collatz.Ledger.BasinDensityBridge
import Collatz.Ledger.ShortcutOddCountMoment

/-! # The distribution of the stopping time (Terras 1976, Theorem 1.11)

For each `l`, the starts `n` whose stopping time is at least `l` (`n ≤ T^k n` for `1 ≤ k < l`)
have a natural density, and it is the proportion of residues `n mod 2^l` with
`2^i < 3^(odd steps among the first i)` for `1 ≤ i < l`: `terras_stopping_time_density`
(R. Terras, *A stopping time problem on the positive integers*, Acta Arith. 30 (1976),
Theorem 1.11).

Three steps, the first two not specific to the map:

* `tendsto_of_periodic`: an `m`-periodic set has natural density `(its count in [1, m]) / m`;
  `tendsto_of_periodic_range` is the same with the count over `range m`;
* `tendsto_of_eventually_iff`: two sets that agree from some point on have the same density;
* `le_iterate_iff`: for `n ≥ 3^k` and `k ≥ 1`, `n ≤ T^k n ↔ 2^k < 3^(odd steps)`, because
  `3^e n ≤ 2^k T^k n < 3^e n + 3^k` and `3^e ≠ 2^k`.
-/

namespace CollatzConjecture.StoppingTimeDensity

open CollatzConjecture Finset Filter Topology

/-! ## Periodic sets have a density -/

/-- Partial sums of an `m`-periodic `0/1` sequence stay within `m²` of the line through the
sum over one period. -/
theorem periodic_sum_bounds (a : ℕ → ℕ) (m : ℕ) (hm : 0 < m) (ha : ∀ j, a (j + m) = a j)
    (h1 : ∀ j, a j ≤ 1) (N : ℕ) :
    (∑ j ∈ range m, a j) * N ≤ m * (∑ j ∈ range N, a j) + m * m ∧
      m * (∑ j ∈ range N, a j) ≤ (∑ j ∈ range m, a j) * N + m * m := by
  have hS : ∀ N, ∑ j ∈ range N, a j ≤ N := by
    intro N
    calc ∑ j ∈ range N, a j ≤ ∑ _j ∈ range N, 1 := sum_le_sum fun j _ => h1 j
      _ = N := by simp
  have hadd : ∀ N, ∑ j ∈ range (N + m), a j = ∑ j ∈ range N, a j + ∑ j ∈ range m, a j := by
    intro N
    calc ∑ j ∈ range (N + m), a j = ∑ j ∈ range (m + N), a j := by rw [Nat.add_comm]
      _ = ∑ j ∈ range m, a j + ∑ j ∈ range N, a (m + j) := sum_range_add _ _ _
      _ = ∑ j ∈ range m, a j + ∑ j ∈ range N, a j :=
          congrArg (fun z => ∑ j ∈ range m, a j + z)
            (sum_congr rfl fun x _ => by rw [Nat.add_comm, ha])
      _ = ∑ j ∈ range N, a j + ∑ j ∈ range m, a j := Nat.add_comm _ _
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    rcases Nat.lt_or_ge N m with hlt | hge
    · have hc := hS m
      have hN := hS N
      constructor
      · exact le_trans (Nat.mul_le_mul hc hlt.le) (Nat.le_add_left _ _)
      · exact le_trans (Nat.mul_le_mul_left _ (hN.trans hlt.le)) (Nat.le_add_left _ _)
    · obtain ⟨N', rfl⟩ : ∃ N', N = N' + m := ⟨N - m, by omega⟩
      obtain ⟨i1, i2⟩ := ih N' (by omega)
      rw [hadd N']
      constructor <;> nlinarith [i1, i2]

/-- The real form of `periodic_sum_bounds`: a count within `m²` of `c N / m` gives a proportion
within `m / N` of `c / m`. -/
theorem real_bounds {c m N A : ℕ} (hm : 0 < m) (hN : 1 ≤ N)
    (h1 : c * N ≤ m * A + m * m) (h2 : m * A ≤ c * N + m * m) :
    (c : ℝ) / m - (m : ℝ) / N ≤ (A : ℝ) / N ∧ (A : ℝ) / N ≤ (c : ℝ) / m + (m : ℝ) / N := by
  have hN0 : (0 : ℝ) < N := Nat.cast_pos.2 (by omega)
  have hm0 : (0 : ℝ) < m := Nat.cast_pos.2 hm
  have h1r : (c : ℝ) * N ≤ m * A + m * m := by exact_mod_cast h1
  have h2r : (m : ℝ) * A ≤ c * N + m * m := by exact_mod_cast h2
  obtain ⟨x, hx⟩ : ∃ x : ℝ, (A : ℝ) / N = x := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y : ℝ, (c : ℝ) / m = y := ⟨_, rfl⟩
  obtain ⟨z, hz⟩ : ∃ z : ℝ, (m : ℝ) / N = z := ⟨_, rfl⟩
  have hx' : (A : ℝ) = x * N := (div_eq_iff hN0.ne').1 hx
  have hy' : (c : ℝ) = y * m := (div_eq_iff hm0.ne').1 hy
  have hz' : (m : ℝ) = z * N := (div_eq_iff hN0.ne').1 hz
  rw [hx, hy, hz]
  have hmN : (0 : ℝ) < m * N := mul_pos hm0 hN0
  have e : z * ((m : ℝ) * N) = m * m := by
    calc z * ((m : ℝ) * N) = (z * N) * m := by ring
      _ = m * m := by rw [← hz']
  rw [hy', hx'] at h1r
  rw [hy', hx'] at h2r
  constructor
  · refine le_of_mul_le_mul_right ?_ hmN
    nlinarith [h1r, e]
  · refine le_of_mul_le_mul_right ?_ hmN
    nlinarith [h2r, e]

/-- **Periodic sets have a density.** If `Q` is `m`-periodic and `t` is the set of `n ∈ [1, m]`
with `Q n`, the proportion of positive starts with `Q` tends to `|t| / m`. -/
theorem tendsto_of_periodic (Q : ℕ → Prop) (m : ℕ) (hm : 0 < m) (hper : ∀ n, Q (n + m) ↔ Q n)
    (t : Finset ℕ) (ht : ∀ n, n ∈ t ↔ 1 ≤ n ∧ n ≤ m ∧ Q n) :
    Tendsto (positiveStartsFraction Q) atTop (𝓝 ((t.card : ℝ) / m)) := by
  classical
  have ht' : t.card = ((range m).filter fun j => Q (j + 1)).card := by
    have e : t = ((range m).filter fun j => Q (j + 1)).image (fun j => j + 1) := by
      ext n
      rw [ht n, mem_image]
      constructor
      · rintro ⟨h1, h2, h3⟩
        refine ⟨n - 1, mem_filter.2 ⟨mem_range.2 (by omega), ?_⟩, Nat.sub_add_cancel h1⟩
        show Q (n - 1 + 1)
        rw [Nat.sub_add_cancel h1]
        exact h3
      · rintro ⟨j, hj, rfl⟩
        obtain ⟨hj1, hj2⟩ := mem_filter.1 hj
        have hjm := mem_range.1 hj1
        show 1 ≤ j + 1 ∧ j + 1 ≤ m ∧ Q (j + 1)
        exact ⟨by omega, by omega, hj2⟩
    rw [e, card_image_of_injective _ (add_left_injective 1)]
  have hcm : ∑ j ∈ range m, (if Q (j + 1) then 1 else 0) = t.card := by
    rw [ht', card_filter]
  have hb := periodic_sum_bounds (fun j => if Q (j + 1) then 1 else 0) m hm
    (fun j => by
      have e : j + m + 1 = j + 1 + m := by omega
      show (if Q (j + m + 1) then 1 else 0) = if Q (j + 1) then 1 else 0
      rw [e]
      exact if_congr (hper (j + 1)) rfl rfl)
    (fun j => by
      show (if Q (j + 1) then 1 else 0) ≤ 1
      split_ifs <;> omega)
  have hfrac : ∀ N : ℕ, 1 ≤ N →
      (t.card : ℝ) / m - (m : ℝ) / N ≤ positiveStartsFraction Q N ∧
        positiveStartsFraction Q N ≤ (t.card : ℝ) / m + (m : ℝ) / N := by
    intro N hN
    have key : ∀ s : Finset ℕ, (∀ j, j ∈ s ↔ j < N ∧ Q (j + 1)) →
        (t.card : ℝ) / m - (m : ℝ) / N ≤ (s.card : ℝ) / N ∧
          (s.card : ℝ) / N ≤ (t.card : ℝ) / m + (m : ℝ) / N := by
      intro s hs
      have hs' : s = (range N).filter fun j => Q (j + 1) := by
        ext j
        rw [hs j, mem_filter, mem_range]
      have hcard : s.card = ∑ j ∈ range N, (if Q (j + 1) then 1 else 0) := by
        rw [hs', card_filter]
      have h := hb N
      rw [hcm, ← hcard] at h
      exact real_bounds hm hN h.1 h.2
    unfold positiveStartsFraction
    exact key _ (fun j => by simp)
  have h0 : Tendsto (fun N : ℕ => (m : ℝ) / N) atTop (𝓝 0) :=
    tendsto_const_div_atTop_nhds_zero_nat _
  have hc0 : Tendsto (fun _ : ℕ => (t.card : ℝ) / m) atTop (𝓝 ((t.card : ℝ) / m)) :=
    tendsto_const_nhds
  have hlo : Tendsto (fun N : ℕ => (t.card : ℝ) / m - (m : ℝ) / N) atTop
      (𝓝 ((t.card : ℝ) / m)) := by
    have h := hc0.sub h0
    rwa [sub_zero] at h
  have hhi : Tendsto (fun N : ℕ => (t.card : ℝ) / m + (m : ℝ) / N) atTop
      (𝓝 ((t.card : ℝ) / m)) := by
    have h := hc0.add h0
    rwa [add_zero] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with N hN
    exact (hfrac N hN).1
  · filter_upwards [eventually_ge_atTop 1] with N hN
    exact (hfrac N hN).2

/-- **Periodic sets have a density**, with the count taken over one period `range m`. -/
theorem tendsto_of_periodic_range (Q : ℕ → Prop) [DecidablePred Q] (m : ℕ) (hm : 0 < m)
    (hper : ∀ n, Q (n + m) ↔ Q n) :
    Tendsto (positiveStartsFraction Q) atTop (𝓝 ((((range m).filter Q).card : ℝ) / m)) := by
  have hQ0 : Q m ↔ Q 0 := by
    have h := hper 0
    rw [show 0 + m = m from Nat.zero_add m] at h
    exact h
  have hshift : ((range m).filter fun i => Q (i + 1)).card = ((range m).filter Q).card := by
    have hf0 : (if Q m then (1 : ℕ) else 0) = if Q 0 then 1 else 0 := if_congr hQ0 rfl rfl
    have h1 : ∑ n ∈ range (m + 1), (if Q n then (1 : ℕ) else 0) =
        ∑ n ∈ range m, (if Q n then (1 : ℕ) else 0) + (if Q m then (1 : ℕ) else 0) :=
      Finset.sum_range_succ _ _
    have h2 : ∑ n ∈ range (m + 1), (if Q n then (1 : ℕ) else 0) =
        ∑ n ∈ range m, (if Q (n + 1) then (1 : ℕ) else 0) + (if Q 0 then (1 : ℕ) else 0) :=
      Finset.sum_range_succ' _ _
    rw [card_filter, card_filter]
    omega
  have hinj : Function.Injective fun i : ℕ => i + 1 := add_left_injective 1
  have h := tendsto_of_periodic Q m hm hper
    (((range m).filter fun i => Q (i + 1)).image fun i => i + 1)
    (fun n => by
      rw [mem_image]
      constructor
      · rintro ⟨i, hi, rfl⟩
        obtain ⟨hi1, hi2⟩ := mem_filter.1 hi
        have hi3 := mem_range.1 hi1
        show 1 ≤ i + 1 ∧ i + 1 ≤ m ∧ Q (i + 1)
        exact ⟨by omega, by omega, hi2⟩
      · rintro ⟨h1, h2, h3⟩
        refine ⟨n - 1, mem_filter.2 ⟨mem_range.2 (by omega), ?_⟩, Nat.sub_add_cancel h1⟩
        show Q (n - 1 + 1)
        rw [Nat.sub_add_cancel h1]
        exact h3)
  rw [card_image_of_injective _ hinj, hshift] at h
  exact h

/-! ## Sets that agree from some point on -/

/-- If `P` implies `Q` from `B` on, the starts `≤ N` with `P` exceed those with `Q` by at most
`B`. -/
theorem card_le_add (P Q : ℕ → Prop) (B N : ℕ) (h : ∀ n, B ≤ n → P n → Q n) (s t : Finset ℕ)
    (hs : ∀ j, j ∈ s ↔ j < N ∧ P (j + 1)) (ht : ∀ j, j ∈ t ↔ j < N ∧ Q (j + 1)) :
    s.card ≤ t.card + B := by
  have hsub : s ⊆ t ∪ range B := by
    intro j hj
    obtain ⟨hjN, hP⟩ := (hs j).1 hj
    by_cases hB : B ≤ j + 1
    · exact mem_union_left _ ((ht j).2 ⟨hjN, h _ hB hP⟩)
    · exact mem_union_right _ (mem_range.2 (by omega))
  calc s.card ≤ (t ∪ range B).card := card_le_card hsub
    _ ≤ t.card + (range B).card := card_union_le _ _
    _ = t.card + B := by rw [card_range]

/-- If `P` implies `Q` from `B` on, the proportions differ by at most `B / N`. -/
theorem fraction_le_add (P Q : ℕ → Prop) (B : ℕ) (h : ∀ n, B ≤ n → P n → Q n) (N : ℕ) :
    positiveStartsFraction P N ≤ positiveStartsFraction Q N + (B : ℝ) / N := by
  have key : ∀ s t : Finset ℕ, (∀ j, j ∈ s ↔ j < N ∧ P (j + 1)) →
      (∀ j, j ∈ t ↔ j < N ∧ Q (j + 1)) →
      (s.card : ℝ) / N ≤ (t.card : ℝ) / N + (B : ℝ) / N := by
    intro s t hs ht
    rw [← add_div]
    refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg N)
    exact_mod_cast card_le_add P Q B N h s t hs ht
  unfold positiveStartsFraction
  exact key _ _ (fun j => by simp) (fun j => by simp)

/-- **Agreement from some point on.** If `P n ↔ Q n` for all `n ≥ B` and the proportion of
starts with `Q` tends to `L`, so does the proportion of starts with `P`. -/
theorem tendsto_of_eventually_iff (P Q : ℕ → Prop) (B : ℕ) (h : ∀ n, B ≤ n → (P n ↔ Q n))
    {L : ℝ} (hQ : Tendsto (positiveStartsFraction Q) atTop (𝓝 L)) :
    Tendsto (positiveStartsFraction P) atTop (𝓝 L) := by
  have h0 : Tendsto (fun N : ℕ => (B : ℝ) / N) atTop (𝓝 0) :=
    tendsto_const_div_atTop_nhds_zero_nat _
  have hlo : Tendsto (fun N : ℕ => positiveStartsFraction Q N - (B : ℝ) / N) atTop (𝓝 L) := by
    have h' := hQ.sub h0
    rwa [sub_zero] at h'
  have hhi : Tendsto (fun N : ℕ => positiveStartsFraction Q N + (B : ℝ) / N) atTop (𝓝 L) := by
    have h' := hQ.add h0
    rwa [add_zero] at h'
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi ?_ ?_
  · refine Filter.Eventually.of_forall fun N => ?_
    have h' := fraction_le_add Q P B (fun n hn hq => (h n hn).2 hq) N
    show positiveStartsFraction Q N - (B : ℝ) / N ≤ positiveStartsFraction P N
    linarith
  · exact Filter.Eventually.of_forall fun N =>
      fraction_le_add P Q B (fun n hn hp => (h n hn).1 hp) N

/-! ## The stopping time -/

/-- For `n ≥ 3^k` and `k ≥ 1`, `T^k n ≥ n` exactly when the slope `3^e / 2^k` of the first `k`
steps exceeds `1`. -/
theorem le_iterate_iff {k n : ℕ} (hk : 1 ≤ k) (hn : 3 ^ k ≤ n) :
    n ≤ shortcutStep^[k] n ↔ 2 ^ k < 3 ^ shortcutOddCount k n := by
  have h1 := shortcutSlope_mul_le_shortcutIterate k n
  have h2 := (shortcutIterate_add_one_bounds k n).2
  rw [shortcutSlope_eq_three_pow] at h1 h2
  have hnpos : 0 < n := lt_of_lt_of_le (by positivity) hn
  have hne : 3 ^ shortcutOddCount k n ≠ 2 ^ k := by
    intro h
    have h3 : Odd (3 ^ shortcutOddCount k n) := Odd.pow (Nat.odd_iff.2 (by norm_num))
    have h2' : Even (2 ^ k) := Nat.even_pow.2 ⟨even_two, by omega⟩
    rw [h] at h3
    exact Nat.not_even_iff_odd.2 h3 h2'
  constructor
  · intro hle
    by_contra hcon
    have hlt : 3 ^ shortcutOddCount k n + 1 ≤ 2 ^ k := by omega
    have hA : (3 ^ shortcutOddCount k n + 1) * n ≤ 2 ^ k * n := Nat.mul_le_mul_right n hlt
    have hB : 2 ^ k * (shortcutStep^[k] n + 1) ≤ 2 ^ k * n := by nlinarith [h2, hn, hA]
    have hC : shortcutStep^[k] n + 1 ≤ n := le_of_mul_le_mul_left hB (by positivity)
    omega
  · intro hlt
    have hA : 2 ^ k * n < 3 ^ shortcutOddCount k n * n := mul_lt_mul_of_pos_right hlt hnpos
    have hB : 2 ^ k * n < 2 ^ k * shortcutStep^[k] n := lt_of_lt_of_le hA h1
    exact (lt_of_mul_lt_mul_left hB (Nat.zero_le _)).le

/-- The number of odd steps among the first `i` is `2^l`-periodic for `i ≤ l`. -/
theorem oddCount_add_two_pow {i l : ℕ} (h : i ≤ l) (n : ℕ) :
    shortcutOddCount i (n + 2 ^ l) = shortcutOddCount i n := by
  have e : (2 : ℕ) ^ l = 2 ^ i * 2 ^ (l - i) := by
    rw [← pow_add, Nat.add_sub_of_le h]
  rw [e, shortcutOddCount_add_pow]

/-- **Terras 1976, Theorem 1.11**, for any finset `t` listing the residues: the starts with
stopping time at least `l` have natural density `|t| / 2^l`, where `t` is the set of
`n ∈ [1, 2^l]` with `2^i < 3^(odd steps among the first i)` for `1 ≤ i < l`. -/
theorem stopping_time_density (l : ℕ) (t : Finset ℕ)
    (ht : ∀ n, n ∈ t ↔
      1 ≤ n ∧ n ≤ 2 ^ l ∧ ∀ i, 1 ≤ i → i < l → 2 ^ i < 3 ^ shortcutOddCount i n) :
    Tendsto (positiveStartsFraction fun n => ∀ k, 1 ≤ k → k < l → n ≤ shortcutStep^[k] n)
      atTop (𝓝 ((t.card : ℝ) / 2 ^ l)) := by
  have hper : ∀ n, (∀ i, 1 ≤ i → i < l → 2 ^ i < 3 ^ shortcutOddCount i (n + 2 ^ l)) ↔
      ∀ i, 1 ≤ i → i < l → 2 ^ i < 3 ^ shortcutOddCount i n := by
    intro n
    constructor
    · intro h i hi hil
      have h' := h i hi hil
      rwa [oddCount_add_two_pow hil.le] at h'
    · intro h i hi hil
      rw [oddCount_add_two_pow hil.le]
      exact h i hi hil
  have hR := tendsto_of_periodic
    (fun n => ∀ i, 1 ≤ i → i < l → 2 ^ i < 3 ^ shortcutOddCount i n)
    (2 ^ l) (by positivity) hper t ht
  have e : ((2 ^ l : ℕ) : ℝ) = (2 : ℝ) ^ l := by norm_num
  rw [e] at hR
  refine tendsto_of_eventually_iff _ _ (3 ^ l) (fun n hn => ?_) hR
  constructor
  · intro h i hi hil
    exact (le_iterate_iff hi (le_trans (Nat.pow_le_pow_right (by norm_num) hil.le) hn)).1
      (h i hi hil)
  · intro h k hk hkl
    exact (le_iterate_iff hk (le_trans (Nat.pow_le_pow_right (by norm_num) hkl.le) hn)).2
      (h k hk hkl)

open Classical in
/-- **Terras 1976, Theorem 1.11.** For each `l`, the starts with stopping time at least `l`
(`n ≤ T^k n` for `1 ≤ k < l`) have a natural density, equal to
`2^{-l} #{n ∈ [1, 2^l] : 2^i < 3^(odd steps among the first i) for 1 ≤ i < l}`. -/
theorem terras_stopping_time_density (l : ℕ) :
    Tendsto (positiveStartsFraction fun n => ∀ k, 1 ≤ k → k < l → n ≤ shortcutStep^[k] n)
      atTop (𝓝 ((((Icc 1 (2 ^ l)).filter fun n =>
        ∀ i, 1 ≤ i → i < l → 2 ^ i < 3 ^ shortcutOddCount i n).card : ℝ) / 2 ^ l)) :=
  stopping_time_density l _ fun n => by rw [mem_filter, mem_Icc, and_assoc]

end CollatzConjecture.StoppingTimeDensity
