import Mathlib
import Collatz.Community.Ledger.StoppingTimeDensity

/-! # The stopping time has exponentially small tails

`StoppingTimeDensity.terras_stopping_time_density` shows that the starts with stopping time at
least `l` (`n ≤ T^k n` for `1 ≤ k < l`) have a natural density. Here that density, `density l`,
is bounded by a geometric sequence:

* `density_pow_le`: for `3^p ≤ 2^q`, `q > 0` and real `a ≥ 1`,
  `density (h+1)^q · (2^q a^p)^h ≤ ((1+a)^q)^h` for `h ≥ 1`;
* `density_pow_eight_le`: the case `p/q = 5/8`, `a = 5/3`:
  `density (h+1)^8 ≤ (65536/84375)^h`, a decay of about `0.969` per step;
* `summable_density`: `∑ density l` converges, i.e. the limiting distribution of the stopping
  time has finite mean;
* `card_rpow_le`: among the starts `n ≤ N`, at most `8 N^(69/70)` have not dropped below `n`
  after `⌊log₉ N⌋ + 1` steps. In particular at most `8 N^(69/70)` starts `n ≤ N` never drop
  below `n` (`card_never_drop_le`); `card_pow_le` is the same bound without real powers,
  `#S^70 ≤ 8^70 N^69`.

With `p/q` close to `θ = log 2 / log 3` and `a = θ/(1-θ)` the first bound approaches the rate
`2^(-(1 - H(θ)) h)`, `1 - H(θ) ≈ 0.05`, of Lagarias, *The 3x+1 problem and its generalizations*
(1985), §2.2.

The proof is the exponential-moment bound: a start with stopping time above `h` has
`2^h < 3^e` with `e` its number of odd steps among the first `h`, hence `p h < q e`
(`exponent_lt`), and `∑ a^e` over any `2^h` consecutive starts is `(1+a)^h` (`sum_window`, from
`sum_shortcutOddCount_pow_dyadic`). -/

namespace CollatzConjecture.StoppingTimeTail

open CollatzConjecture Finset Filter Topology

/-! ## The odd count on `2^h` consecutive integers -/

/-- The generating moment of the odd count over any window of `2^h` consecutive integers. -/
theorem sum_window (a : ℝ) (h s : ℕ) :
    (∑ j ∈ range (2 ^ h), a ^ shortcutOddCount h (j + s)) = (1 + a) ^ h := by
  induction s with
  | zero => simpa using sum_shortcutOddCount_pow_dyadic a h 1
  | succ s ih =>
    have e1 : (∑ j ∈ range (2 ^ h + 1), a ^ shortcutOddCount h (j + s)) =
        (∑ j ∈ range (2 ^ h), a ^ shortcutOddCount h (j + s)) +
          a ^ shortcutOddCount h (2 ^ h + s) := sum_range_succ _ _
    have e2 : (∑ j ∈ range (2 ^ h + 1), a ^ shortcutOddCount h (j + s)) =
        (∑ j ∈ range (2 ^ h), a ^ shortcutOddCount h (j + 1 + s)) +
          a ^ shortcutOddCount h (0 + s) := sum_range_succ' _ _
    have e3 : shortcutOddCount h (2 ^ h + s) = shortcutOddCount h (0 + s) := by
      have := shortcutOddCount_add_pow h s 1
      rw [mul_one, add_comm] at this
      rw [zero_add]
      exact this
    have e4 : ∀ j, j + (s + 1) = j + 1 + s := fun j => by omega
    simp only [e4]
    rw [e3] at e1
    linarith

/-- Exponential-moment bound: among `2^h` consecutive starts, those with at least `m` odd steps
in the first `h` number at most `(1+a)^h / a^m`. -/
theorem card_mul_pow_le (a : ℝ) (ha : 1 ≤ a) (h s m : ℕ) :
    (((range (2 ^ h)).filter fun j => m ≤ shortcutOddCount h (j + s)).card : ℝ) * a ^ m ≤
      (1 + a) ^ h := by
  have ha0 : (0 : ℝ) ≤ a := by linarith
  calc (((range (2 ^ h)).filter fun j => m ≤ shortcutOddCount h (j + s)).card : ℝ) * a ^ m
      = ∑ _j ∈ (range (2 ^ h)).filter (fun j => m ≤ shortcutOddCount h (j + s)), a ^ m := by
        rw [sum_const, nsmul_eq_mul]
    _ ≤ ∑ j ∈ (range (2 ^ h)).filter (fun j => m ≤ shortcutOddCount h (j + s)),
          a ^ shortcutOddCount h (j + s) :=
        sum_le_sum fun j hj => pow_le_pow_right₀ ha (mem_filter.1 hj).2
    _ ≤ ∑ j ∈ range (2 ^ h), a ^ shortcutOddCount h (j + s) :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => pow_nonneg ha0 _
    _ = (1 + a) ^ h := sum_window a h s

/-- If `p/q ≤ log 2 / log 3` then `2^h < 3^e` forces `e/h > p/q`. -/
theorem exponent_lt {p q h e : ℕ} (hq : 0 < q) (hpq : 3 ^ p ≤ 2 ^ q) (he : 2 ^ h < 3 ^ e) :
    p * h < q * e := by
  by_contra hcon
  have hle : q * e ≤ p * h := Nat.le_of_not_lt hcon
  have h1 : (3 : ℕ) ^ (q * e) ≤ 3 ^ (p * h) := Nat.pow_le_pow_right (by norm_num) hle
  have h2 : (3 : ℕ) ^ (p * h) ≤ 2 ^ (q * h) := by
    rw [pow_mul, pow_mul]
    exact Nat.pow_le_pow_left hpq h
  have h3 : (2 : ℕ) ^ (q * h) < 3 ^ (q * e) := by
    rw [mul_comm q h, mul_comm q e, pow_mul, pow_mul]
    exact Nat.pow_lt_pow_left he (by omega)
  exact absurd (lt_of_lt_of_le h3 (le_trans h1 h2)) (lt_irrefl _)

theorem pow_aux {c c' a T : ℝ} {m q N : ℕ} (hc : 0 ≤ c) (hcc : c ≤ c') (ha : 1 ≤ a)
    (h1 : c' * a ^ m ≤ T) (hN : N ≤ m * q) : c ^ q * a ^ N ≤ T ^ q := by
  have ha0 : (0 : ℝ) ≤ a := by linarith
  have h2 : c * a ^ m ≤ T := le_trans (mul_le_mul_of_nonneg_right hcc (pow_nonneg ha0 m)) h1
  have h3 : (c * a ^ m) ^ q ≤ T ^ q := pow_le_pow_left₀ (mul_nonneg hc (pow_nonneg ha0 m)) h2 q
  have h4 : a ^ N ≤ (a ^ m) ^ q := by
    rw [← pow_mul]
    exact pow_le_pow_right₀ ha hN
  calc c ^ q * a ^ N ≤ c ^ q * (a ^ m) ^ q := mul_le_mul_of_nonneg_left h4 (pow_nonneg hc q)
    _ = (c * a ^ m) ^ q := (mul_pow _ _ _).symm
    _ ≤ T ^ q := h3

/-- Among `2^h` consecutive starts, the number `c` of those whose first `h` steps do not
contract (`2^h < 3^e`) satisfies `c^q a^(p h) ≤ (1+a)^(h q)`. -/
theorem bad_card_pow_le {p q : ℕ} (hq : 0 < q) (hpq : 3 ^ p ≤ 2 ^ q) (a : ℝ) (ha : 1 ≤ a)
    (h s : ℕ) :
    (((range (2 ^ h)).filter fun j => 2 ^ h < 3 ^ shortcutOddCount h (j + s)).card : ℝ) ^ q *
      a ^ (p * h) ≤ ((1 + a) ^ h) ^ q := by
  have hsub : ((range (2 ^ h)).filter fun j => 2 ^ h < 3 ^ shortcutOddCount h (j + s)) ⊆
      (range (2 ^ h)).filter fun j => p * h / q + 1 ≤ shortcutOddCount h (j + s) := by
    intro j hj
    obtain ⟨hr, hb⟩ := mem_filter.1 hj
    exact mem_filter.2 ⟨hr, Nat.succ_le_of_lt (Nat.div_lt_of_lt_mul (exponent_lt hq hpq hb))⟩
  have hN : p * h ≤ (p * h / q + 1) * q := by
    have e1 := Nat.div_add_mod (p * h) q
    have e2 := Nat.mod_lt (p * h) hq
    have e3 : (p * h / q + 1) * q = q * (p * h / q) + q := by ring
    omega
  exact pow_aux (Nat.cast_nonneg _) (Nat.cast_le.2 (card_le_card hsub)) ha
    (card_mul_pow_le a ha h s (p * h / q + 1)) hN

/-! ## Densities -/

/-- A set eventually contained in another has the smaller density. -/
theorem le_of_tendsto_of_eventually_imp (P Q : ℕ → Prop) (B : ℕ) (h : ∀ n, B ≤ n → P n → Q n)
    {L M : ℝ} (hP : Tendsto (positiveStartsFraction P) atTop (𝓝 L))
    (hQ : Tendsto (positiveStartsFraction Q) atTop (𝓝 M)) : L ≤ M := by
  have h0 : Tendsto (fun N : ℕ => (B : ℝ) / N) atTop (𝓝 0) :=
    tendsto_const_div_atTop_nhds_zero_nat _
  have hQ' : Tendsto (fun N : ℕ => positiveStartsFraction Q N + (B : ℝ) / N) atTop
      (𝓝 (M + 0)) := hQ.add h0
  rw [add_zero] at hQ'
  exact le_of_tendsto_of_tendsto' hP hQ'
    (fun N => StoppingTimeDensity.fraction_le_add P Q B h N)

/-- The starts whose first `h` steps do not contract have density `c / 2^h`, with `c` their
number among `1, …, 2^h`. -/
theorem tendsto_bad (h : ℕ) :
    Tendsto (positiveStartsFraction fun n => 2 ^ h < 3 ^ shortcutOddCount h n) atTop
      (𝓝 ((((range (2 ^ h)).filter fun j => 2 ^ h < 3 ^ shortcutOddCount h (j + 1)).card : ℝ) /
        2 ^ h)) := by
  have hper : ∀ n, 2 ^ h < 3 ^ shortcutOddCount h (n + 2 ^ h) ↔
      2 ^ h < 3 ^ shortcutOddCount h n := by
    intro n
    rw [StoppingTimeDensity.oddCount_add_two_pow (le_refl h) n]
  have ht : ∀ n, n ∈ ((range (2 ^ h)).filter fun j =>
      2 ^ h < 3 ^ shortcutOddCount h (j + 1)).image (· + 1) ↔
      1 ≤ n ∧ n ≤ 2 ^ h ∧ 2 ^ h < 3 ^ shortcutOddCount h n := by
    intro n
    simp only [mem_image, mem_filter, mem_range]
    constructor
    · rintro ⟨j, ⟨hj, hq⟩, rfl⟩
      exact ⟨by omega, by omega, hq⟩
    · rintro ⟨h1, h2, hq⟩
      refine ⟨n - 1, ⟨by omega, ?_⟩, by omega⟩
      rw [Nat.sub_add_cancel h1]
      exact hq
  have hR := StoppingTimeDensity.tendsto_of_periodic
    (fun n => 2 ^ h < 3 ^ shortcutOddCount h n) (2 ^ h) (by positivity) hper _ ht
  rw [card_image_of_injective _ (add_left_injective 1)] at hR
  have e : ((2 ^ h : ℕ) : ℝ) = (2 : ℝ) ^ h := by norm_num
  rw [e] at hR
  exact hR

/-- The natural density of the starts with stopping time at least `l`. -/
noncomputable def density (l : ℕ) : ℝ :=
  limUnder atTop (positiveStartsFraction fun n => ∀ k, 1 ≤ k → k < l → n ≤ shortcutStep^[k] n)

theorem tendsto_density (l : ℕ) :
    Tendsto (positiveStartsFraction fun n => ∀ k, 1 ≤ k → k < l → n ≤ shortcutStep^[k] n) atTop
      (𝓝 (density l)) := by
  have h := StoppingTimeDensity.terras_stopping_time_density l
  rw [density, h.limUnder_eq]
  exact h

theorem density_nonneg (l : ℕ) : 0 ≤ density l := by
  have h := StoppingTimeDensity.terras_stopping_time_density l
  rw [density, h.limUnder_eq]
  positivity

/-- Stopping time above `h` needs a non-contracting first `h` steps. -/
theorem density_le_bad {h : ℕ} (hh : 1 ≤ h) :
    density (h + 1) ≤
      (((range (2 ^ h)).filter fun j => 2 ^ h < 3 ^ shortcutOddCount h (j + 1)).card : ℝ) /
        2 ^ h :=
  le_of_tendsto_of_eventually_imp
    (fun n => ∀ k, 1 ≤ k → k < h + 1 → n ≤ shortcutStep^[k] n)
    (fun n => 2 ^ h < 3 ^ shortcutOddCount h n) (3 ^ h)
    (fun n hn hS => (StoppingTimeDensity.le_iterate_iff hh hn).1 (hS h hh (Nat.lt_succ_self h)))
    (tendsto_density (h + 1)) (tendsto_bad h)

theorem density_aux {D c a : ℝ} {p q h : ℕ} (hD : 0 ≤ D) (ha : 0 ≤ a) (h1 : D ≤ c / 2 ^ h)
    (h2 : c ^ q * a ^ (p * h) ≤ ((1 + a) ^ h) ^ q) :
    D ^ q * (2 ^ q * a ^ p) ^ h ≤ ((1 + a) ^ q) ^ h := by
  have hne : ((2 : ℝ) ^ q) ^ h ≠ 0 := by positivity
  have e2 : ((2 : ℝ) ^ h) ^ q = (2 ^ q) ^ h := by rw [← pow_mul, ← pow_mul, mul_comm]
  have h3 : D ^ q ≤ (c / 2 ^ h) ^ q := pow_le_pow_left₀ hD h1 q
  calc D ^ q * (2 ^ q * a ^ p) ^ h
      ≤ (c / 2 ^ h) ^ q * (2 ^ q * a ^ p) ^ h :=
        mul_le_mul_of_nonneg_right h3
          (pow_nonneg (mul_nonneg (by positivity) (pow_nonneg ha p)) h)
    _ = c ^ q * a ^ (p * h) := by
        rw [div_pow, mul_pow, e2, pow_mul a p h, div_mul_eq_mul_div, div_eq_iff hne]
        ring
    _ ≤ ((1 + a) ^ h) ^ q := h2
    _ = ((1 + a) ^ q) ^ h := by rw [← pow_mul, ← pow_mul, mul_comm]

/-- **Exponential tail of the stopping time.** For `3^p ≤ 2^q` and `a ≥ 1`, the density `D` of
the starts with stopping time above `h ≥ 1` satisfies `D^q (2^q a^p)^h ≤ ((1+a)^q)^h`. -/
theorem density_pow_le {p q : ℕ} (hq : 0 < q) (hpq : 3 ^ p ≤ 2 ^ q) (a : ℝ) (ha : 1 ≤ a)
    {h : ℕ} (hh : 1 ≤ h) :
    density (h + 1) ^ q * (2 ^ q * a ^ p) ^ h ≤ ((1 + a) ^ q) ^ h :=
  density_aux (density_nonneg _) (by linarith) (density_le_bad hh)
    (bad_card_pow_le hq hpq a ha h 1)

theorem ratio_pow_eight_le {D c : ℝ} {h : ℕ} (hD : 0 ≤ D) (h1 : D ≤ c / 2 ^ h)
    (h2 : c ^ 8 * (5 / 3 : ℝ) ^ (5 * h) ≤ ((1 + (5 / 3 : ℝ)) ^ h) ^ 8) :
    D ^ 8 ≤ (65536 / 84375 : ℝ) ^ h := by
  have key := density_aux (p := 5) (q := 8) hD (by norm_num) h1 h2
  have e : (65536 / 84375 : ℝ) ^ h * (2 ^ 8 * (5 / 3 : ℝ) ^ 5) ^ h =
      ((1 + (5 / 3 : ℝ)) ^ 8) ^ h := by
    rw [← mul_pow]
    norm_num
  exact le_of_mul_le_mul_right (key.trans_eq e.symm) (by positivity)

/-- The case `p/q = 5/8`, `a = 5/3`: the density of stopping time above `h` is at most
`(65536/84375)^(h/8)`. -/
theorem density_pow_eight_le {h : ℕ} (hh : 1 ≤ h) :
    density (h + 1) ^ 8 ≤ (65536 / 84375 : ℝ) ^ h :=
  ratio_pow_eight_le (density_nonneg _) (density_le_bad hh)
    (bad_card_pow_le (p := 5) (q := 8) (by norm_num) (by norm_num) (5 / 3 : ℝ) (by norm_num) h 1)

/-- The densities are dominated by a geometric sequence. -/
theorem exists_geometric :
    ∃ ρ : ℝ, 0 ≤ ρ ∧ ρ < 1 ∧ ∀ h, 1 ≤ h → density (h + 1) ≤ ρ ^ h := by
  refine ⟨(65536 / 84375 : ℝ) ^ ((1 : ℝ) / 8), by positivity, ?_, fun h hh => ?_⟩
  · exact Real.rpow_lt_one (by norm_num) (by norm_num) (by norm_num)
  · have h8 : ((65536 / 84375 : ℝ) ^ ((1 : ℝ) / 8)) ^ 8 = 65536 / 84375 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (show (0 : ℝ) ≤ 65536 / 84375 by norm_num)]
      norm_num
    have e : (((65536 / 84375 : ℝ) ^ ((1 : ℝ) / 8)) ^ h) ^ 8 = (65536 / 84375 : ℝ) ^ h := by
      rw [← pow_mul, mul_comm, pow_mul, h8]
    have hk := (density_pow_eight_le hh).trans_eq e.symm
    by_contra hcon
    have hlt := pow_lt_pow_left₀ (lt_of_not_ge hcon) (by positivity) (show (8 : ℕ) ≠ 0 by norm_num)
    exact absurd hk (not_le.2 hlt)

/-- The limiting distribution of the stopping time has finite mean: `∑ density l` converges. -/
theorem summable_density : Summable density := by
  obtain ⟨ρ, hρ0, hρ1, hρ⟩ := exists_geometric
  rw [← summable_nat_add_iff 2]
  refine Summable.of_nonneg_of_le (fun n => density_nonneg _) (fun n => ?_)
    ((summable_geometric_of_lt_one hρ0 hρ1).mul_left ρ)
  have h1 := hρ (n + 1) (by omega)
  rw [pow_succ, mul_comm] at h1
  exact h1

/-! ## Starts up to `N` -/

/-- The share of non-contracting residues at level `h`, to the eighth power. -/
theorem bad_ratio_pow_eight_le (h : ℕ) :
    ((((range (2 ^ h)).filter fun n => 2 ^ h < 3 ^ shortcutOddCount h n).card : ℝ) / 2 ^ h) ^ 8 ≤
      (65536 / 84375 : ℝ) ^ h := by
  have h2 := bad_card_pow_le (p := 5) (q := 8) (by norm_num) (by norm_num) (5 / 3 : ℝ)
    (by norm_num) h 0
  simp only [add_zero] at h2
  exact ratio_pow_eight_le (div_nonneg (Nat.cast_nonneg _) (by positivity)) le_rfl h2

/-- A `2^h`-periodic set has at most `c M / 2^h + 2^h` elements below `M`, with `c` its number
of elements below `2^h`. -/
theorem count_le (h M : ℕ) :
    2 ^ h * ((range M).filter fun n => 2 ^ h < 3 ^ shortcutOddCount h n).card ≤
      ((range (2 ^ h)).filter fun n => 2 ^ h < 3 ^ shortcutOddCount h n).card * M +
        2 ^ h * 2 ^ h := by
  have hb := (StoppingTimeDensity.periodic_sum_bounds
    (fun n => if 2 ^ h < 3 ^ shortcutOddCount h n then 1 else 0) (2 ^ h) (by positivity)
    (fun j => by
      show (if 2 ^ h < 3 ^ shortcutOddCount h (j + 2 ^ h) then 1 else 0) =
        if 2 ^ h < 3 ^ shortcutOddCount h j then 1 else 0
      rw [StoppingTimeDensity.oddCount_add_two_pow (le_refl h) j])
    (fun j => by
      show (if 2 ^ h < 3 ^ shortcutOddCount h j then 1 else 0) ≤ 1
      split_ifs <;> norm_num) M).2
  rw [card_filter, card_filter]
  exact hb

/-- Starts `n ≤ N` with `n ≤ T^h n` are below `3^h` or non-contracting at level `h`. -/
theorem card_le_nat {N h : ℕ} (hh : 1 ≤ h) (S : Finset ℕ)
    (hS : ∀ n ∈ S, n ≤ N ∧ n ≤ shortcutStep^[h] n) :
    2 ^ h * S.card ≤ 2 ^ h * 3 ^ h +
      ((range (2 ^ h)).filter fun n => 2 ^ h < 3 ^ shortcutOddCount h n).card * (N + 1) +
        2 ^ h * 2 ^ h := by
  have hsub : S ⊆ range (3 ^ h) ∪
      (range (N + 1)).filter fun n => 2 ^ h < 3 ^ shortcutOddCount h n := by
    intro n hn
    obtain ⟨hnN, hle⟩ := hS n hn
    rcases Nat.lt_or_ge n (3 ^ h) with hlt | hge
    · exact mem_union_left _ (mem_range.2 hlt)
    · exact mem_union_right _ (mem_filter.2 ⟨mem_range.2 (by omega),
        (StoppingTimeDensity.le_iterate_iff hh hge).1 hle⟩)
  have hcard : S.card ≤ 3 ^ h +
      ((range (N + 1)).filter fun n => 2 ^ h < 3 ^ shortcutOddCount h n).card := by
    have h1 := card_le_card hsub
    have h2 := card_union_le (range (3 ^ h))
      ((range (N + 1)).filter fun n => 2 ^ h < 3 ^ shortcutOddCount h n)
    rw [card_range] at h2
    exact le_trans h1 h2
  have hb := count_le h (N + 1)
  have h3 := Nat.mul_le_mul_left (2 ^ h) hcard
  rw [Nat.mul_add] at h3
  linarith

theorem pow_succ_lt_one {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) (n : ℕ) : x ^ (n + 1) < 1 := by
  have h1 : x ^ n ≤ 1 := by
    have h := pow_le_pow_left₀ hx0 hx1.le n
    rwa [one_pow] at h
  have h2 : x ^ n * x ≤ 1 * x := mul_le_mul_of_nonneg_right h1 hx0
  rw [pow_succ]
  linarith

theorem root_mul_le_one {N h : ℕ} (h9b : N < 9 ^ h) {y c : ℝ} (hy0 : 0 ≤ y)
    (hy : y ^ 70 = N) (hc0 : 0 ≤ c) (hc : (c / 2 ^ h) ^ 8 ≤ (65536 / 84375 : ℝ) ^ h) :
    y * (c / 2 ^ h) ≤ 1 := by
  have hβ0 : 0 ≤ c / 2 ^ h := div_nonneg hc0 (by positivity)
  have hr : (65536 / 84375 : ℝ) ^ 70 ≤ (1 / 9) ^ 8 := by norm_num
  have h9 : (0 : ℝ) < 9 ^ h := by positivity
  have hlt : (N : ℝ) < 9 ^ h := by exact_mod_cast h9b
  have e : (N : ℝ) * (1 / 9) ^ h = N / 9 ^ h := by
    rw [one_div, inv_pow, div_eq_mul_inv]
  have hN9 : (N : ℝ) * (1 / 9) ^ h < 1 := by
    rw [e, div_lt_one h9]
    exact hlt
  have key : (y * (c / 2 ^ h)) ^ 560 ≤ ((N : ℝ) * (1 / 9) ^ h) ^ 8 := by
    calc (y * (c / 2 ^ h)) ^ 560 = (y ^ 70) ^ 8 * ((c / 2 ^ h) ^ 8) ^ 70 := by ring
      _ ≤ (y ^ 70) ^ 8 * ((65536 / 84375 : ℝ) ^ h) ^ 70 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (pow_nonneg hβ0 8) hc 70)
            (pow_nonneg (pow_nonneg hy0 70) 8)
      _ = (N : ℝ) ^ 8 * ((65536 / 84375 : ℝ) ^ 70) ^ h := by
          rw [hy, pow_right_comm (65536 / 84375 : ℝ) h 70]
      _ ≤ (N : ℝ) ^ 8 * (((1 : ℝ) / 9) ^ 8) ^ h :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hr h) (by positivity)
      _ = ((N : ℝ) * (1 / 9) ^ h) ^ 8 := by
          rw [mul_pow, pow_right_comm ((1 : ℝ) / 9) h 8]
  by_contra hcon
  have h1 : 1 < y * (c / 2 ^ h) := lt_of_not_ge hcon
  have h2 : 1 ≤ (y * (c / 2 ^ h)) ^ 560 := by
    have h := pow_le_pow_left₀ zero_le_one h1.le 560
    rwa [one_pow] at h
  have hw0 : (0 : ℝ) ≤ (N : ℝ) * (1 / 9) ^ h := by positivity
  have h3 : ((N : ℝ) * (1 / 9) ^ h) ^ 8 < 1 := pow_succ_lt_one hw0 hN9 7
  linarith

theorem three_pow_le {N h : ℕ} (h9a : 9 ^ h ≤ 9 * N) {y : ℝ} (hy0 : 0 ≤ y)
    (hy : y ^ 70 = N) : (3 : ℝ) ^ h ≤ 3 * y ^ 35 := by
  by_contra hcon
  have h1 : 3 * y ^ 35 < (3 : ℝ) ^ h := lt_of_not_ge hcon
  have h2 := pow_lt_pow_left₀ h1 (mul_nonneg (by norm_num) (pow_nonneg hy0 35))
    (show (2 : ℕ) ≠ 0 by norm_num)
  have e1 : (3 * y ^ 35) ^ 2 = 9 * (N : ℝ) := by
    rw [← hy]
    ring
  have e2 : ((3 : ℝ) ^ h) ^ 2 = 9 ^ h := by
    rw [← pow_mul, mul_comm, pow_mul]
    norm_num
  have h3 : (9 : ℝ) ^ h ≤ 9 * N := by exact_mod_cast h9a
  rw [e1, e2] at h2
  linarith

theorem real_estimate {E A T c y : ℝ} (hA : 0 < A) (hAT : A ≤ T) (hT : T ≤ 3 * y ^ 35)
    (hy1 : 1 ≤ y) (hc : 0 ≤ c) (hβ : y * (c / A) ≤ 1)
    (hE : A * E ≤ A * T + c * (y ^ 70 + 1) + A * A) : E ≤ 8 * y ^ 69 := by
  have hy0 : (0 : ℝ) ≤ y := by linarith
  have hy35 : y ^ 35 ≤ y ^ 69 := pow_le_pow_right₀ hy1 (by norm_num)
  have hy69 : 0 ≤ y ^ 69 := pow_nonneg hy0 69
  have hy70 : (1 : ℝ) ≤ y ^ 70 := one_le_pow₀ hy1
  have hβ0 : 0 ≤ c / A := div_nonneg hc hA.le
  have hcA : A * (c / A) = c := by
    have hA' : A ≠ 0 := hA.ne'
    field_simp
  have h1 : E ≤ T + c / A * (y ^ 70 + 1) + A := by
    have e : A * (T + c / A * (y ^ 70 + 1) + A) =
        A * T + A * (c / A) * (y ^ 70 + 1) + A * A := by ring
    have h : A * E ≤ A * (T + c / A * (y ^ 70 + 1) + A) := by
      rw [e, hcA]
      exact hE
    exact le_of_mul_le_mul_left h hA
  have h2 : c / A * (y ^ 70 + 1) ≤ 2 * y ^ 69 := by
    have e : c / A * (2 * y ^ 70) = 2 * y ^ 69 * (y * (c / A)) := by ring
    calc c / A * (y ^ 70 + 1) ≤ c / A * (2 * y ^ 70) :=
          mul_le_mul_of_nonneg_left (by linarith) hβ0
      _ = 2 * y ^ 69 * (y * (c / A)) := e
      _ ≤ 2 * y ^ 69 * 1 := mul_le_mul_of_nonneg_left hβ (by linarith)
      _ = 2 * y ^ 69 := mul_one _
  linarith

/-- The count of the starts `n ≤ N` with `n ≤ T^h n`, for `N < 9^h ≤ 9 N`, in terms of a
seventieth root `y` of `N`. -/
theorem card_le_of_root {N h : ℕ} (hN : 0 < N) (hh : 1 ≤ h) (h9a : 9 ^ h ≤ 9 * N)
    (h9b : N < 9 ^ h) {y : ℝ} (hy0 : 0 ≤ y) (hy : y ^ 70 = N) (S : Finset ℕ)
    (hS : ∀ n ∈ S, n ≤ N ∧ n ≤ shortcutStep^[h] n) : (S.card : ℝ) ≤ 8 * y ^ 69 := by
  have hy1 : 1 ≤ y := by
    by_contra hcon
    have hlt : y < 1 := lt_of_not_ge hcon
    have h70 := pow_le_pow_of_le_one hy0 hlt.le (show 1 ≤ 70 by norm_num)
    rw [pow_one, hy] at h70
    have h2 : (1 : ℝ) ≤ N := by exact_mod_cast hN
    linarith
  have hnat := card_le_nat hh S hS
  have hE : (2 : ℝ) ^ h * S.card ≤ 2 ^ h * 3 ^ h +
      (((range (2 ^ h)).filter fun n => 2 ^ h < 3 ^ shortcutOddCount h n).card : ℝ) *
        (y ^ 70 + 1) + 2 ^ h * 2 ^ h := by
    rw [hy]
    exact_mod_cast hnat
  exact real_estimate (by positivity)
    (pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) (by norm_num : (2 : ℝ) ≤ 3) h)
    (three_pow_le h9a hy0 hy) hy1 (Nat.cast_nonneg _)
    (root_mul_le_one h9b hy0 hy (Nat.cast_nonneg _) (bad_ratio_pow_eight_le h)) hE

theorem root_spec (N : ℕ) :
    0 ≤ (N : ℝ) ^ ((1 : ℝ) / 70) ∧ ((N : ℝ) ^ ((1 : ℝ) / 70)) ^ 70 = N ∧
      ((N : ℝ) ^ ((1 : ℝ) / 70)) ^ 69 = (N : ℝ) ^ ((69 : ℝ) / 70) := by
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  refine ⟨Real.rpow_nonneg hN0 _, ?_, ?_⟩
  · rw [← Real.rpow_natCast, ← Real.rpow_mul hN0]
    norm_num
  · rw [← Real.rpow_natCast, ← Real.rpow_mul hN0]
    norm_num

theorem card_root_le {N : ℕ} (hN : 0 < N) (S : Finset ℕ)
    (hS : ∀ n ∈ S, n ≤ N ∧ n ≤ shortcutStep^[Nat.log 9 N + 1] n) :
    (S.card : ℝ) ≤ 8 * ((N : ℝ) ^ ((1 : ℝ) / 70)) ^ 69 := by
  have h9a : 9 ^ (Nat.log 9 N + 1) ≤ 9 * N := by
    calc 9 ^ (Nat.log 9 N + 1) = 9 * 9 ^ Nat.log 9 N := by rw [pow_succ, mul_comm]
      _ ≤ 9 * N := Nat.mul_le_mul_left 9 (Nat.pow_log_le_self 9 (by omega))
  have h9b : N < 9 ^ (Nat.log 9 N + 1) := Nat.lt_pow_succ_log_self (by norm_num) N
  exact card_le_of_root hN (by omega) h9a h9b (root_spec N).1 (root_spec N).2.1 S hS

/-- **Power saving.** At most `8 N^(69/70)` starts `n ≤ N` have not dropped below `n` after
`⌊log₉ N⌋ + 1` shortcut steps. -/
theorem card_rpow_le {N : ℕ} (hN : 0 < N) (S : Finset ℕ)
    (hS : ∀ n ∈ S, n ≤ N ∧ n ≤ shortcutStep^[Nat.log 9 N + 1] n) :
    (S.card : ℝ) ≤ 8 * (N : ℝ) ^ ((69 : ℝ) / 70) := by
  rw [← (root_spec N).2.2]
  exact card_root_le hN S hS

/-- The same bound without real powers: `#S^70 ≤ 8^70 N^69`. -/
theorem card_pow_le {N : ℕ} (hN : 0 < N) (S : Finset ℕ)
    (hS : ∀ n ∈ S, n ≤ N ∧ n ≤ shortcutStep^[Nat.log 9 N + 1] n) :
    S.card ^ 70 ≤ 8 ^ 70 * N ^ 69 := by
  have h := pow_le_pow_left₀ (Nat.cast_nonneg _) (card_root_le hN S hS) 70
  have e : (8 * ((N : ℝ) ^ ((1 : ℝ) / 70)) ^ 69) ^ 70 = 8 ^ 70 * (N : ℝ) ^ 69 := by
    have e1 : (8 * ((N : ℝ) ^ ((1 : ℝ) / 70)) ^ 69) ^ 70 =
        8 ^ 70 * (((N : ℝ) ^ ((1 : ℝ) / 70)) ^ 70) ^ 69 := by ring
    rw [e1, (root_spec N).2.1]
  rw [e] at h
  exact_mod_cast h

/-- At most `8 N^(69/70)` starts `n ≤ N` never drop below `n`. -/
theorem card_never_drop_le {N : ℕ} (hN : 0 < N) (S : Finset ℕ)
    (hS : ∀ n ∈ S, n ≤ N ∧ ∀ k, 1 ≤ k → n ≤ shortcutStep^[k] n) :
    (S.card : ℝ) ≤ 8 * (N : ℝ) ^ ((69 : ℝ) / 70) :=
  card_rpow_le hN S fun n hn => ⟨(hS n hn).1, (hS n hn).2 _ (by omega)⟩

end CollatzConjecture.StoppingTimeTail
