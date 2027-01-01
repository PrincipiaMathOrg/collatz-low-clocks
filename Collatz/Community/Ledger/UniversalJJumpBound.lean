import Collatz.Community.Ledger.UniversalJWidth

/-!
# Universal jump-size bound for lag-`q` balanced cycle profiles

Setting of `UniversalJWidth`: `0 < q < K`, `gcd(q, K) = 1`, `H (t + K) = H t - 1` and
`H (d + q) - H d ∈ {-1, 0}`; `L t = H t - H (t - 1)` and `J = #{t mod K : L t ≠ 0}`.

Main result (`jump_bound`): if `J ≥ 2` then every jump satisfies `4 |L t| ≤ J + 2`, i.e.
`|L t| ≤ ⌊(J + 2) / 4⌋`; positive jumps satisfy the sharper `4 L t ≤ J + 1` (`pos_jump_bound`).

The proof runs along the `q`-cycle: `ℓ n := L (t + n q)` is `K`-periodic, `1`-Lipschitz
(`ℓ (n+1) - ℓ n = f (t + n q) - f (t + n q - 1)`), sums to `-1` over a period and has `J` nonzero
values per period. For such sequences (`seq_jump_bound`) we use the *level-count* lemma: every level
strictly between `0` and the maximum `m` is crossed at least twice per period. Hence, with
`c = #{ℓ > 0}` and `P = ∑ max(ℓ, 0)`:
* `c ≥ 2m - 1` and `P ≥ m²` (`pos_lower`);
* `P ≤ m (c - m + 1)`, so `4 P ≤ (c + 1)²` (`pos_upper`).
Balancing the positive and negative masses (`P₊ - P₋ = -1`) gives the bound.
-/

namespace UniversalJJumpBound

open Finset UniversalJWidth

variable {K : ℕ}

/-- Periodicity over arbitrary multiples of the period. -/
theorem per_mul (g : ℤ → ℤ) (hg : ∀ n, g (n + K) = g n) (n : ℤ) (j : ℤ) :
    g (n + j * K) = g n := by
  induction j using Int.induction_on with
  | zero => simp
  | succ j ih => rw [show n + (j + 1) * K = (n + j * K) + K by ring, hg, ih]
  | pred j ih =>
    have := hg (n + (-(j : ℤ) - 1) * K)
    rw [show n + (-(j : ℤ) - 1) * K + K = n + -(j : ℤ) * K by ring, ih] at this
    exact this.symm

theorem per_mod (g : ℤ → ℤ) (hg : ∀ n, g (n + K) = g n) (n : ℤ) : g n = g (n % K) := by
  have := per_mul g hg (n % K) (n / K)
  rw [Int.emod_add_ediv_mul] at this
  exact this

/-- Discrete intermediate value theorem on `ℤ` with location, increasing version. -/
theorem ivt_loc (g : ℤ → ℤ) (hlip : ∀ n, |g (n + 1) - g n| ≤ 1) (a : ℤ) :
    ∀ k : ℕ, ∀ v, g a ≤ v → v ≤ g (a + k) → ∃ u, a ≤ u ∧ u ≤ a + k ∧ g u = v := by
  intro k
  induction k with
  | zero => intro v h1 h2; exact ⟨a, le_rfl, by simp, le_antisymm h1 (by simpa using h2)⟩
  | succ k ih =>
    intro v h1 h2
    by_cases hv : v ≤ g (a + k)
    · obtain ⟨u, hu1, hu2, hu3⟩ := ih v h1 hv
      exact ⟨u, hu1, by push_cast; omega, hu3⟩
    · have := hlip (a + k)
      rw [abs_le] at this
      refine ⟨a + k + 1, by omega, by push_cast; omega, ?_⟩
      push_cast at h2
      rw [show a + ((k : ℤ) + 1) = a + k + 1 by ring] at h2
      omega

/-- Discrete intermediate value theorem on `ℤ` with location, decreasing version. -/
theorem ivt_loc_down (g : ℤ → ℤ) (hlip : ∀ n, |g (n + 1) - g n| ≤ 1) (a : ℤ) (k : ℕ) (v : ℤ)
    (h1 : v ≤ g a) (h2 : g (a + k) ≤ v) : ∃ u, a ≤ u ∧ u ≤ a + k ∧ g u = v := by
  have hlip' : ∀ n, |(fun n => -g n) (n + 1) - (fun n => -g n) n| ≤ 1 := by
    intro n; have := hlip n; rw [abs_le] at this ⊢; constructor <;> linarith [this.1, this.2]
  obtain ⟨u, h3, h4, h5⟩ := ivt_loc (fun n => -g n) hlip' a k (-v) (by simp; omega) (by simp; omega)
  exact ⟨u, h3, h4, by simp at h5; omega⟩

/-- **Level-count lemma.** For a `K`-periodic `1`-Lipschitz sequence with a nonpositive value,
every level `v` with `0 < v < g x` is taken at least twice per period. -/
theorem level_two (hK : 0 < K) (g : ℤ → ℤ) (hg : ∀ n, g (n + K) = g n)
    (hlip : ∀ n, |g (n + 1) - g n| ≤ 1) (x y : ℤ) (hy : g y ≤ 0) (v : ℤ) (hv : 0 < v)
    (hvx : v < g x) : 2 ≤ ((range K).filter (fun i : ℕ => g i = v)).card := by
  set r := (x - y) % (K : ℤ) with hr
  have hr0 : 0 ≤ r := Int.emod_nonneg _ (by omega)
  have hrK : r < K := Int.emod_lt_of_pos _ (by omega)
  have hx' : g (y + r) = g x := by
    rw [per_mod g hg x, per_mod g hg (y + r)]
    congr 1
    rw [hr, Int.add_emod, Int.emod_emod_of_dvd _ (dvd_refl _), ← Int.add_emod]
    congr 1; ring
  have hr1 : r ≠ 0 := by intro h; rw [h, add_zero] at hx'; omega
  obtain ⟨u, hu1, hu2, hu3⟩ := ivt_loc g hlip y r.toNat v (by omega)
    (by rw [Int.toNat_of_nonneg hr0, hx']; omega)
  rw [Int.toNat_of_nonneg hr0] at hu2
  have hyK : g (y + r + ((K - r).toNat : ℕ)) = g y := by
    rw [Int.toNat_of_nonneg (by omega), show y + r + (K - r) = y + K by ring, hg]
  obtain ⟨w, hw1, hw2, hw3⟩ := ivt_loc_down g hlip (y + r) (K - r).toNat v
    (by rw [hx']; omega) (by rw [hyK]; omega)
  rw [Int.toNat_of_nonneg (by omega)] at hw2
  have huy : u ≠ y := by rintro rfl; omega
  have hur : u ≠ y + r := by rintro rfl; omega
  have hwr : w ≠ y + r := by rintro rfl; omega
  have hwK : w ≠ y + K := by rintro rfl; rw [hg] at hw3; omega
  rw [← count_shift K (fun z => g z = v) (fun z => by simp only [hg]) y]
  refine one_lt_card.mpr ⟨(u - y).toNat, ?_, (w - y).toNat, ?_, ?_⟩
  · rw [mem_filter, mem_range, Int.toNat_of_nonneg (by omega)]
    exact ⟨by omega, by rw [show y + (u - y) = u by ring]; exact hu3⟩
  · rw [mem_filter, mem_range, Int.toNat_of_nonneg (by omega)]
    exact ⟨by omega, by rw [show y + (w - y) = w by ring]; exact hw3⟩
  · omega

/-- `2 ∑_{k<n} (k + 1) = n (n + 1)`. -/
theorem gauss (n : ℕ) : 2 * ∑ k ∈ range n, ((k : ℤ) + 1) = n * (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ, mul_add, ih]; push_cast; ring

/-- **Positive-part bounds.** For a `K`-periodic `1`-Lipschitz sequence with a nonpositive value,
let `c = #{i < K : g i > 0}` and `P = ∑_{i<K, g i > 0} g i`. Then `4 P ≤ (c + 1)²`, and every
positive value `M = g x` has `2 M - 1 ≤ c` and `M² ≤ P`. -/
theorem pos_bounds (hK : 0 < K) (g : ℤ → ℤ) (hg : ∀ n, g (n + K) = g n)
    (hlip : ∀ n, |g (n + 1) - g n| ≤ 1) (y : ℤ) (hy : g y ≤ 0) :
    4 * (∑ i ∈ (range K).filter (fun i : ℕ => 0 < g i), g i) ≤
        ((((range K).filter (fun i : ℕ => 0 < g i)).card : ℤ) + 1) ^ 2 ∧
      ∀ x, 0 < g x → 2 * g x - 1 ≤ (((range K).filter (fun i : ℕ => 0 < g i)).card : ℤ) ∧
        g x ^ 2 ≤ ∑ i ∈ (range K).filter (fun i : ℕ => 0 < g i), g i := by
  set S := (range K).filter (fun i : ℕ => 0 < g i) with hS
  set c := S.card
  have hne : (range K).Nonempty := ⟨0, mem_range.mpr hK⟩
  set m := ((range K).image (fun i : ℕ => g i)).max' (hne.image _) with hm
  have hle : ∀ n : ℤ, g n ≤ m := by
    intro n
    rw [per_mod g hg n, show n % (K : ℤ) = (((n % K).toNat : ℕ) : ℤ) by
      rw [Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))]]
    apply le_max'
    exact mem_image_of_mem _ (mem_range.mpr (by
      have := Int.emod_lt_of_pos n (show (0 : ℤ) < K by omega); omega))
  obtain ⟨x₀, hx₀, hx₀'⟩ := mem_image.mp (max'_mem _ (hne.image (fun i : ℕ => g i)))
  rw [← hm] at hx₀'
  by_cases hm0 : m ≤ 0
  · have hSe : S = ∅ := by
      rw [hS, filter_eq_empty_iff]; intro i _; have := hle i; omega
    refine ⟨by rw [hSe]; simp only [sum_empty, mul_zero]; positivity, fun x hx => ?_⟩
    have := hle x; omega
  push_neg at hm0
  obtain ⟨m', hm'⟩ : ∃ m' : ℕ, m = m' + 1 := ⟨(m - 1).toNat, by omega⟩
  -- level counts
  let n : ℕ → ℤ := fun k => (((range K).filter (fun i : ℕ => g i = k + 1)).card : ℤ)
  have fib : ∀ F : ℤ → ℤ, ∑ i ∈ S, F (g i) = ∑ k ∈ range (m' + 1), n k * F (k + 1) := by
    intro F
    rw [← sum_fiberwise_of_maps_to (g := fun i : ℕ => (g i - 1).toNat) (t := range (m' + 1))]
    · apply sum_congr rfl
      intro k _
      have e : S.filter (fun i : ℕ => (g i - 1).toNat = k) =
          (range K).filter (fun i : ℕ => g i = k + 1) := by
        rw [hS, filter_filter]; apply filter_congr; intro i _; omega
      rw [e, sum_congr rfl (g := fun _ => F (k + 1)), sum_const, nsmul_eq_mul]
      intro i hi; rw [mem_filter] at hi; rw [hi.2]
    · intro i hi
      rw [hS, mem_filter] at hi
      have := hle i
      rw [mem_range]; omega
  have nlow : ∀ k ∈ range m', 2 ≤ n k := by
    intro k hk
    rw [mem_range] at hk
    have := level_two hK g hg hlip x₀ y hy (k + 1) (by omega) (by rw [hx₀']; omega)
    simp only [n]; exact_mod_cast this
  have ntop : 1 ≤ n m' := by
    have : x₀ ∈ (range K).filter (fun i : ℕ => g i = (m' : ℤ) + 1) := by
      rw [mem_filter]; exact ⟨hx₀, by rw [hx₀']; omega⟩
    have := card_pos.mpr ⟨x₀, this⟩
    simp only [n]; omega
  have low : ∀ F : ℤ → ℤ, (∀ k ∈ range (m' + 1), 0 ≤ F (k + 1)) →
      2 * ∑ k ∈ range m', F (k + 1) + F (m' + 1) ≤ ∑ i ∈ S, F (g i) := by
    intro F hF
    rw [fib, sum_range_succ, mul_sum]
    have h1 : ∑ k ∈ range m', 2 * F (k + 1) ≤ ∑ k ∈ range m', n k * F (k + 1) := by
      apply sum_le_sum; intro k hk
      exact mul_le_mul_of_nonneg_right (nlow k hk)
        (hF k (mem_range.mpr (by rw [mem_range] at hk; omega)))
    have h2 : F (m' + 1) ≤ n m' * F (m' + 1) := by
      have := hF m' (mem_range.mpr (by omega)); nlinarith
    push_cast at h2 ⊢
    linarith
  have L1 := low (fun _ => 1) (fun _ _ => by norm_num)
  simp only [sum_const, card_range, nsmul_eq_mul, mul_one] at L1
  have L2 := low (fun v => v) (fun k _ => by positivity)
  have g2 := gauss m'
  push_cast at L2
  have L3 := low (fun v => (m' : ℤ) + 1 - v)
    (fun k hk => by rw [mem_range] at hk; push_cast; omega)
  simp only [sum_sub_distrib, sum_const, card_range, nsmul_eq_mul] at L3
  push_cast at L3
  have hcS : ((S.card : ℕ) : ℤ) = (c : ℤ) := rfl
  rw [hcS] at L1 L3
  refine ⟨?_, fun x hx => ?_⟩
  · nlinarith [sq_nonneg ((c : ℤ) + 1 - 2 * (m' + 1))]
  · have := hle x
    constructor
    · nlinarith
    · nlinarith

/-- Splitting a sum over a period into positive and negative parts. -/
theorem sum_split (g : ℤ → ℤ) (s : Finset ℕ) :
    ∑ i ∈ s, g i = ∑ i ∈ s.filter (fun i : ℕ => 0 < g i), g i -
      ∑ i ∈ s.filter (fun i : ℕ => 0 < -g i), -g i := by
  rw [sum_filter, sum_filter, ← sum_sub_distrib]
  apply sum_congr rfl; intro i _
  split_ifs with h1 h2 h2
  · omega
  · omega
  · simp only [zero_sub, neg_neg]
  · omega

theorem count_split (g : ℤ → ℤ) (s : Finset ℕ) :
    (s.filter (fun i : ℕ => g i ≠ 0)).card = (s.filter (fun i : ℕ => 0 < g i)).card +
      (s.filter (fun i : ℕ => 0 < -g i)).card := by
  rw [← card_union_of_disjoint]
  · congr 1; ext i; simp only [mem_filter, mem_union, ← and_or_left]
    apply and_congr_right; intro _
    constructor
    · intro h; omega
    · intro h; omega
  · rw [disjoint_filter]; intro i _ h; omega

/-- **Jump bound for balanced sequences.** A `K`-periodic `1`-Lipschitz sequence summing to `-1`
over a period, with `J ≥ 2` nonzero values per period, satisfies `4 |g t| ≤ J + 2` everywhere,
and `4 g t ≤ J + 1` at positive values. -/
theorem seq_jump_bound (hK : 0 < K) (g : ℤ → ℤ) (hg : ∀ n, g (n + K) = g n)
    (hlip : ∀ n, |g (n + 1) - g n| ≤ 1) (hsum : ∑ i ∈ range K, g i = -1) (J : ℕ)
    (hJ : ((range K).filter (fun i : ℕ => g i ≠ 0)).card = J) (t : ℤ) :
    (0 < g t → 4 * g t ≤ J + 1) ∧ (2 ≤ J → 4 * |g t| ≤ J + 2) := by
  have hg' : ∀ n, (fun n => -g n) (n + K) = (fun n => -g n) n := fun n => by simp [hg]
  have hlip' : ∀ n, |(fun n => -g n) (n + 1) - (fun n => -g n) n| ≤ 1 := by
    intro n; have := hlip n; rw [abs_le] at this ⊢; constructor <;> linarith [this.1, this.2]
  have hs := sum_split g (range K)
  have hc := count_split g (range K)
  rw [hsum] at hs
  rw [hJ] at hc
  have hcz : (J : ℤ) = (((range K).filter (fun i : ℕ => 0 < g i)).card : ℤ) +
      (((range K).filter (fun i : ℕ => 0 < -g i)).card : ℤ) := by exact_mod_cast hc
  -- some negative value exists
  obtain ⟨y, hy⟩ : ∃ y : ℤ, g y < 0 := by
    by_contra h
    push_neg at h
    have : 0 ≤ ∑ i ∈ range K, g i := sum_nonneg (fun i _ => h i)
    omega
  have pos_case : 0 < g t → 4 * g t ≤ J + 1 := by
    intro ht
    have A := (pos_bounds hK g hg hlip y hy.le).2 t ht
    have B := (pos_bounds hK (fun n => -g n) hg' hlip' t (by simp; omega)).1
    try simp only at B
    set cp := (((range K).filter (fun i : ℕ => 0 < g i)).card : ℤ)
    set cn := (((range K).filter (fun i : ℕ => 0 < -g i)).card : ℤ)
    have hcn : 2 * g t ≤ cn := by
      by_contra h; push_neg at h
      have h0 : (0 : ℤ) ≤ cn := by positivity
      nlinarith
    omega
  refine ⟨pos_case, fun hJ2 => ?_⟩
  rcases lt_trichotomy (g t) 0 with ht | ht | ht
  · rw [abs_of_neg ht]
    obtain ⟨z, hz⟩ : ∃ z : ℤ, 0 ≤ g z := by
      by_contra h
      push_neg at h
      have h1 : ∑ i ∈ range K, g i ≤ ∑ i ∈ range K, (-1 : ℤ) :=
        sum_le_sum (fun i _ => by have := h i; omega)
      simp only [sum_const, card_range, nsmul_eq_mul, mul_neg, mul_one] at h1
      have h2 : J ≤ K := by rw [← hJ]; exact (card_filter_le _ _).trans (by simp)
      omega
    have A := (pos_bounds hK (fun n => -g n) hg' hlip' z (by simp; omega)).2 t (by simp; omega)
    have B := (pos_bounds hK g hg hlip t ht.le).1
    try simp only at A
    set cp := (((range K).filter (fun i : ℕ => 0 < g i)).card : ℤ)
    set cn := (((range K).filter (fun i : ℕ => 0 < -g i)).card : ℤ)
    by_cases hM : g t = -1
    · rw [hM]; omega
    have hcp : -2 * g t - 1 ≤ cp := by
      by_contra h; push_neg at h
      have h0 : (0 : ℤ) ≤ cp := by positivity
      have h3 : (cp + 1) ^ 2 ≤ (-2 * g t - 1) ^ 2 := pow_le_pow_left₀ (by omega) (by omega) 2
      have h4 : g t ≤ -2 := by omega
      nlinarith
    omega
  · rw [ht, abs_zero]; omega
  · rw [abs_of_pos ht]; have := pos_case ht; omega

/-- Sums of a `K`-periodic function along the `q`-cycle equal sums over a period. -/
theorem sum_cycle {M : Type*} [AddCommMonoid M] {q : ℕ} (hK : 0 < K) (hcop : Nat.Coprime q K)
    (F : ℤ → M) (hF : ∀ x, F (x + K) = F x) (t : ℤ) :
    ∑ n ∈ range K, F (t + n * q) = ∑ i ∈ range K, F i := by
  have hKz : (0 : ℤ) < K := by omega
  have pm : ∀ x, F x = F (x % K) := by
    have pmul : ∀ x (j : ℤ), F (x + j * K) = F x := by
      intro x j
      induction j using Int.induction_on with
      | zero => simp
      | succ j ih => rw [show x + (j + 1) * K = (x + j * K) + K by ring, hF, ih]
      | pred j ih =>
        have := hF (x + (-(j : ℤ) - 1) * K)
        rw [show x + (-(j : ℤ) - 1) * K + K = x + -(j : ℤ) * K by ring, ih] at this
        exact this.symm
    intro x
    have := pmul (x % K) (x / K)
    rw [Int.emod_add_ediv_mul] at this
    exact this
  let φ : ℕ → ℕ := fun n => ((t + n * q) % K).toNat
  have hφ : ∀ n, ((φ n : ℕ) : ℤ) = (t + n * q) % K := fun n =>
    Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))
  have hmaps : ∀ n ∈ range K, φ n ∈ range K := by
    intro n _; rw [mem_range]; have := Int.emod_lt_of_pos (t + n * q) hKz; have := hφ n; omega
  have hinj : Set.InjOn φ (range K) := by
    intro a ha b hb hab
    rw [coe_range, Set.mem_Iio] at ha hb
    have h1 : (t + a * q) % K = (t + b * q) % K := by rw [← hφ, ← hφ, hab]
    rw [Int.emod_eq_emod_iff_emod_sub_eq_zero] at h1
    have h2 : (K : ℤ) ∣ ((a : ℤ) - b) * q := by
      rw [show ((a : ℤ) - b) * q = t + a * q - (t + b * q) by ring]
      exact Int.dvd_of_emod_eq_zero h1
    have hco : IsCoprime (K : ℤ) (q : ℤ) := by
      rw [Int.isCoprime_iff_gcd_eq_one]; exact_mod_cast hcop.symm
    have h3 := hco.dvd_of_dvd_mul_right h2
    have h4 := Int.eq_zero_of_abs_lt_dvd h3 (by rw [abs_lt]; constructor <;> omega)
    omega
  have himg : (range K).image φ = range K := by
    apply eq_of_subset_of_card_le
    · intro i hi; obtain ⟨n, hn, rfl⟩ := mem_image.mp hi; exact hmaps n hn
    · rw [card_image_of_injOn hinj]
  calc ∑ n ∈ range K, F (t + n * q) = ∑ n ∈ range K, F (φ n) := by
        apply sum_congr rfl; intro n _; rw [hφ, ← pm]
    _ = ∑ i ∈ (range K).image φ, F i := (sum_image (f := fun i : ℕ => F (i : ℤ)) hinj).symm
    _ = ∑ i ∈ range K, F i := by rw [himg]

/-- **Universal jump-size bound.** In the setting of `UniversalJWidth`, if `J ≥ 2` then every jump
satisfies `4 |H t - H (t - 1)| ≤ J + 2`, i.e. `|L t| ≤ ⌊(J + 2)/4⌋`, and every positive jump
satisfies `4 (H t - H (t - 1)) ≤ J + 1`. -/
theorem jump_bound {q : ℕ} {H : ℤ → ℤ} (hq : q < K) (hcop : Nat.Coprime q K)
    (hper : ∀ t, H (t + K) = H t - 1)
    (hwin : ∀ d, H (d + q) - H d = -1 ∨ H (d + q) - H d = 0) (J : ℕ)
    (hJ : ((range K).filter (fun i : ℕ => H i ≠ H (i - 1))).card = J) (t : ℤ) :
    (0 < H t - H (t - 1) → 4 * (H t - H (t - 1)) ≤ J + 1) ∧
      (2 ≤ J → 4 * |H t - H (t - 1)| ≤ J + 2) := by
  have hK : 0 < K := by omega
  have Lp : ∀ x, L H (x + K) = L H x := L_periodic K H hper
  let g : ℤ → ℤ := fun n => L H (t + n * q)
  have hg : ∀ n, g (n + K) = g n := by
    intro n
    simp only [g]
    have := per_mul (L H) Lp (t + n * q) q
    rw [show t + (n + K) * q = t + n * q + q * K by ring]; exact this
  have hlip : ∀ n, |g (n + 1) - g n| ≤ 1 := by
    intro n
    simp only [g, L]
    have h1 := hwin (t + n * q)
    have h2 := hwin (t + n * q - 1)
    rw [show t + (n + 1) * q = t + n * q + q by ring,
      show t + n * q + q - 1 = t + n * q - 1 + q by ring]
    rw [abs_le]; constructor <;> rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> linarith
  have hsum : ∑ i ∈ range K, g i = -1 := by
    simp only [g]
    rw [sum_cycle hK hcop (L H) Lp t]
    simp only [L]
    have := Finset.sum_range_sub (fun i : ℕ => H ((i : ℤ) - 1)) K
    simp only [Nat.cast_add, Nat.cast_one, add_sub_cancel_right] at this
    rw [this]
    have h := hper (-1)
    rw [show (-1 : ℤ) + K = (K : ℤ) - 1 by ring] at h
    simp [h]
  have hcount : ((range K).filter (fun i : ℕ => g i ≠ 0)).card = J := by
    rw [card_filter, ← hJ, card_filter]
    simp only [g]
    rw [sum_cycle hK hcop (fun x => if L H x ≠ 0 then 1 else 0) (fun x => by simp only [Lp]) t]
    apply sum_congr rfl; intro i _; simp only [L, ne_eq, sub_eq_zero]
  have := seq_jump_bound hK g hg hlip hsum J hcount 0
  simpa [g, L] using this

end UniversalJJumpBound
