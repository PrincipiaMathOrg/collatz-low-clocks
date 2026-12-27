import Collatz.Community.Ledger.CycleBandBridge

/-!
# Cycle band, full range: `R < 6` for the shortcut map (conditional)

Stage 2 of the cycle-band formalization of @anton's note n-683328858e. The landed module
`CycleBandFinite` proves `cycle_min_bounded` for odd-state ratio `Λ` with `Λ^7 < 4096`, using a
harmonic bound on `Δ = Σ log(1 + 1/(3x))`. The note's final step instead uses `k = o(m)` (the
number of odd states of a cycle with all states in `[m, 4m]` is `o(m)`, by parity windows and a
binomial tail, n-51c31a45de), which makes `Δ → 0` and allows every `Λ < 4`.

* `cycle_len_small`: for `δ > 0` there is `m₁` such that every such cycle with minimum `m ≥ m₁`
  has `k ≤ δ m`.
* `cycle_min_bounded_four`: under `LinearFormBound23`, for `1 ≤ Λ < 4`, bounded-ratio cycles of odd
  states have bounded minimum.
* `collatz_cycle_min_bounded_twelve`: the same for `collatzStep` cycles whose elements are all at
  most `R` times the minimum, `3 ≤ R < 12`. For the shortcut map this is `max ≤ R' min` with
  `R' = R/2 < 6`, the statement of n-683328858e.
-/

namespace CollatzConjecture.CycleBand

open Finset

/-! ## `k = o(m)`: parity windows and a binomial tail (n-51c31a45de) -/

/-- Every exponent of an odd trajectory is at least `1`. -/
theorem window_one_le_e {x e : ℕ → ℕ} (hodd : ∀ n, Odd (x n))
    (hstep : ∀ n, 2 ^ e n * x (n + 1) = 3 * x n + 1) (n : ℕ) : 1 ≤ e n := by
  by_contra h
  have h0 : e n = 0 := by omega
  have hs := hstep n
  rw [h0, pow_zero, one_mul] at hs
  obtain ⟨a, ha⟩ := hodd n
  obtain ⟨b, hb⟩ := hodd (n + 1)
  omega

/-- Class lemma: states whose exponents agree on a window of length `r` are congruent modulo
`2 ^ (window sum + 1)`. -/
theorem window_class_dvd {x e : ℕ → ℕ} (hodd : ∀ n, Odd (x n))
    (hstep : ∀ n, 2 ^ e n * x (n + 1) = 3 * x n + 1) :
    ∀ r i j, (∀ l < r, e (i + l) = e (j + l)) →
      (2 : ℤ) ^ (∑ l ∈ range r, e (i + l) + 1) ∣ (x i : ℤ) - x j := by
  intro r
  induction r with
  | zero =>
    intro i j _
    obtain ⟨a, ha⟩ := hodd i
    obtain ⟨b, hb⟩ := hodd j
    simp only [range_zero, sum_empty, zero_add, pow_one]
    exact ⟨(a : ℤ) - b, by rw [ha, hb]; push_cast; ring⟩
  | succ r ih =>
    intro i j h
    have he : e i = e j := by simpa using h 0 (Nat.succ_pos r)
    have h' : ∀ l < r, e (i + 1 + l) = e (j + 1 + l) := by
      intro l hl
      have := h (l + 1) (by omega)
      rwa [show i + (l + 1) = i + 1 + l by omega, show j + (l + 1) = j + 1 + l by omega] at this
    have ih' := ih (i + 1) (j + 1) h'
    have hsum : ∑ l ∈ range (r + 1), e (i + l) = e i + ∑ l ∈ range r, e (i + 1 + l) := by
      rw [sum_range_succ', add_zero, add_comm]
      congr 1
      refine sum_congr rfl fun l _ => ?_
      rw [show i + (l + 1) = i + 1 + l by omega]
    rw [hsum]
    have hi : (2 : ℤ) ^ e i * x (i + 1) = 3 * x i + 1 := by exact_mod_cast hstep i
    have hj : (2 : ℤ) ^ e i * x (j + 1) = 3 * x j + 1 := by rw [he]; exact_mod_cast hstep j
    have key : (2 : ℤ) ^ (e i + ∑ l ∈ range r, e (i + 1 + l) + 1) ∣ 3 * ((x i : ℤ) - x j) := by
      have h3 : 3 * ((x i : ℤ) - x j) = 2 ^ e i * ((x (i + 1) : ℤ) - x (j + 1)) := by
        linear_combination hj - hi
      rw [h3, add_assoc, pow_add]
      exact mul_dvd_mul_left _ ih'
    have hcop : IsCoprime ((2 : ℤ) ^ (e i + ∑ l ∈ range r, e (i + 1 + l) + 1)) 3 := by
      apply IsCoprime.pow_left
      exact ⟨-1, 1, by norm_num⟩
    exact hcop.dvd_of_dvd_mul_left key

/-- One step: `100 * 2 ^ e l * x (l + 1) ≤ 301 * x l` when `100 ≤ x l`. -/
theorem window_step_le {x e : ℕ → ℕ} (h100 : ∀ n, 100 ≤ x n)
    (hstep : ∀ n, 2 ^ e n * x (n + 1) = 3 * x n + 1) (l : ℕ) :
    100 * 2 ^ e l * x (l + 1) ≤ 301 * x l := by
  have hs := hstep l
  have hl := h100 l
  rw [mul_assoc, hs]
  omega

/-- Telescoping the step bound along a window. -/
theorem window_tele {x e : ℕ → ℕ} (h100 : ∀ n, 100 ≤ x n)
    (hstep : ∀ n, 2 ^ e n * x (n + 1) = 3 * x n + 1) (i r : ℕ) :
    100 ^ r * 2 ^ (∑ l ∈ range r, e (i + l)) * x (i + r) ≤ 301 ^ r * x i := by
  induction r with
  | zero => simp
  | succ r ih =>
    have hs := window_step_le h100 hstep (i + r)
    rw [sum_range_succ, show i + (r + 1) = i + r + 1 by omega]
    calc 100 ^ (r + 1) * 2 ^ (∑ l ∈ range r, e (i + l) + e (i + r)) * x (i + r + 1)
        = 100 ^ r * 2 ^ (∑ l ∈ range r, e (i + l)) * (100 * 2 ^ e (i + r) * x (i + r + 1)) := by
          ring
      _ ≤ 100 ^ r * 2 ^ (∑ l ∈ range r, e (i + l)) * (301 * x (i + r)) :=
          Nat.mul_le_mul_left _ hs
      _ = 301 * (100 ^ r * 2 ^ (∑ l ∈ range r, e (i + l)) * x (i + r)) := by ring
      _ ≤ 301 * (301 ^ r * x i) := Nat.mul_le_mul_left _ ih
      _ = 301 ^ (r + 1) * x i := by ring

/-- Window sum bound: in the band `[m, 4 m]` with `100 ≤ m`, a window of length `5 t` has
exponent sum at most `8 t + 2`. -/
theorem window_sum_le {x e : ℕ → ℕ} {m : ℕ} (hm : 100 ≤ m)
    (hstep : ∀ n, 2 ^ e n * x (n + 1) = 3 * x n + 1)
    (hlo : ∀ n, m ≤ x n) (hhi : ∀ n, x n ≤ 4 * m) (i t : ℕ) :
    ∑ l ∈ range (5 * t), e (i + l) ≤ 8 * t + 2 := by
  have h100 : ∀ n, 100 ≤ x n := fun n => hm.trans (hlo n)
  have htele := window_tele h100 hstep i (5 * t)
  set S := ∑ l ∈ range (5 * t), e (i + l) with hS
  have h1 : 100 ^ (5 * t) * 2 ^ S * m ≤ 301 ^ (5 * t) * (4 * m) := by
    calc 100 ^ (5 * t) * 2 ^ S * m ≤ 100 ^ (5 * t) * 2 ^ S * x (i + 5 * t) :=
          Nat.mul_le_mul_left _ (hlo _)
      _ ≤ 301 ^ (5 * t) * x i := htele
      _ ≤ 301 ^ (5 * t) * (4 * m) := Nat.mul_le_mul_left _ (hhi _)
  have hmpos : 0 < m := by omega
  have h2 : 100 ^ (5 * t) * 2 ^ S ≤ 4 * 301 ^ (5 * t) := by
    have h1' : 100 ^ (5 * t) * 2 ^ S * m ≤ (4 * 301 ^ (5 * t)) * m := by
      calc 100 ^ (5 * t) * 2 ^ S * m ≤ 301 ^ (5 * t) * (4 * m) := h1
        _ = (4 * 301 ^ (5 * t)) * m := by ring
    exact Nat.le_of_mul_le_mul_right h1' hmpos
  have h3 : 301 ^ (5 * t) ≤ 2 ^ (8 * t) * 100 ^ (5 * t) := by
    rw [pow_mul, pow_mul, pow_mul, ← mul_pow]
    exact Nat.pow_le_pow_left (by norm_num) t
  have h4 : 100 ^ (5 * t) * 2 ^ S ≤ 100 ^ (5 * t) * 2 ^ (8 * t + 2) := by
    calc 100 ^ (5 * t) * 2 ^ S ≤ 4 * 301 ^ (5 * t) := h2
      _ ≤ 4 * (2 ^ (8 * t) * 100 ^ (5 * t)) := Nat.mul_le_mul_left _ h3
      _ = 100 ^ (5 * t) * 2 ^ (8 * t + 2) := by ring
  have h5 : 2 ^ S ≤ 2 ^ (8 * t + 2) := Nat.le_of_mul_le_mul_left h4 (by positivity)
  exact (Nat.pow_le_pow_iff_right (by norm_num)).mp h5

/-- A set of distinct naturals in `[m, 4 m]`, pairwise congruent modulo `d`, has at most
`3 m / d + 1` elements. -/
theorem window_card_le_of_congr {F : Finset ℕ} {f : ℕ → ℕ} {m d : ℕ}
    (hinj : Set.InjOn f F) (hlo : ∀ i ∈ F, m ≤ f i) (hhi : ∀ i ∈ F, f i ≤ 4 * m)
    (hcong : ∀ i ∈ F, ∀ j ∈ F, (d : ℤ) ∣ (f i : ℤ) - f j) :
    F.card ≤ 3 * m / d + 1 := by
  have h := Finset.card_le_card_of_injOn (fun i => (f i - m) / d)
    (s := F) (t := range (3 * m / d + 1)) ?_ ?_
  · simpa using h
  · intro i hi
    have h1 := hhi i hi
    have h2 : (f i - m) / d ≤ 3 * m / d := Nat.div_le_div_right (by omega)
    simp only [coe_range, Set.mem_Iio]
    omega
  · intro i hi j hj hij
    simp only at hij
    apply hinj hi hj
    have hli := hlo i hi
    have hlj := hlo j hj
    have hmod : (f j - m) % d = (f i - m) % d := by
      have hc := hcong i hi j hj
      have : ((f i - m : ℕ) : ℤ) - ((f j - m : ℕ) : ℤ) = (f i : ℤ) - f j := by
        push_cast [Nat.cast_sub hli, Nat.cast_sub hlj]
        ring
      exact (Nat.modEq_iff_dvd (n := d) (a := f j - m) (b := f i - m)).mpr (this ▸ hc)
    have hA := Nat.div_add_mod (f i - m) d
    have hB := Nat.div_add_mod (f j - m) d
    have heq : f i - m = f j - m := by
      rw [← hA, ← hB, hij, hmod]
    omega

/-- The parity words of length `r` with entries in `[1, B]` and sum at most `B`. -/
def windowWords (B r : ℕ) : Finset (Fin r → ℕ) :=
  (Fintype.piFinset fun _ : Fin r => Ico 1 (B + 1)).filter (fun w => ∑ l, w l ≤ B)

theorem windowWords_card_le (B r : ℕ) : (windowWords B r).card ≤ B ^ r := by
  calc (windowWords B r).card ≤ (Fintype.piFinset fun _ : Fin r => Ico 1 (B + 1)).card :=
        card_filter_le _ _
    _ = B ^ r := by simp [Fintype.card_piFinset]

theorem window_geom_third_le (B : ℕ) : ∑ a ∈ Ico 1 (B + 1), (1 / 3 : ℝ) ^ a ≤ 1 / 2 := by
  have := geom_sum_Ico_le_of_lt_one (x := (1 / 3 : ℝ)) (m := 1) (n := B + 1)
    (by norm_num) (by norm_num)
  calc _ ≤ _ := this
    _ = 1 / 2 := by norm_num

/-- Chernoff-type bound on the total weight `∑ 2 ^ (-Σ w)` of the words. -/
theorem windowWords_weight_le (B r : ℕ) :
    ∑ w ∈ windowWords B r, (1 / 2 : ℝ) ^ (∑ l, w l) ≤ (3 / 2) ^ B * (1 / 2) ^ r := by
  calc ∑ w ∈ windowWords B r, (1 / 2 : ℝ) ^ (∑ l, w l)
      ≤ ∑ w ∈ windowWords B r, (3 / 2 : ℝ) ^ B * (1 / 3) ^ (∑ l, w l) := by
        apply sum_le_sum
        intro w hw
        have hle : ∑ l, w l ≤ B := (mem_filter.mp hw).2
        obtain ⟨c, hc⟩ := Nat.exists_eq_add_of_le hle
        rw [hc, pow_add]
        have h2 : (3 / 2 : ℝ) ^ (∑ l, w l) * (1 / 3) ^ (∑ l, w l) = (1 / 2) ^ (∑ l, w l) := by
          rw [← mul_pow]; norm_num
        calc (1 / 2 : ℝ) ^ (∑ l, w l) = (1 / 2) ^ (∑ l, w l) * 1 := by ring
          _ ≤ (1 / 2) ^ (∑ l, w l) * (3 / 2) ^ c := by
            gcongr
            exact one_le_pow₀ (by norm_num)
          _ = _ := by rw [← h2]; ring
    _ = (3 / 2) ^ B * ∑ w ∈ windowWords B r, (1 / 3 : ℝ) ^ (∑ l, w l) := by rw [mul_sum]
    _ ≤ (3 / 2) ^ B * ∑ w ∈ Fintype.piFinset (fun _ : Fin r => Ico 1 (B + 1)),
          (1 / 3 : ℝ) ^ (∑ l, w l) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => by positivity)
    _ = (3 / 2) ^ B * ∏ _l : Fin r, ∑ a ∈ Ico 1 (B + 1), (1 / 3 : ℝ) ^ a := by
        rw [prod_univ_sum]
        congr 1
        refine sum_congr rfl fun w _ => ?_
        rw [prod_pow_eq_pow_sum]
    _ ≤ (3 / 2) ^ B * (1 / 2) ^ r := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        simp only [prod_const, card_univ, Fintype.card_fin]
        exact pow_le_pow_left₀ (by positivity) (window_geom_third_le B) r

/-- Fiber count: the period is at most `(3/2) m · weight + #words`. -/
theorem window_count_le {x e : ℕ → ℕ} {k r B m : ℕ}
    (hodd : ∀ n, Odd (x n)) (hstep : ∀ n, 2 ^ e n * x (n + 1) = 3 * x n + 1)
    (hdist : ∀ i < k, ∀ j < k, x i = x j → i = j)
    (hlo : ∀ n, m ≤ x n) (hhi : ∀ n, x n ≤ 4 * m)
    (hS : ∀ i, ∑ l ∈ range r, e (i + l) ≤ B) :
    (k : ℝ) ≤ 3 / 2 * m * ∑ w ∈ windowWords B r, (1 / 2 : ℝ) ^ (∑ l, w l) +
      (windowWords B r).card := by
  have he1 := window_one_le_e hodd hstep
  set W : ℕ → (Fin r → ℕ) := fun i l => e (i + l) with hWdef
  have hWsum : ∀ i, ∑ l, W i l = ∑ l ∈ range r, e (i + l) := fun i =>
    Fin.sum_univ_eq_sum_range (fun l => e (i + l)) r
  have hW : ∀ i ∈ range k, W i ∈ windowWords B r := by
    intro i _
    simp only [windowWords, mem_filter, Fintype.mem_piFinset, mem_Ico]
    refine ⟨fun l => ⟨he1 _, ?_⟩, ?_⟩
    · have h1 : e (i + l) ≤ ∑ l ∈ range r, e (i + l) :=
        single_le_sum (f := fun l => e (i + l)) (fun _ _ => Nat.zero_le _)
          (mem_range.mpr l.isLt)
      have h2 := hS i
      simp only [hWdef]
      omega
    · rw [hWsum]; exact hS i
  have hfib : ∀ w ∈ windowWords B r,
      ((range k).filter (fun i => W i = w)).card ≤ 3 * m / 2 ^ (∑ l, w l + 1) + 1 := by
    intro w _
    apply window_card_le_of_congr (f := x)
    · intro i hi j hj hij
      rw [mem_coe, mem_filter, mem_range] at hi hj
      exact hdist i hi.1 j hj.1 hij
    · intro i _; exact hlo i
    · intro i _; exact hhi i
    · intro i hi j hj
      simp only [mem_filter, mem_range] at hi hj
      have hij : ∀ l < r, e (i + l) = e (j + l) := by
        intro l hl
        have h1 := congrFun hi.2 ⟨l, hl⟩
        have h2 := congrFun hj.2 ⟨l, hl⟩
        simp only [hWdef] at h1 h2
        rw [h1, h2]
      have hd := window_class_dvd hodd hstep r i j hij
      have hs : ∑ l, w l = ∑ l ∈ range r, e (i + l) := by rw [← hi.2, hWsum]
      rw [hs]
      push_cast
      exact hd
  have hcard : k = ∑ w ∈ windowWords B r, ((range k).filter (fun i => W i = w)).card := by
    have := card_eq_sum_card_fiberwise (f := W) (s := range k) (t := windowWords B r)
      (fun i hi => hW i hi)
    simpa using this
  calc (k : ℝ) = ∑ w ∈ windowWords B r, (((range k).filter (fun i => W i = w)).card : ℝ) := by
        exact_mod_cast hcard
    _ ≤ ∑ w ∈ windowWords B r, (3 / 2 * m * (1 / 2 : ℝ) ^ (∑ l, w l) + 1) := by
        apply sum_le_sum
        intro w hw
        have h1 := hfib w hw
        have h2 : ((3 * m / 2 ^ (∑ l, w l + 1) : ℕ) : ℝ) ≤
            ((3 * m : ℕ) : ℝ) / ((2 ^ (∑ l, w l + 1) : ℕ) : ℝ) := Nat.cast_div_le
        have h3 : ((3 * m : ℕ) : ℝ) / ((2 ^ (∑ l, w l + 1) : ℕ) : ℝ) =
            3 / 2 * m * (1 / 2 : ℝ) ^ (∑ l, w l) := by
          push_cast
          rw [one_div_pow, pow_succ]
          field_simp
        calc (((range k).filter (fun i => W i = w)).card : ℝ)
            ≤ ((3 * m / 2 ^ (∑ l, w l + 1) + 1 : ℕ) : ℝ) := by exact_mod_cast h1
          _ = ((3 * m / 2 ^ (∑ l, w l + 1) : ℕ) : ℝ) + 1 := by push_cast; ring
          _ ≤ _ := by linarith
    _ = 3 / 2 * m * ∑ w ∈ windowWords B r, (1 / 2 : ℝ) ^ (∑ l, w l) +
          (windowWords B r).card := by
        rw [sum_add_distrib, mul_sum]
        simp

/-- `k = o(m)` for cycles of odd states in the band `[m, 4 m]`. -/
theorem cycle_len_small {δ : ℝ} (hδ : 0 < δ) : ∃ m₁ : ℕ, ∀ (x e : ℕ → ℕ) (k : ℕ), 0 < k →
    (∀ n, Odd (x n)) → (∀ n, 2 ^ e n * x (n + 1) = 3 * x n + 1) → (∀ n, x (n + k) = x n) →
    (∀ i < k, ∀ j < k, x i = x j → i = j) → (∀ n, x 0 ≤ x n) → (∀ n, x n ≤ 4 * x 0) →
    m₁ ≤ x 0 → (k : ℝ) ≤ δ * x 0 := by
  obtain ⟨t, ht⟩ := exists_pow_lt_of_lt_one (show (0 : ℝ) < 4 * δ / 27 by positivity)
    (show (6561 / 8192 : ℝ) < 1 by norm_num)
  refine ⟨max 100 ⌈2 * ((8 * t + 2 : ℕ) : ℝ) ^ (5 * t) / δ⌉₊, ?_⟩
  intro x e k _ hodd hstep _ hdist hlo hhi hm
  have hm100 : 100 ≤ x 0 := le_trans (le_max_left _ _) hm
  have hmceil : 2 * ((8 * t + 2 : ℕ) : ℝ) ^ (5 * t) / δ ≤ x 0 :=
    (Nat.le_ceil _).trans (by exact_mod_cast le_trans (le_max_right _ _) hm)
  have hS : ∀ i, ∑ l ∈ range (5 * t), e (i + l) ≤ 8 * t + 2 :=
    fun i => window_sum_le hm100 hstep hlo hhi i t
  have hcount := window_count_le (B := 8 * t + 2) hodd hstep hdist hlo hhi hS
  have hweight := windowWords_weight_le (8 * t + 2) (5 * t)
  have hcard : ((windowWords (8 * t + 2) (5 * t)).card : ℝ) ≤ ((8 * t + 2 : ℕ) : ℝ) ^ (5 * t) := by
    exact_mod_cast windowWords_card_le (8 * t + 2) (5 * t)
  have hpow : (3 / 2 : ℝ) ^ (8 * t + 2) * (1 / 2) ^ (5 * t) = 9 / 4 * (6561 / 8192) ^ t := by
    rw [pow_add, pow_mul, pow_mul]
    rw [show (9 / 4 : ℝ) * (6561 / 8192) ^ t = ((3 / 2) ^ 8) ^ t * (3 / 2) ^ 2 * ((1 / 2) ^ 5) ^ t by
      rw [show (6561 / 8192 : ℝ) = (3 / 2) ^ 8 * (1 / 2) ^ 5 by norm_num, mul_pow]
      norm_num
      ring]
  have hx0 : (0 : ℝ) ≤ x 0 := Nat.cast_nonneg _
  have hB : ((8 * t + 2 : ℕ) : ℝ) ^ (5 * t) ≤ δ / 2 * x 0 := by
    have := (div_le_iff₀ hδ).mp hmceil
    linarith
  have hW : 3 / 2 * (x 0 : ℝ) * ∑ w ∈ windowWords (8 * t + 2) (5 * t), (1 / 2 : ℝ) ^ (∑ l, w l)
      ≤ δ / 2 * x 0 := by
    calc 3 / 2 * (x 0 : ℝ) * ∑ w ∈ windowWords (8 * t + 2) (5 * t), (1 / 2 : ℝ) ^ (∑ l, w l)
        ≤ 3 / 2 * (x 0 : ℝ) * ((3 / 2) ^ (8 * t + 2) * (1 / 2) ^ (5 * t)) := by
          gcongr
      _ = 27 / 8 * (6561 / 8192 : ℝ) ^ t * x 0 := by rw [hpow]; ring
      _ ≤ 27 / 8 * (4 * δ / 27) * x 0 := by gcongr
      _ = δ / 2 * x 0 := by ring
  linarith

/-- `Λ < 4` makes `γ₀ = 2 log 2 - log Λ` positive. -/
theorem gamma4_pos {Λ : ℝ} (hΛ1 : 1 ≤ Λ) (hΛ : Λ < 4) : 0 < 2 * Real.log 2 - Real.log Λ := by
  have h1 : Real.log Λ < Real.log 4 := Real.log_lt_log (by linarith) hΛ
  rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow] at h1
  push_cast at h1
  linarith

set_option maxHeartbeats 2000000 in
/-- **Bounded-ratio cycles have bounded minimum, full band** (n-683328858e, conditional on
`LinearFormBound23`). Fix `1 ≤ Λ < 4`. There is `M₀` such that every cycle of odd states `x` of
the accelerated map `x ↦ (3x+1)/2^e` with period `k`, distinct states in a period, minimum `x 0`
and maximum at most `Λ · x 0`, has `x 0 ≤ M₀`. Compared with `cycle_min_bounded` (`Λ^7 < 4096`),
the harmonic bound on `Δ` is replaced by `k = o(x 0)` (`cycle_len_small`). -/
theorem cycle_min_bounded_four (hLF : LinearFormBound23) {Λ : ℝ} (hΛ1 : 1 ≤ Λ)
    (hΛ : Λ < 4) :
    ∃ M₀ : ℕ, ∀ (x e : ℕ → ℕ) (k : ℕ), 0 < k → (∀ n, Odd (x n)) →
      (∀ n, 2 ^ e n * x (n + 1) = 3 * x n + 1) → (∀ n, x (n + k) = x n) →
      (∀ i < k, ∀ j < k, x i = x j → i = j) → (∀ n, x 0 ≤ x n) →
      (∀ n, (x n : ℝ) ≤ Λ * x 0) → x 0 ≤ M₀ := by
  obtain ⟨C, hC, hLFC⟩ := hLF
  obtain ⟨γ₀, hγ₀⟩ : ∃ γ₀ : ℝ, γ₀ = 2 * Real.log 2 - Real.log Λ := ⟨_, rfl⟩
  have hγ₀pos : 0 < γ₀ := hγ₀ ▸ gamma4_pos hΛ1 hΛ
  obtain ⟨m₁, hm₁⟩ := cycle_len_small hγ₀pos
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  obtain ⟨γ, hγ⟩ : ∃ γ : ℝ, γ = min 1 (γ₀ / (2 * Real.log 2)) := ⟨_, rfl⟩
  have hγpos : 0 < γ := hγ ▸ lt_min one_pos (div_pos hγ₀pos (by positivity))
  refine ⟨max (max 1000 m₁) ⌈bandConst C γ⌉₊, ?_⟩
  intro x e k hk hodd hedge hper hinj hmin hmax
  by_contra hbig
  have hbig' := not_le.mp hbig
  have hA1 : 1000 < x 0 := lt_of_le_of_lt ((le_max_left _ _).trans (le_max_left _ _)) hbig'
  have hA2 : m₁ < x 0 := lt_of_le_of_lt ((le_max_right _ _).trans (le_max_left _ _)) hbig'
  have hA3 : ⌈bandConst C γ⌉₊ < x 0 := lt_of_le_of_lt (le_max_right _ _) hbig'
  have hx0R : (1000 : ℝ) ≤ x 0 := by exact_mod_cast hA1.le
  have hx0pos : (0 : ℝ) < x 0 := by linarith
  have hpos : ∀ n, 0 < x n := fun n => (hodd n).pos
  -- the exponents are positive and periodic
  have he1 : ∀ n, 1 ≤ e n := by
    intro n
    by_contra h0
    have h0' : e n = 0 := by omega
    have h := hedge n
    rw [h0', pow_zero, one_mul] at h
    obtain ⟨a, ha⟩ := hodd n
    obtain ⟨b, hb⟩ := hodd (n + 1)
    omega
  have heper : ∀ n, e (n + k) = e n := by
    intro n
    have h1 := hedge (n + k)
    rw [hper n, show n + k + 1 = n + 1 + k by ring, hper (n + 1), ← hedge n] at h1
    exact Nat.pow_right_injective (le_refl 2) (Nat.eq_of_mul_eq_mul_right (hpos (n + 1)) h1)
  -- the cycle product
  obtain ⟨P, hP⟩ : ∃ P : ℝ, ∏ l ∈ range k, (1 + 1 / (3 * (x l : ℝ))) = P := ⟨_, rfl⟩
  have hAP : (2 : ℝ) ^ A e k = 3 ^ k * P := by
    rw [← hP]; exact two_pow_A_period hedge hpos hper
  have hP1 : 1 ≤ P := by
    rw [← hP]; exact Finset.one_le_prod₀ fun l _ => one_le_cycle_factor hpos _
  have hPup : P ≤ (1 + 1 / (3 * (x 0 : ℝ))) ^ k := by
    rw [← hP]
    calc ∏ l ∈ range k, (1 + 1 / (3 * (x l : ℝ)))
        ≤ ∏ _l ∈ range k, (1 + 1 / (3 * (x 0 : ℝ))) := by
          apply Finset.prod_le_prod₀
          · intro l _; positivity
          · intro l _
            have h : (x 0 : ℝ) ≤ x l := by exact_mod_cast hmin l
            have h3 : (3 : ℝ) * x 0 ≤ 3 * x l := by linarith
            have h4 := one_div_le_one_div_of_le (by positivity : (0 : ℝ) < 3 * x 0) h3
            linarith
      _ = (1 + 1 / (3 * (x 0 : ℝ))) ^ k := by rw [prod_const, card_range]
  have hs_ge : (3 : ℝ) ^ k ≤ 2 ^ A e k := by
    rw [hAP]; exact le_mul_of_one_le_right (by positivity) hP1
  have hlog_lo : (k : ℝ) * Real.log 3 ≤ (A e k : ℝ) * Real.log 2 := by
    have h := Real.log_le_log (by positivity) hs_ge
    rwa [Real.log_pow, Real.log_pow] at h
  have hPpos : 0 < P := by linarith
  have hlogP : Real.log P ≤ k * (1 / (3 * (x 0 : ℝ))) := by
    calc Real.log P ≤ Real.log ((1 + 1 / (3 * (x 0 : ℝ))) ^ k) := Real.log_le_log hPpos hPup
      _ = k * Real.log (1 + 1 / (3 * (x 0 : ℝ))) := Real.log_pow _ _
      _ ≤ k * (1 / (3 * (x 0 : ℝ))) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1 + 1 / (3 * (x 0 : ℝ)) by positivity)
          linarith
  have hlog_hi : (A e k : ℝ) * Real.log 2 ≤ k * Real.log 3 + k * (1 / (3 * (x 0 : ℝ))) := by
    have h1 : Real.log ((2 : ℝ) ^ A e k) = k * Real.log 3 + Real.log P := by
      rw [hAP, Real.log_mul (by positivity) hPpos.ne', Real.log_pow]
    rw [Real.log_pow] at h1
    linarith
  -- the slope `s/k` lies in `(3/2, 793/500]`
  have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hb := log_two_three_seven_bounds
  have hl2g := Real.log_two_gt_d9
  have ht : 1 / (3 * (x 0 : ℝ)) ≤ 1 / 3000 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have h793 : 500 * A e k ≤ 793 * k := by
    by_contra hc
    have hc' : (793 : ℝ) * k ≤ 500 * A e k := by exact_mod_cast (not_le.mp hc).le
    have e1 : (793 : ℝ) * k * Real.log 2 ≤ 500 * A e k * Real.log 2 :=
      mul_le_mul_of_nonneg_right hc' hl2.le
    have e2 : (k : ℝ) * (1 / (3 * (x 0 : ℝ))) ≤ k * (1 / 3000) :=
      mul_le_mul_of_nonneg_left ht (by positivity)
    have e3 : (k : ℝ) * (41 * Real.log 3) ≤ k * (65 * Real.log 2) :=
      mul_le_mul_of_nonneg_left hb.2.1.le (by positivity)
    have e4 : (k : ℝ) * 0.6931471803 ≤ k * Real.log 2 :=
      mul_le_mul_of_nonneg_left hl2g.le (by positivity)
    linarith
  have h32 : 3 * k < 2 * A e k := by
    by_contra hc
    have hc' : 2 * A e k ≤ 3 * k := not_lt.mp hc
    have hn : 3 ^ k ≤ 2 ^ A e k := by exact_mod_cast hs_ge
    have h1 : (3 ^ 2) ^ k ≤ (2 ^ 3) ^ k := by
      calc (3 ^ 2) ^ k = (3 ^ k) ^ 2 := by rw [← pow_mul, ← pow_mul, mul_comm]
        _ ≤ (2 ^ A e k) ^ 2 := Nat.pow_le_pow_left hn 2
        _ = 2 ^ (2 * A e k) := by rw [← pow_mul, mul_comm]
        _ ≤ 2 ^ (3 * k) := Nat.pow_le_pow_right (by norm_num) hc'
        _ = (2 ^ 3) ^ k := by rw [pow_mul]
    have h3 : (2 ^ 3) ^ k < (3 ^ 2) ^ k := Nat.pow_lt_pow_left (by norm_num) hk.ne'
    exact absurd h1 (not_le.mpr h3)
  -- reduce `s/k` to lowest terms `p/q`
  have hgpos : 0 < Nat.gcd (A e k) k := Nat.gcd_pos_of_pos_right _ hk
  obtain ⟨g, hg⟩ : ∃ g, Nat.gcd (A e k) k = g := ⟨_, rfl⟩
  have hg0 : 0 < g := hg ▸ hgpos
  obtain ⟨p, hpdef⟩ : ∃ p, A e k / g = p := ⟨_, rfl⟩
  obtain ⟨q, hqdef⟩ : ∃ q, k / g = q := ⟨_, rfl⟩
  have hsp : A e k = p * g := by
    rw [← hpdef, ← hg, Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)]
  have hkq : k = q * g := by
    rw [← hqdef, ← hg, Nat.div_mul_cancel (Nat.gcd_dvd_right _ _)]
  have hcop : Nat.Coprime p q := by
    rw [← hpdef, ← hqdef, ← hg]; exact Nat.coprime_div_gcd_div_gcd hgpos
  have hq0 : 0 < q := by
    rcases Nat.eq_zero_or_pos q with h | h
    · rw [h, zero_mul] at hkq; omega
    · exact h
  have hqk : q ∣ k := ⟨g, hkq⟩
  have hslope : p * k = q * A e k := by
    rw [hsp]; nth_rewrite 1 [hkq]; ring
  have hlo : 3 * q < 2 * p := by
    have h := h32
    rw [hsp] at h
    nth_rewrite 1 [hkq] at h
    rw [← mul_assoc, ← mul_assoc] at h
    exact Nat.lt_of_mul_lt_mul_right h
  have hρ : 500 * p ≤ 793 * q := by
    have h := h793
    rw [hsp] at h
    nth_rewrite 1 [hkq] at h
    rw [← mul_assoc, ← mul_assoc] at h
    exact Nat.le_of_mul_le_mul_right h hg0
  have hhi : p < 2 * q := by omega
  have hqR0 : (0 : ℝ) < q := by exact_mod_cast hq0
  have hpq_log : (q : ℝ) * Real.log 3 ≤ p * Real.log 2 := by
    have hgR : (0 : ℝ) < g := by exact_mod_cast hg0
    have e1 : (k : ℝ) = q * g := by exact_mod_cast hkq
    have e2 : ((A e k : ℕ) : ℝ) = p * g := by exact_mod_cast hsp
    rw [e1, e2] at hlog_lo
    have : ((q : ℝ) * Real.log 3) * g ≤ (p * Real.log 2) * g := by linarith
    exact le_of_mul_le_mul_right this hgR
  have h3 : (3 : ℝ) ≤ (2 : ℝ) ^ ((p : ℝ) / q) := by
    rw [Real.rpow_def_of_pos two_pos]
    calc (3 : ℝ) = Real.exp (Real.log 3) := (Real.exp_log three_pos).symm
      _ ≤ Real.exp (Real.log 2 * (p / q)) := by
          apply Real.exp_le_exp.mpr
          rw [mul_div_assoc', le_div_iff₀ hqR0]; linarith
  -- rotate so that the minimum of `D` sits at `0`
  obtain ⟨i₀, -, hDmin⟩ := exists_D_min hk heper hslope
  obtain ⟨e', he'⟩ : ∃ e' : ℕ → ℕ, e' = fun n => e (n + i₀) := ⟨_, rfl⟩
  obtain ⟨x', hx'⟩ : ∃ x' : ℕ → ℕ, x' = fun n => x (n + i₀) := ⟨_, rfl⟩
  have he'n : ∀ n, e' n = e (n + i₀) := fun n => by rw [he']
  have hx'n : ∀ n, x' n = x (n + i₀) := fun n => by rw [hx']
  have heper' : ∀ n, e' (n + k) = e' n := fun n => by
    rw [he'n, he'n, show n + k + i₀ = n + i₀ + k by ring, heper]
  have hxper' : ∀ n, x' (n + k) = x' n := fun n => by
    rw [hx'n, hx'n, show n + k + i₀ = n + i₀ + k by ring, hper]
  have hedge' : ∀ n, 2 ^ e' n * x' (n + 1) = 3 * x' n + 1 := fun n => by
    rw [he'n, hx'n, hx'n, show n + 1 + i₀ = n + i₀ + 1 by ring]; exact hedge _
  have hpos' : ∀ n, 0 < x' n := fun n => by rw [hx'n]; exact hpos _
  have he1' : ∀ n, 1 ≤ e' n := fun n => by rw [he'n]; exact he1 _
  have hA' : A e' k = A e k := by
    rw [he']
    have h1 := A_shift e i₀ k
    rw [Nat.add_comm k i₀, A_add_period heper i₀] at h1
    omega
  have hslope' : p * k = q * A e' k := by rw [hA']; exact hslope
  have hDshift : ∀ n, D e' p q n = D e p q (n + i₀) - D e p q i₀ := fun n => by
    rw [he']; exact D_shift e p q i₀ n
  have hDnn : ∀ n, 0 ≤ D e' p q n := fun n => by
    rw [hDshift]; linarith [hDmin (n + i₀)]
  obtain ⟨n₁, hn₁, hDmax⟩ := exists_D_max hk heper' hslope'
  obtain ⟨W, hW⟩ : ∃ W : ℤ, D e' p q n₁ = W := ⟨_, rfl⟩
  have hB : BandCycle x' e' p q k W :=
    ⟨hq0, hk, hqk, hcop, hlo, hhi, he1', hpos', hedge', hxper', heper', hslope', hDnn,
      fun n => hW ▸ hDmax n⟩
  -- the band width: `2^(W/q) ≤ Λ ∏ (1 + 1/(3x))`
  have hP' : ∏ l ∈ range k, (1 + 1 / (3 * (x' l : ℝ))) = P := by
    have h1 := two_pow_A_period hedge' hpos' hxper'
    rw [hA', hAP] at h1
    have h3k : (0 : ℝ) < 3 ^ k := by positivity
    exact (mul_left_cancel₀ h3k.ne' h1).symm
  have hD0 : D e' p q 0 = 0 := by simp [D, A]
  have hWb := two_rpow_D_sub_le hq0 hedge' hpos' hxper' h3 0 n₁ hn₁.le
  rw [hP', zero_add, hD0, sub_zero, hW] at hWb
  have hx'n1 : (x 0 : ℝ) ≤ x' n₁ := by rw [hx'n]; exact_mod_cast hmin _
  have hx'0 : (x' 0 : ℝ) ≤ Λ * x 0 := by rw [hx'n]; exact hmax _
  have h2W : (2 : ℝ) ^ ((W : ℝ) / q) ≤ Λ * P := by
    have hpow : 0 ≤ (2 : ℝ) ^ ((W : ℝ) / q) := by positivity
    have h1 : (2 : ℝ) ^ ((W : ℝ) / q) * x 0 ≤ (Λ * P) * x 0 := by
      calc (2 : ℝ) ^ ((W : ℝ) / q) * x 0 ≤ (2 : ℝ) ^ ((W : ℝ) / q) * x' n₁ :=
            mul_le_mul_of_nonneg_left hx'n1 hpow
        _ ≤ x' 0 * P := hWb
        _ ≤ (Λ * x 0) * P := mul_le_mul_of_nonneg_right hx'0 hPpos.le
        _ = (Λ * P) * x 0 := by ring
    exact le_of_mul_le_mul_right h1 hx0pos
  -- the cycle is short: `k ≤ γ₀ x 0`, so `log P ≤ γ₀ / 3`
  have h4 : ∀ n, x n ≤ 4 * x 0 := by
    intro n
    have h1 := hmax n
    have h2 : Λ * (x 0 : ℝ) ≤ 4 * x 0 := by nlinarith
    exact_mod_cast h1.trans h2
  have hkγ : (k : ℝ) ≤ γ₀ * x 0 := hm₁ x e k hk hodd hedge hper hinj hmin h4 hA2.le
  have hlogP3 : Real.log P ≤ γ₀ / 3 := by
    have h1 : (k : ℝ) * (1 / (3 * (x 0 : ℝ))) ≤ γ₀ / 3 := by
      rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
    linarith
  have hWq2 : (W : ℝ) / q * Real.log 2 ≤ 2 * Real.log 2 - 2 / 3 * γ₀ := by
    have h1 := Real.log_le_log (by positivity) h2W
    rw [Real.log_rpow two_pos, Real.log_mul (ne_of_gt (by linarith)) hPpos.ne'] at h1
    rw [hγ₀] at hlogP3 ⊢
    linarith
  have hWqR : (W : ℝ) * Real.log 2 ≤ q * (2 * Real.log 2 - 2 / 3 * γ₀) := by
    have h1 := hWq2
    rw [div_mul_eq_mul_div, div_le_iff₀ hqR0] at h1
    linarith only [h1]
  have hγ1 : γ₀ / (2 * Real.log 2) * q ≤ 2 * q - W := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith [mul_nonneg hγ₀pos.le hqR0.le]
  have hcard : min (q : ℝ) (2 * q - W) ≤ ((adm p q W).card : ℝ) := by
    have h := hB.card_adm
    have h' : ((min (q : ℤ) (2 * q - W) : ℤ) : ℝ) ≤ (((adm p q W).card : ℤ) : ℝ) :=
      Int.cast_le.mpr h
    push_cast at h'
    exact h'
  have hγN : γ * q ≤ (adm p q W).card := by
    refine le_trans (le_min ?_ ?_) hcard
    · rw [hγ]
      calc min 1 (γ₀ / (2 * Real.log 2)) * q ≤ 1 * q :=
            mul_le_mul_of_nonneg_right (min_le_left _ _) hqR0.le
        _ = q := one_mul _
    · rw [hγ]
      exact (mul_le_mul_of_nonneg_right (min_le_right _ _) hqR0.le).trans hγ1
  have hWle : W ≤ 2 * q := by
    have h0 : 0 ≤ γ₀ / (2 * Real.log 2) * q :=
      mul_nonneg (div_nonneg hγ₀pos.le (by positivity)) hqR0.le
    have : (W : ℝ) ≤ 2 * q := by linarith
    exact_mod_cast this
  -- the Diophantine input at `(p, -q)`
  have hLFp : C * (p : ℝ) ^ (-(201 / 100 : ℝ)) ≤ (p : ℝ) * Real.log 2 - q * Real.log 3 := by
    have h := hLFC (p : ℤ) (-(q : ℤ)) (Or.inr (by omega))
    have hmx : max |((p : ℤ) : ℝ)| |((-(q : ℤ) : ℤ) : ℝ)| = p := by
      push_cast
      rw [abs_neg, Nat.abs_cast, Nat.abs_cast]
      exact max_eq_left (by exact_mod_cast (show q ≤ p by omega))
    have hnn : 0 ≤ ((p : ℤ) : ℝ) * Real.log 2 + ((-(q : ℤ) : ℤ) : ℝ) * Real.log 3 := by
      push_cast; linarith
    rw [hmx, abs_of_nonneg hnn] at h
    push_cast at h
    linarith
  -- conclude
  have hfin := hB.x_le_bandConst hC hγpos hLFp hγN hWle hρ 0
  have hx0 : (x 0 : ℝ) ≤ x' 0 := by rw [hx'n]; exact_mod_cast hmin _
  have hceil := Nat.le_ceil (bandConst C γ)
  have hA3R : ((⌈bandConst C γ⌉₊ : ℕ) : ℝ) < x 0 := by exact_mod_cast hA3
  linarith

/-- **`collatzStep` cycles, full band** (conditional on `LinearFormBound23`). For `3 ≤ R < 12`
there is `M₀` such that every positive periodic point `n` of `collatzStep` that is the minimum of
its cycle, with every element of the cycle at most `R n`, satisfies `n ≤ M₀`. For the shortcut map
this is the bound `max ≤ R' min` with `R' = R/2 < 6` of n-683328858e. -/
theorem collatz_cycle_min_bounded_twelve (hLF : LinearFormBound23) {R : ℝ} (hR3 : 3 ≤ R)
    (hR : R < 12) :
    ∃ M₀ : ℕ, ∀ n p : ℕ, 0 < n → 0 < p → collatzStep^[p] n = n →
      (∀ j, n ≤ collatzStep^[j] n) → (∀ j, (collatzStep^[j] n : ℝ) ≤ R * n) → n ≤ M₀ := by
  obtain ⟨M₀, hM⟩ := cycle_min_bounded_four hLF (Λ := R / 3) (by linarith) (by linarith)
  refine ⟨M₀, fun n p hn hp hcyc hmin hmax => ?_⟩
  obtain ⟨x, e, k, hk, hodd, hedge, hper, hinj, hx0, hvis, hvis3⟩ :=
    oddStates_of_cycle hn hp hcyc hmin
  have h := hM x e k hk hodd hedge hper hinj ?_ ?_
  · rwa [hx0] at h
  · intro i
    obtain ⟨t, ht⟩ := hvis i
    rw [hx0, ← ht]
    exact hmin t
  · intro i
    obtain ⟨t, ht⟩ := hvis3 i
    have h1 := hmax t
    rw [ht] at h1
    push_cast at h1
    rw [hx0]
    linarith

end CollatzConjecture.CycleBand

#print axioms CollatzConjecture.CycleBand.window_one_le_e
#print axioms CollatzConjecture.CycleBand.window_class_dvd
#print axioms CollatzConjecture.CycleBand.window_step_le
#print axioms CollatzConjecture.CycleBand.window_tele
#print axioms CollatzConjecture.CycleBand.window_sum_le
#print axioms CollatzConjecture.CycleBand.window_card_le_of_congr
#print axioms CollatzConjecture.CycleBand.windowWords_card_le
#print axioms CollatzConjecture.CycleBand.window_geom_third_le
#print axioms CollatzConjecture.CycleBand.windowWords_weight_le
#print axioms CollatzConjecture.CycleBand.window_count_le
#print axioms CollatzConjecture.CycleBand.cycle_len_small
#print axioms CollatzConjecture.CycleBand.gamma4_pos
#print axioms CollatzConjecture.CycleBand.cycle_min_bounded_four
#print axioms CollatzConjecture.CycleBand.collatz_cycle_min_bounded_twelve
