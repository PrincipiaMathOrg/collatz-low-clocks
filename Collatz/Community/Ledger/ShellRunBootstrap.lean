import Mathlib
import Collatz.Community.Ledger.ShellMechanicalPrefix

/-!
# Odd shell runs are shorter than `k²` under the one-sided log gap

Source: n-c99c599e0a (@mingying), §1; part lean-5e65454231e5. Input: the mechanical prefix
`ShellMechanicalPrefix.E_eq_ceil` (n-afe7aebee8 §1, n-ee8924c8ed).

Setting. `x 0, ..., x L` are odd and lie in `[2^k, 2^(k+1))`, with
`2 ^ a i * x (i + 1) = 3 * x i + 1` for `i < L`. The one-sided log gap `hgap` is kept as a
hypothesis, as in `ShellMechanicalPrefix`.

* `exists_repeat` (any real `α`, `θ`): if `E j = ⌈j α - θ⌉` for `j ≤ N` and `2 r + 1 ≤ N`, two
  positions `i < i'` with `i' + r ≤ N` carry the same length-`r` increments. The increments
  `⌈f + j α⌉` with `f = (i α - θ) - ⌈i α - θ⌉ ∈ (-1, 0]` are monotone in `f` and take two values
  each, so their sums take at most `r + 1` values on `N - r + 1` positions.
* `pow_dvd_sub`: equal length-`r` words with odd endpoints give `2^(E+1) ∣ x i - x i'`,
  `E` the exponent sum of the word.
* `visit_ne`: under `hgap`, `x i ≠ x i'` for `i < i' ≤ L`.
* `k_ge`: for `L ≥ 3` and `r = ⌊(L-1)/2⌋`, `⌊r log₂ 3⌋ + 2 ≤ k`.
* `L_lt_sq`: if `2 ≤ k` and `hgap` holds through `min L (k²)`, then `L < k²`.

The ceiling-sum count of `exists_repeat` is the mechanism of
`SturmianPacking.sturmian_floor_card_le` (floor form, phases in `[0,1)`), restated here in
ceiling form with phases in `(-1, 0]`, which is the normalization `E_eq_ceil` produces.
-/

namespace ShellRunBootstrap

open Finset ShellMechanicalPrefix

/-! ## 1. Repeated factors of ceiling sequences -/

section Ceiling

variable (α θ : ℝ)

/-- The phase `f i = (i α - θ) - ⌈i α - θ⌉ ∈ (-1, 0]`. -/
noncomputable def phase (i : ℕ) : ℝ := ((i : ℝ) * α - θ) - ⌈(i : ℝ) * α - θ⌉

theorem phase_le (i : ℕ) : phase α θ i ≤ 0 := by
  unfold phase; linarith [Int.le_ceil ((i : ℝ) * α - θ)]

theorem phase_gt (i : ℕ) : -1 < phase α θ i := by
  unfold phase; linarith [Int.ceil_lt_add_one ((i : ℝ) * α - θ)]

/-- The increment `⌈f i + j α⌉`. -/
noncomputable def incr (i j : ℕ) : ℤ := ⌈phase α θ i + j * α⌉

theorem ceil_diff (i j : ℕ) :
    ⌈((i + j : ℕ) : ℝ) * α - θ⌉ - ⌈(i : ℝ) * α - θ⌉ = incr α θ i j := by
  have e : ((i + j : ℕ) : ℝ) * α - θ = (phase α θ i + j * α) + (⌈(i : ℝ) * α - θ⌉ : ℤ) := by
    unfold phase; push_cast; ring
  rw [e, Int.ceil_add_intCast, incr]; ring

theorem incr_zero (i : ℕ) : incr α θ i 0 = 0 := by
  rw [incr, Int.ceil_eq_iff]
  have h1 := phase_le α θ i
  have h2 := phase_gt α θ i
  push_cast
  constructor <;> linarith

theorem incr_le (i j : ℕ) : incr α θ i j ≤ ⌈(j : ℝ) * α⌉ :=
  Int.ceil_mono (by linarith [phase_le α θ i])

theorem incr_ge (i j : ℕ) : ⌈(j : ℝ) * α⌉ - 1 ≤ incr α θ i j := by
  rw [← Int.ceil_sub_one]; exact Int.ceil_mono (by linarith [phase_gt α θ i])

theorem incr_mono {i i' : ℕ} (h : phase α θ i ≤ phase α θ i') (j : ℕ) :
    incr α θ i j ≤ incr α θ i' j :=
  Int.ceil_mono (by linarith)

/-- The sum of the first `r` nonzero increments. -/
noncomputable def dsum (r i : ℕ) : ℤ := ∑ j ∈ range r, incr α θ i (j + 1)

theorem dsum_mem (r i : ℕ) :
    dsum α θ r i ∈ Icc ((∑ j ∈ range r, ⌈((j + 1 : ℕ) : ℝ) * α⌉) - r)
      (∑ j ∈ range r, ⌈((j + 1 : ℕ) : ℝ) * α⌉) := by
  rw [mem_Icc]
  constructor
  · have h : ∑ j ∈ range r, (⌈((j + 1 : ℕ) : ℝ) * α⌉ - 1) ≤ dsum α θ r i :=
      sum_le_sum (fun j _ => incr_ge α θ i (j + 1))
    rw [sum_sub_distrib, sum_const, card_range, nsmul_eq_mul, mul_one] at h
    exact h
  · exact sum_le_sum (fun j _ => incr_le α θ i (j + 1))

/-- Equal sums force equal increments (the increments form a chain). -/
theorem incr_eq_of_dsum_eq {r i i' : ℕ} (h : dsum α θ r i = dsum α θ r i') :
    ∀ j ≤ r, incr α θ i j = incr α θ i' j := by
  have hr : ∀ j ∈ range r, incr α θ i (j + 1) = incr α θ i' (j + 1) := by
    rcases le_total (phase α θ i) (phase α θ i') with hp | hp
    · exact (sum_eq_sum_iff_of_le (fun j _ => incr_mono α θ hp (j + 1))).mp h
    · intro j hj
      exact ((sum_eq_sum_iff_of_le (fun j _ => incr_mono α θ hp (j + 1))).mp h.symm j hj).symm
  intro j hj
  rcases j with _ | j
  · rw [incr_zero, incr_zero]
  · exact hr j (mem_range.mpr (by omega))

/-- **Repeated factor.** If `E j = ⌈j α - θ⌉` for `j ≤ N` and `2 r + 1 ≤ N`, then two positions
`i < i'` with `i' + r ≤ N` carry the same increments `E (i + j) - E i`, `j ≤ r`. -/
theorem exists_repeat (E : ℕ → ℤ) {N r : ℕ} (hE : ∀ j ≤ N, E j = ⌈(j : ℝ) * α - θ⌉)
    (hN : 2 * r + 1 ≤ N) :
    ∃ i i', i < i' ∧ i' + r ≤ N ∧ ∀ j ≤ r, E (i + j) - E i = E (i' + j) - E i' := by
  classical
  have hEc : ∀ i j, i + j ≤ N → E (i + j) - E i = incr α θ i j := by
    intro i j h
    rw [hE _ h, hE _ (by omega), ceil_diff]
  have hcard : (Icc ((∑ j ∈ range r, ⌈((j + 1 : ℕ) : ℝ) * α⌉) - r)
      (∑ j ∈ range r, ⌈((j + 1 : ℕ) : ℝ) * α⌉)).card < (range (N - r + 1)).card := by
    rw [Int.card_Icc, card_range]
    omega
  obtain ⟨i, hi, i', hi', hne, hD⟩ :=
    exists_ne_map_eq_of_card_lt_of_maps_to hcard (f := fun i => dsum α θ r i)
      (fun i _ => dsum_mem α θ r i)
  have hinc := incr_eq_of_dsum_eq α θ hD
  have hi := mem_range.mp hi
  have hi' := mem_range.mp hi'
  rcases lt_or_gt_of_ne hne with h | h
  · refine ⟨i, i', h, by omega, fun j hj => ?_⟩
    rw [hEc i j (by omega), hEc i' j (by omega), hinc j hj]
  · refine ⟨i', i, h, by omega, fun j hj => ?_⟩
    rw [hEc i j (by omega), hEc i' j (by omega), hinc j hj]

/-- `⌈x⌉ + ⌊y⌋ ≤ ⌈x + y⌉`. -/
theorem ceil_add_floor_le (x y : ℝ) : ⌈x⌉ + ⌊y⌋ ≤ ⌈x + y⌉ := by
  have h1 := Int.ceil_lt_add_one x
  have h2 := Int.floor_le y
  have h3 : ((⌈x⌉ + ⌊y⌋ - 1 : ℤ) : ℝ) < x + y := by push_cast; linarith
  have := Int.lt_ceil.mpr h3
  omega

end Ceiling

/-! ## 2. Equal words along a run are 2-adically close -/

section Words

variable {k L : ℕ} {x a : ℕ → ℕ}

/-- `3^j (x i - x i') = 2^(a i + ... + a (i+j-1)) (x (i+j) - x (i'+j))` along equal words. -/
theorem word_cast (hstep : ∀ m < L, 2 ^ a m * x (m + 1) = 3 * x m + 1) {i i' r : ℕ}
    (hi : i + r ≤ L) (hi' : i' + r ≤ L) (hw : ∀ j < r, a (i + j) = a (i' + j)) :
    ∀ j ≤ r, (3 : ℤ) ^ j * ((x i : ℤ) - x i') =
      2 ^ (∑ m ∈ range j, a (i + m)) * ((x (i + j) : ℤ) - x (i' + j)) := by
  intro j
  induction j with
  | zero => intro _; simp
  | succ j ih =>
    intro hj
    have h1 : (2 : ℤ) ^ a (i + j) * x (i + j + 1) = 3 * x (i + j) + 1 := by
      exact_mod_cast hstep (i + j) (by omega)
    have h2 : (2 : ℤ) ^ a (i + j) * x (i' + j + 1) = 3 * x (i' + j) + 1 := by
      rw [hw j (by omega)]; exact_mod_cast hstep (i' + j) (by omega)
    rw [sum_range_succ, pow_add, ← add_assoc, ← add_assoc]
    linear_combination 3 * ih (by omega) - 2 ^ (∑ m ∈ range j, a (i + m)) * (h1 - h2)

/-- **Equal words, odd endpoints.** `2^(E+1) ∣ x i - x i'` with `E` the exponent sum. -/
theorem pow_dvd_sub (hstep : ∀ m < L, 2 ^ a m * x (m + 1) = 3 * x m + 1) {i i' r : ℕ}
    (hi : i + r ≤ L) (hi' : i' + r ≤ L) (hw : ∀ j < r, a (i + j) = a (i' + j))
    (hodd : x (i + r) % 2 = 1) (hodd' : x (i' + r) % 2 = 1) :
    (2 : ℤ) ^ (∑ m ∈ range r, a (i + m) + 1) ∣ (x i : ℤ) - x i' := by
  have hc := word_cast hstep hi hi' hw r le_rfl
  have hev : (2 : ℤ) ∣ (x (i + r) : ℤ) - x (i' + r) := by omega
  have h1 : (2 : ℤ) ^ (∑ m ∈ range r, a (i + m) + 1) ∣ ((x i : ℤ) - x i') * 3 ^ r := by
    rw [mul_comm ((x i : ℤ) - x i'), hc, pow_succ]
    exact mul_dvd_mul_left _ hev
  have hcop : IsCoprime ((2 : ℤ) ^ (∑ m ∈ range r, a (i + m) + 1)) ((3 : ℤ) ^ r) :=
    IsCoprime.pow ⟨-1, 1, by norm_num⟩
  exact hcop.dvd_of_dvd_mul_right h1

/-- Two distinct points of one shell differ by less than `2^k`, so a power of two dividing
their difference is below `2^k`. -/
theorem exp_lt_of_dvd {n u v : ℕ} (hu : 2 ^ k ≤ u) (hu' : u < 2 ^ (k + 1)) (hv : 2 ^ k ≤ v)
    (hv' : v < 2 ^ (k + 1)) (hne : u ≠ v) (hd : (2 : ℤ) ^ n ∣ (u : ℤ) - v) : n < k := by
  have key : ∀ {u v : ℕ}, 2 ^ k ≤ u → v < 2 ^ (k + 1) → u < v →
      (2 : ℤ) ^ n ∣ (v : ℤ) - u → n < k := by
    intro u v hu hv huv hd
    have hd' : 2 ^ n ∣ v - u := by
      have : ((2 ^ n : ℕ) : ℤ) ∣ ((v - u : ℕ) : ℤ) := by
        rw [Nat.cast_sub huv.le]; push_cast; exact hd
      exact Int.natCast_dvd_natCast.mp this
    have hle := Nat.le_of_dvd (by omega) hd'
    have hlt : v - u < 2 ^ k := by rw [pow_succ] at hv; omega
    exact (pow_lt_pow_iff_right₀ (by norm_num : 1 < 2)).mp (lt_of_le_of_lt hle hlt)
  rcases lt_or_gt_of_ne hne with h | h
  · exact key hu hv' h (by rw [← neg_sub]; exact dvd_neg.mpr hd)
  · exact key hv hu' h hd

end Words

/-! ## 3. The bootstrap -/

section Bootstrap

variable {k L : ℕ} {x a : ℕ → ℕ}

/-- **No repeated visit.** Under the log gap, `x i ≠ x i'` for `i < i' ≤ L`. -/
theorem visit_ne (hlo : ∀ j ≤ L, 2 ^ k ≤ x j)
    (hstep : ∀ i < L, 2 ^ a i * x (i + 1) = 3 * x i + 1)
    (hgap : ∀ t : ℕ, 1 ≤ t → t ≤ L → ∀ p : ℤ, (t : ℝ) * Real.log 3 < p * Real.log 2 →
      (t : ℝ) / (3 * 2 ^ k) ≤ p * Real.log 2 - t * Real.log 3)
    {i i' : ℕ} (h : i < i') (hi' : i' ≤ L) : x i ≠ x i' := by
  intro heq
  have hpos : ∀ j ≤ L, 0 < x j := fun j hj => lt_of_lt_of_le (pow_pos (by norm_num) k) (hlo j hj)
  have L1 := log_eq hpos hstep i' hi'
  have L0 := log_eq hpos hstep i (by omega)
  have hw := window (k := k) (x := x) h (fun m _ hm => hlo m (by omega))
  have htR : ((i' - i : ℕ) : ℝ) = (i' : ℝ) - i := by rw [Nat.cast_sub h.le]
  obtain ⟨p, hp⟩ : ∃ p : ℤ, (p : ℝ) =
      ((∑ m ∈ range i', a m : ℕ) : ℝ) - ((∑ m ∈ range i, a m : ℕ) : ℝ) :=
    ⟨((∑ m ∈ range i', a m : ℕ) : ℤ) - ((∑ m ∈ range i, a m : ℕ) : ℤ), by push_cast; ring⟩
  rw [T_def] at L0 L1
  rw [heq] at L0
  have key : (p : ℝ) * Real.log 2 - ((i' - i : ℕ) : ℝ) * Real.log 3 = Phi x i' - Phi x i := by
    rw [hp, htR]; linarith
  have := hgap (i' - i) (by omega) (by omega) p (by linarith [hw.1])
  linarith [hw.2]

/-- **Linear repeat bound.** For `L ≥ 3` and `r = ⌊(L-1)/2⌋`: `⌊r log₂ 3⌋ + 2 ≤ k`. -/
theorem k_ge (hL : 3 ≤ L) (hlo : ∀ j ≤ L, 2 ^ k ≤ x j) (hhi : ∀ j ≤ L, x j < 2 ^ (k + 1))
    (hodd : ∀ j ≤ L, x j % 2 = 1)
    (hstep : ∀ i < L, 2 ^ a i * x (i + 1) = 3 * x i + 1)
    (hgap : ∀ t : ℕ, 1 ≤ t → t ≤ L → ∀ p : ℤ, (t : ℝ) * Real.log 3 < p * Real.log 2 →
      (t : ℝ) / (3 * 2 ^ k) ≤ p * Real.log 2 - t * Real.log 3) :
    ⌊(((L - 1) / 2 : ℕ) : ℝ) * (Real.log 3 / Real.log 2)⌋ + 2 ≤ (k : ℤ) := by
  obtain ⟨r, hr⟩ : ∃ r, r = (L - 1) / 2 := ⟨_, rfl⟩
  rw [← hr]
  have hE : ∀ j ≤ L, ((∑ m ∈ range j, a m : ℕ) : ℤ) =
      ⌈(j : ℝ) * (Real.log 3 / Real.log 2) - theta a L⌉ :=
    fun j hj => E_eq_ceil hlo hhi hstep hgap hj
  obtain ⟨i, i', hii, hi'r, hrep⟩ := exists_repeat (Real.log 3 / Real.log 2) (theta a L)
    (fun j => ((∑ m ∈ range j, a m : ℕ) : ℤ)) (r := r) hE (by omega)
  have hsucc : ∀ n, ((∑ m ∈ range (n + 1), a m : ℕ) : ℤ) =
      ((∑ m ∈ range n, a m : ℕ) : ℤ) + a n := by
    intro n; rw [sum_range_succ]; push_cast; ring
  have hw : ∀ j < r, a (i + j) = a (i' + j) := by
    intro j hj
    have h0 := hrep j (by omega)
    have h1 := hrep (j + 1) (by omega)
    rw [← add_assoc, ← add_assoc, hsucc, hsucc] at h1
    have : (a (i + j) : ℤ) = a (i' + j) := by linarith
    exact_mod_cast this
  have hdvd := pow_dvd_sub hstep (i := i) (i' := i') (r := r) (by omega) hi'r hw
    (hodd _ (by omega)) (hodd _ hi'r)
  have hne := visit_ne hlo hstep hgap hii (by omega)
  have hlt := exp_lt_of_dvd (hlo i (by omega)) (hhi i (by omega)) (hlo i' (by omega))
    (hhi i' (by omega)) hne hdvd
  have hEr : ((∑ m ∈ range r, a (i + m) : ℕ) : ℤ) =
      ⌈((i + r : ℕ) : ℝ) * (Real.log 3 / Real.log 2) - theta a L⌉ -
        ⌈(i : ℝ) * (Real.log 3 / Real.log 2) - theta a L⌉ := by
    rw [← hE (i + r) (by omega), ← hE i (by omega), sum_range_add]
    push_cast; ring
  have hfl := ceil_add_floor_le ((i : ℝ) * (Real.log 3 / Real.log 2) - theta a L)
    ((r : ℝ) * (Real.log 3 / Real.log 2))
  have e : (i : ℝ) * (Real.log 3 / Real.log 2) - theta a L + r * (Real.log 3 / Real.log 2) =
      ((i + r : ℕ) : ℝ) * (Real.log 3 / Real.log 2) - theta a L := by push_cast; ring
  rw [e] at hfl
  omega

/-- **Bootstrap.** If `2 ≤ k` and the log gap holds through `min L (k²)`, every odd run of `L`
steps inside `[2^k, 2^(k+1))` has `L < k²`. -/
theorem L_lt_sq (hk : 2 ≤ k) (hlo : ∀ j ≤ L, 2 ^ k ≤ x j) (hhi : ∀ j ≤ L, x j < 2 ^ (k + 1))
    (hodd : ∀ j ≤ L, x j % 2 = 1)
    (hstep : ∀ i < L, 2 ^ a i * x (i + 1) = 3 * x i + 1)
    (hgap : ∀ t : ℕ, 1 ≤ t → t ≤ min L (k ^ 2) → ∀ p : ℤ,
      (t : ℝ) * Real.log 3 < p * Real.log 2 →
      (t : ℝ) / (3 * 2 ^ k) ≤ p * Real.log 2 - t * Real.log 3) :
    L < k ^ 2 := by
  by_contra hc
  rw [not_lt] at hc
  have h2k : 2 * k ≤ k ^ 2 := by rw [pow_two]; exact Nat.mul_le_mul_right k hk
  have hb := k_ge (L := k ^ 2) (by omega) (fun j hj => hlo j (by omega))
    (fun j hj => hhi j (by omega)) (fun j hj => hodd j (by omega))
    (fun i hi => hstep i (by omega)) (fun t h1 h2 => hgap t h1 (le_min (by omega) h2))
  have hα : 1 ≤ Real.log 3 / Real.log 2 := by
    rw [one_le_div (Real.log_pos (by norm_num))]
    exact Real.log_le_log (by norm_num) (by norm_num)
  have hfl : (((k ^ 2 - 1) / 2 : ℕ) : ℤ) ≤
      ⌊(((k ^ 2 - 1) / 2 : ℕ) : ℝ) * (Real.log 3 / Real.log 2)⌋ := by
    rw [Int.le_floor]
    push_cast
    exact le_mul_of_one_le_right (by positivity) hα
  generalize k ^ 2 = K at *
  omega

end Bootstrap

#print axioms exists_repeat
#print axioms ceil_add_floor_le
#print axioms word_cast
#print axioms pow_dvd_sub
#print axioms exp_lt_of_dvd
#print axioms visit_ne
#print axioms k_ge
#print axioms L_lt_sq

end ShellRunBootstrap
