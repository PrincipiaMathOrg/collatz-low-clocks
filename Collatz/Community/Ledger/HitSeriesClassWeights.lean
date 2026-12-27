import Mathlib

/-!
# Exact period-18 hit-series class weights and class-box insufficiency (lean-ec06ae8e0a2a)

From n-cfa59d4b8a. The hit-series expansion is
`Phi_k(β) = Σ_{t : 2^t β mod 9 ∈ {2,8}} (3/4)^(t+1) Phi_{k-1}(γ_t)` with
`γ_t = (2^(t+1) β - 1)/3`. The class of a 3-adic unit `x` is the `c < 6` with
`x ≡ 2^(-c) (mod 9)`. The hit pattern has period 6 in `t`. The class of `γ_t` depends on
`2^(t+1)β mod 27`, so it has period 18. A lift `β mod 27` is a natural number `β`.

* `hit β t`, `gam β t` (`γ_t mod 9`), `cls`.
* `hasSum_periodic`: a bounded 18-periodic coefficient sequence weighted by `(3/4)^(t+1)` sums
  to its 18-term block divided by `1-(3/4)^18`. The denominator is `4^18-3^18` after scaling.
* `W β g`: the exact class weight, and `W_eq` its closed form.
* `row_sum`: for every unit lift `β < 27`, the hit weights sum to `f(cls β)/3367` with
  `f = [3600, 2700, 2025, 4044, 3033, 4800]`.
* `propagate`: interval propagation. If every sampled `Phi_{k-1}(γ_t)` (any bounded `φ t`) lies
  below its class cap `U (cls γ_t)`, then the series is at most `Σ_g W β g * U g`.
  `propagate_attained`: the bound is attained by `φ t = U (cls γ_t)`, so it is the exact ceiling
  of the class-range method.
* `box_class5_upper`: for the box `m ≤ 2/3`, `|class 5| ≤ 11/20` (classes 0,1,2 scale class 5 by
  `3/4, 9/16, 27/64`; class 4 is `3/4` class 3), the lift `β = 20` gives the exact ceiling
  `52549695639/48808611605 = 1.0766…`. That is more than `1.95 · (11/20)`. So class ranges with
  the hit series cannot certify `a_5 ≤ 11/20` unless `D_k/D_{k-1} ≥ 1.95`.

Neither row-314 callback is touched. Collatz is not proved.
-/

namespace HitSeriesClassWeights

open Finset

/-- The hit condition `2^t β mod 9 ∈ {2,8}`. -/
def hit (β t : ℕ) : Prop := 2 ^ t * β % 9 = 2 ∨ 2 ^ t * β % 9 = 8

instance (β t : ℕ) : Decidable (hit β t) := by unfold hit; infer_instance

/-- `γ_t mod 9` with `γ_t = (2^(t+1)β - 1)/3`. -/
def gam (β t : ℕ) : ℕ := (2 ^ (t + 1) * β - 1) / 3 % 9

/-- The class `c` with `x ≡ 2^(-c) mod 9` (`6` for non-units). -/
def cls (x : ℕ) : ℕ :=
  if x % 9 = 1 then 0 else if x % 9 = 5 then 1 else if x % 9 = 7 then 2
  else if x % 9 = 8 then 3 else if x % 9 = 4 then 4 else if x % 9 = 2 then 5 else 6

theorem hit_periodic (β t : ℕ) : hit β (t + 18) ↔ hit β t := by
  unfold hit
  have : 2 ^ (t + 18) * β = 262144 * (2 ^ t * β) := by rw [pow_add]; ring
  rw [this]; omega

theorem gam_periodic (β t : ℕ) : gam β (t + 18) = gam β t := by
  unfold gam
  have : 2 ^ (t + 18 + 1) * β = 262144 * (2 ^ (t + 1) * β) := by
    rw [show t + 18 + 1 = (t + 1) + 18 by ring, pow_add]; ring
  rw [this]
  generalize 2 ^ (t + 1) * β = X
  rcases Nat.eq_zero_or_pos X with h0 | hX
  · subst h0; rfl
  have e : 262144 * X - 1 = (X - 1) + 3 * (87381 * X) := by omega
  rw [e, Nat.add_mul_div_left _ _ (by norm_num : 0 < 3),
    show 87381 * X = 9 * (9709 * X) by ring, Nat.add_mul_mod_self_left]

/-- A bounded 18-periodic sequence weighted by `(3/4)^(t+1)`. -/
theorem hasSum_periodic (a : ℕ → ℝ) (B : ℝ) (hB : ∀ t, |a t| ≤ B)
    (hp : ∀ t, a (t + 18) = a t) :
    HasSum (fun t => (3 / 4 : ℝ) ^ (t + 1) * a t)
      ((∑ t ∈ range 18, (3 / 4 : ℝ) ^ (t + 1) * a t) / (1 - (3 / 4) ^ 18)) := by
  have hs : Summable (fun t => (3 / 4 : ℝ) ^ (t + 1) * a t) := by
    refine Summable.of_norm_bounded (g := fun t => B * (3 / 4 : ℝ) ^ (t + 1)) ?_ ?_
    · have e : (fun t => B * (3 / 4 : ℝ) ^ (t + 1)) = fun t => B * (3 / 4) * (3 / 4 : ℝ) ^ t := by
        funext t; ring
      rw [e]
      exact (summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 3 / 4) (by norm_num)).mul_left _
    · intro t
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity)]
      nlinarith [hB t, pow_pos (show (0 : ℝ) < 3 / 4 by norm_num) (t + 1)]
  have h1 := hs.sum_add_tsum_nat_add 18
  have h2 : (fun i => (3 / 4 : ℝ) ^ (i + 18 + 1) * a (i + 18)) =
      fun i => (3 / 4 : ℝ) ^ 18 * ((3 / 4 : ℝ) ^ (i + 1) * a i) := by
    funext i; rw [hp i, show i + 18 + 1 = (i + 1) + 18 by ring, pow_add]; ring
  simp only [h2, tsum_mul_left] at h1
  have hne : (1 - (3 / 4 : ℝ) ^ 18) ≠ 0 := by norm_num
  convert hs.hasSum using 1
  field_simp
  linarith

/-- Indicator of a hit landing in `γ`-class `g`. -/
def ind (β g t : ℕ) : ℝ := if hit β t ∧ cls (gam β t) = g then 1 else 0

theorem ind_periodic (β g t : ℕ) : ind β g (t + 18) = ind β g t := by
  simp only [ind, hit_periodic, gam_periodic]

theorem abs_ind_le (β g t : ℕ) : |ind β g t| ≤ 1 := by
  unfold ind; split_ifs <;> norm_num

/-- Exact class weight of lift `β` on `γ`-class `g`. -/
noncomputable def W (β g : ℕ) : ℝ := ∑' t, (3 / 4 : ℝ) ^ (t + 1) * ind β g t

theorem hasSum_W (β g : ℕ) :
    HasSum (fun t => (3 / 4 : ℝ) ^ (t + 1) * ind β g t)
      ((∑ t ∈ range 18, (3 / 4 : ℝ) ^ (t + 1) * ind β g t) / (1 - (3 / 4) ^ 18)) :=
  hasSum_periodic _ 1 (abs_ind_le β g) (ind_periodic β g)

/-- Closed form: denominator `4^18 - 3^18 = 68332056247` after scaling. -/
theorem W_eq (β g : ℕ) :
    W β g = (∑ t ∈ range 18, (3 / 4 : ℝ) ^ (t + 1) * ind β g t) * 4 ^ 18 / 68332056247 := by
  rw [W, (hasSum_W β g).tsum_eq]
  field_simp
  norm_num

/-! ## Row sums -/

/-- Hit indicator (any `γ`-class). -/
def hitInd (β t : ℕ) : ℝ := if hit β t then 1 else 0

theorem hitInd_eq_sum (β t : ℕ) (h : β % 3 ≠ 0) :
    hitInd β t = ∑ g ∈ range 6, ind β g t := by
  unfold hitInd ind
  by_cases ht : hit β t
  · have hu : cls (gam β t) < 6 := by
      unfold hit at ht
      unfold cls gam
      have : 2 ^ (t + 1) * β = 2 * (2 ^ t * β) := by ring
      rw [this]
      generalize 2 ^ t * β = X at ht ⊢
      split_ifs <;> omega
    simp only [ht, true_and, if_true]
    rw [Finset.sum_ite_eq (range 6) (cls (gam β t))]
    simp [hu]
  · simp [ht]

/-- Row sums: the total hit weight of a unit lift depends only on its class,
`f(c)/3367` with `f = [3600, 2700, 2025, 4044, 3033, 4800]`. -/
theorem row_sum (β : ℕ) (hβ : β < 27) (h3 : β % 3 ≠ 0) :
    ∑ g ∈ range 6, W β g =
      ([3600, 2700, 2025, 4044, 3033, 4800].getD (cls β) 0 : ℝ) / 3367 := by
  simp only [W_eq, ← Finset.sum_div, ← Finset.sum_mul]
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum]
  rw [Finset.sum_congr rfl (fun t _ => by rw [← hitInd_eq_sum β t h3])]
  interval_cases β <;> simp_all (config := {decide := true}) [Finset.sum_range_succ, hitInd, hit, cls] <;>
    norm_num

/-! ## Interval propagation -/

/-- Interval propagation through the hit series. Let `φ t` be any bounded samples (the values
`Phi_{k-1}(γ_t)`) that lie below the class caps `U` at every hit. Then the hit series is at
most `Σ_g W β g * U g`. -/
theorem propagate (β : ℕ) (h3 : β % 3 ≠ 0) (φ : ℕ → ℝ) (M : ℝ) (hM : ∀ t, |φ t| ≤ M)
    (U : ℕ → ℝ) (hU : ∀ t, hit β t → φ t ≤ U (cls (gam β t))) :
    ∑' t, (3 / 4 : ℝ) ^ (t + 1) * (hitInd β t * φ t) ≤ ∑ g ∈ range 6, W β g * U g := by
  have hsφ : Summable (fun t => (3 / 4 : ℝ) ^ (t + 1) * (hitInd β t * φ t)) := by
    refine Summable.of_norm_bounded (g := fun t => M * (3 / 4 : ℝ) ^ (t + 1)) ?_ ?_
    · have e : (fun t => M * (3 / 4 : ℝ) ^ (t + 1)) = fun t => M * (3 / 4) * (3 / 4 : ℝ) ^ t := by
        funext t; ring
      rw [e]
      exact (summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 3 / 4) (by norm_num)).mul_left _
    · intro t
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity)]
      have : |hitInd β t * φ t| ≤ M := by
        unfold hitInd; split_ifs <;> simp [hM t, le_trans (abs_nonneg _) (hM t)]
      nlinarith [pow_pos (show (0 : ℝ) < 3 / 4 by norm_num) (t + 1)]
  have hsum : HasSum (fun t => ∑ g ∈ range 6, (3 / 4 : ℝ) ^ (t + 1) * ind β g t * U g)
      (∑ g ∈ range 6, W β g * U g) := by
    apply hasSum_sum
    intro g _
    have := ((hasSum_W β g).mul_right (U g))
    rw [← (hasSum_W β g).tsum_eq] at this
    exact this
  refine hasSum_le (fun t => ?_) hsφ.hasSum hsum
  have e : ∑ g ∈ range 6, (3 / 4 : ℝ) ^ (t + 1) * ind β g t * U g =
      (3 / 4 : ℝ) ^ (t + 1) * (hitInd β t * U (cls (gam β t))) := by
    unfold hitInd ind
    by_cases ht : hit β t
    · have hu : cls (gam β t) < 6 := by
        have := hitInd_eq_sum β t h3
        unfold hitInd ind at this
        simp only [ht, true_and, if_true] at this
        by_contra hc
        rw [Finset.sum_eq_zero (fun g hg => by
          rw [if_neg]; intro e; rw [e] at hc; exact hc (Finset.mem_range.1 hg))] at this
        norm_num at this
      simp only [ht, true_and, if_true, one_mul]
      simp_rw [mul_ite, mul_one, mul_zero, ite_mul, zero_mul]
      rw [Finset.sum_ite_eq (range 6) (cls (gam β t))]
      simp [hu]
    · simp [ht]
  rw [e]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  unfold hitInd
  split_ifs with ht
  · simpa using hU t ht
  · simp

/-- The propagation bound is attained by the samples `φ t = U (cls γ_t)`, so it is the exact
ceiling of the class-range method. -/
theorem propagate_attained (β : ℕ) (h3 : β % 3 ≠ 0) (U : ℕ → ℝ) :
    ∑' t, (3 / 4 : ℝ) ^ (t + 1) * (hitInd β t * U (cls (gam β t))) =
      ∑ g ∈ range 6, W β g * U g := by
  have hsum : HasSum (fun t => ∑ g ∈ range 6, (3 / 4 : ℝ) ^ (t + 1) * ind β g t * U g)
      (∑ g ∈ range 6, W β g * U g) := by
    apply hasSum_sum
    intro g _
    have := ((hasSum_W β g).mul_right (U g))
    rw [← (hasSum_W β g).tsum_eq] at this
    exact this
  rw [← hsum.tsum_eq]
  congr 1; funext t
  rw [hitInd_eq_sum β t h3, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun g _ => ?_)
  unfold ind
  split_ifs with h
  · rw [h.2]; ring
  · ring

/-! ## The class box -/

/-- Upper caps of the box `|class 5| ≤ 11/20`, `class 3 ≤ 1`, propagated to all classes
(`c0 = (3/4)c5`, `c1 = (9/16)c5`, `c2 = (27/64)c5`, `c4 = (3/4)c3`). -/
noncomputable def boxUp (g : ℕ) : ℝ :=
  if g = 0 then 33 / 80 else if g = 1 then 99 / 320 else if g = 2 then 297 / 1280
  else if g = 3 then 1 else if g = 4 then 3 / 4 else 11 / 20

/-- The exact class-box ceiling at the class-5 lift `β = 20`. -/
theorem box_class5_upper :
    ∑ g ∈ range 6, W 20 g * boxUp g = 52549695639 / 48808611605 := by
  simp only [W_eq, Finset.sum_range_succ, Finset.sum_range_zero, ind, hit, gam, cls, boxUp]
  norm_num

theorem cls_twenty : cls 20 = 5 := by decide

/-- The ceiling exceeds `1.95 · (11/20)`: the class box cannot certify `a_5 ≤ 11/20`
unless `D_k/D_{k-1} ≥ 1.95`. -/
theorem box_insufficient :
    (39 / 20 : ℝ) * (11 / 20) < ∑ g ∈ range 6, W 20 g * boxUp g := by
  rw [box_class5_upper]; norm_num

end HitSeriesClassWeights
