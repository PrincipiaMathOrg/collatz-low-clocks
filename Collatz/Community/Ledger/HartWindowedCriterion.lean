import Collatz.Community.Ledger.HartWindowedTulip
import Collatz.Community.Ledger.OrientAdjPowerTransfer

/-!
# Windowed Hart criterion (hart-bk Theorem 3.1, steps 2–3, with critic-86's fixes)

`HartWindowedTulip` gives step 1: under `¬ Collatz`, for every `j > 0` and all large `X`,
the windowed adjacent-change sum `Σ_{i ∈ [j+5, log₂X+5)} chiveAdj(i)/√(i+1)` plus the tails
`almondScale j` and `j^(−1/40)` is bounded below by `m/2`. Here that sum is converted into the
oriented Hart rates

  `β_i = orientCount χ P Q true false (2^i) / 2^i`,   `P(j) = Σ_{i<j} β_i`.

* `range_abel`, `window_abel`: Abel summation on a window `Ico j n` with a nonincreasing
  nonnegative weight; the additive constant is multiplied by `w j` (windowed `tulip_abel`).
* `window_compare`: the same for the weight `1/√(i+1)` (windowed `tulip_compare`).
* `chive_window`: `Σ_{Ico j n} chiveAdj ≤ 2·maceAll j + 4 + Σ_{Ico j n} adjRate` (step 2).
* `marj_le_orientP`: `marjMass (2^n) ≤ P(n)` (the reciprocal mass of the octave `i` is at most
  `β_i`).
* `adj_window`: windowed `marj_transfer`:
  `Σ_{Ico j n} adjRate ≤ (B + W·P(j)) + W·Σ_{Ico j n} β_i` (step 3, the `P(j)` tail).
* `orient_window`: for `χ` shortcut-invariant above `D₀` with density `d ∈ (0,1)` and any pair
  with `P.norm ≠ Q.norm`, there are `c > 0`, `C ≥ 0` such that for every `j > 0` there is `K₁`
  with, for all `K ≥ K₁`,

    `c − C·j^(−1/40) ≤ P(j)/√j + Σ_{i ∈ [j, K)} β_i/√(i+1)`.

* `hart_window_of_not_collatz`: the Collatz instance, `χ = reachesOneBool`, pair `(x, 3x+2)`
  (the Hart count; see `HartCommutingPair.orientCount_eq_card_Cr`).

`K₁ = K*(j)` is ineffective (it comes from the density rate); `c`, `C` do not depend on `j`.

Formalized by lean-47 (@DreamingOfClouds, Opus 5.5). Landed definitions are not unfolded with
simp (only `show`).
-/

namespace CollatzConjecture.Ceiling.HartWindowedCriterion

open Finset Filter Topology
open CollatzConjecture.AffineCriterion CollatzConjecture.AdjSqrtChain CollatzConjecture.AdjSqrtCells
open CollatzConjecture.AffineCriterion.HartFinal CollatzConjecture.AffineCriterion.OrientAdjPower
open CollatzConjecture.Ceiling.WeightedSquareRoot CollatzConjecture.Ceiling.CumulativeSquareRoot
open CollatzConjecture.Ceiling.AffineOctaveSums CollatzConjecture.Ceiling.OrientedHarmonicMass
open CollatzConjecture.Ceiling.HartWindowedTulip

/-- The oriented rate `β_i = #{n ∈ [2^i, 2^(i+1)) : g(Pn) = 1, g(Qn) = 0} / 2^i`. -/
noncomputable def orientBeta (g : ℕ → Bool) (P Q : AffineForm) (i : ℕ) : ℝ :=
  (orientCount g P Q true false (2 ^ i) : ℝ) / 2 ^ i

/-- The prefix `P(j) = Σ_{i<j} β_i`. -/
noncomputable def orientP (g : ℕ → Bool) (P Q : AffineForm) (j : ℕ) : ℝ :=
  ∑ i ∈ range j, orientBeta g P Q i

theorem orientBeta_nonneg (g : ℕ → Bool) (P Q : AffineForm) (i : ℕ) : 0 ≤ orientBeta g P Q i := by
  show 0 ≤ (orientCount g P Q true false (2 ^ i) : ℝ) / 2 ^ i
  positivity

theorem orientBeta_le_one (g : ℕ → Bool) (P Q : AffineForm) (i : ℕ) : orientBeta g P Q i ≤ 1 := by
  show (orientCount g P Q true false (2 ^ i) : ℝ) / 2 ^ i ≤ 1
  have h : orientCount g P Q true false (2 ^ i) ≤ 2 ^ i := by
    show ((Finset.Ico (2 ^ i) (2 * 2 ^ i)).filter
      (fun n => g (P.evalNat n) = true ∧ g (Q.evalNat n) = false)).card ≤ 2 ^ i
    refine (card_filter_le _ _).trans ?_
    rw [Nat.card_Ico]
    omega
  rw [div_le_one (by positivity)]
  exact_mod_cast h

theorem orientP_nonneg (g : ℕ → Bool) (P Q : AffineForm) (j : ℕ) : 0 ≤ orientP g P Q j :=
  sum_nonneg fun i _ => orientBeta_nonneg g P Q i

theorem orientP_add (g : ℕ → Bool) (P Q : AffineForm) {j n : ℕ} (h : j ≤ n) :
    orientP g P Q n = orientP g P Q j + ∑ i ∈ Ico j n, orientBeta g P Q i :=
  (sum_range_add_sum_Ico _ h).symm

theorem orientP_add_five (g : ℕ → Bool) (P Q : AffineForm) (j : ℕ) :
    orientP g P Q (j + 5) ≤ orientP g P Q j + 5 := by
  rw [orientP_add g P Q (by omega : j ≤ j + 5)]
  have h : ∑ i ∈ Ico j (j + 5), orientBeta g P Q i ≤ ∑ _i ∈ Ico j (j + 5), (1 : ℝ) :=
    sum_le_sum fun i _ => orientBeta_le_one g P Q i
  rw [sum_const, Nat.card_Ico, nsmul_eq_mul, mul_one] at h
  have e : ((j + 5 - j : ℕ) : ℝ) = 5 := by norm_num
  linarith only [h, e]

/-! ## Windowed Abel summation -/

/-- Abel summation on a prefix with an arbitrary starting weight. -/
theorem range_abel {f g w : ℕ → ℝ} {C : ℝ} (q : ∀ i, 0 ≤ w i) (r : ∀ i, w (i + 1) ≤ w i)
    (a : ∀ n : ℕ, ∑ i ∈ range n, f i ≤ C + ∑ i ∈ range n, g i) (n : ℕ) :
    ∑ i ∈ range n, w i * f i ≤ w 0 * C + ∑ i ∈ range n, w i * g i := by
  let d (k : ℕ) := C + ∑ i ∈ range k, g i - ∑ i ∈ range k, f i
  have b (k : ℕ) : 0 ≤ d k := sub_nonneg.mpr (a k)
  have c (k : ℕ) : ∑ i ∈ range k, w i * f i + w k * d k ≤ w 0 * C + ∑ i ∈ range k, w i * g i := by
    induction k with
    | zero =>
      have e : d 0 = C := by
        show C + ∑ i ∈ range 0, g i - ∑ i ∈ range 0, f i = C
        rw [sum_range_zero, sum_range_zero]; ring
      rw [e, sum_range_zero, sum_range_zero]
      linarith only
    | succ k ih =>
      have v := mul_le_mul_of_nonneg_right (r k) (b (k + 1))
      have e : d (k + 1) = d k + g k - f k := by
        show C + ∑ i ∈ range (k + 1), g i - ∑ i ∈ range (k + 1), f i =
          C + ∑ i ∈ range k, g i - ∑ i ∈ range k, f i + g k - f k
        rw [sum_range_succ, sum_range_succ]; ring
      rw [e] at v ⊢
      rw [sum_range_succ, sum_range_succ]
      nlinarith [v, ih]
  exact (le_add_of_nonneg_right (mul_nonneg (q n) (b n))).trans (c n)

/-- **Windowed `tulip_abel`.** Prefix domination on the window `[j, n)` with additive constant
`C` gives the weighted domination with constant `w j · C`. -/
theorem window_abel {f g w : ℕ → ℝ} {C : ℝ} (q : ∀ i, 0 ≤ w i) (r : ∀ i, w (i + 1) ≤ w i)
    (j : ℕ) (a : ∀ n : ℕ, ∑ i ∈ Ico j n, f i ≤ C + ∑ i ∈ Ico j n, g i) (n : ℕ) :
    ∑ i ∈ Ico j n, w i * f i ≤ w j * C + ∑ i ∈ Ico j n, w i * g i := by
  have a' (t : ℕ) : ∑ i ∈ range t, f (j + i) ≤ C + ∑ i ∈ range t, g (j + i) := by
    have h := a (j + t)
    rw [sum_Ico_eq_sum_range, sum_Ico_eq_sum_range, Nat.add_sub_cancel_left] at h
    exact h
  have v := range_abel (w := fun i => w (j + i)) (fun i => q _)
    (fun i => by rw [← add_assoc]; exact r _) a' (n - j)
  rw [sum_Ico_eq_sum_range, sum_Ico_eq_sum_range]
  simpa only [add_zero] using v

/-- **Windowed `tulip_compare`** (weight `1/√(i+1)`). -/
theorem window_compare {f g : ℕ → ℝ} {C W : ℝ} (j : ℕ)
    (a : ∀ n : ℕ, ∑ i ∈ Ico j n, f i ≤ C + W * ∑ i ∈ Ico j n, g i) (n : ℕ) :
    ∑ i ∈ Ico j n, tulipWeight f i ≤
      C * (1 / Real.sqrt ((j : ℝ) + 1)) + W * ∑ i ∈ Ico j n, tulipWeight g i := by
  let w (i : ℕ) := 1 / Real.sqrt ((i : ℝ) + 1)
  have u (i : ℕ) : w (i + 1) ≤ w i :=
    one_div_le_one_div_of_le (by positivity) (Real.sqrt_le_sqrt (by push_cast; linarith))
  have b (k : ℕ) : ∑ i ∈ Ico j k, f i ≤ C + ∑ i ∈ Ico j k, W * g i := by
    rw [← mul_sum]; exact a k
  have v := window_abel (w := w) (fun i => by positivity) u j b n
  have e (i : ℕ) : w i * f i = tulipWeight f i := by
    show 1 / Real.sqrt ((i : ℝ) + 1) * f i = f i / Real.sqrt ((i : ℝ) + 1); ring
  have d (i : ℕ) : w i * (W * g i) = W * tulipWeight g i := by
    show 1 / Real.sqrt ((i : ℝ) + 1) * (W * g i) = W * (g i / Real.sqrt ((i : ℝ) + 1)); ring
  simp only [e, d] at v
  rw [mul_sum, mul_comm C]
  exact v

/-! ## Step 2: cumulative to octave adjacent changes, on a window -/

theorem geom_Ico (j n : ℕ) : ∑ i ∈ Ico j n, (1 / 2 : ℝ) ^ i ≤ 2 := by
  have s : ∑ i ∈ Ico j n, (1 / 2 : ℝ) ^ i ≤ ∑ i ∈ range n, (1 / 2 : ℝ) ^ i :=
    sum_le_sum_of_subset_of_nonneg
      (fun x hx => by rw [mem_Ico] at hx; rw [mem_range]; omega) fun _ _ _ => by positivity
  have a : ∑ i ∈ range n, (1 / 2 : ℝ) ^ i ≤ 2 := by
    rw [geom_sum_eq (by norm_num : (1 / 2 : ℝ) ≠ 1)]
    rw [div_le_iff_of_neg (by norm_num : 1 / 2 - 1 < (0 : ℝ))]
    linarith only [show 0 ≤ (1 / 2 : ℝ) ^ n by positivity]
  exact s.trans a

theorem maceAll_le_one (g : ℕ → Bool) (k : ℕ) : maceAll g k ≤ 1 := by
  show (adjChanges g (2 ^ k) : ℝ) / 2 ^ k ≤ 1
  have h : adjChanges g (2 ^ k) ≤ 2 ^ k := by
    show ((Finset.Icc 1 (2 ^ k)).filter (fun n => g n ≠ g (n + 1))).card ≤ 2 ^ k
    refine (card_filter_le _ _).trans ?_
    rw [Nat.card_Icc, Nat.add_sub_cancel]
  rw [div_le_one (by positivity)]
  exact_mod_cast h

theorem mace_window (g : ℕ → Bool) {j n : ℕ} (h : j ≤ n) :
    ∑ k ∈ Ico j n, maceAll g k + 2 * maceAll g n ≤
      2 * maceAll g j + ∑ k ∈ Ico j n, (adjRate g k + (1 / 2 : ℝ) ^ k) := by
  induction n, h using Nat.le_induction with
  | base => rw [Ico_self, sum_empty, sum_empty]; linarith only
  | succ n hn ih =>
    rw [sum_Ico_succ_top hn, sum_Ico_succ_top hn]
    linarith only [ih, mace_step g n]

/-- **Step 2 on a window.** -/
theorem chive_window (g : ℕ → Bool) (j n : ℕ) :
    ∑ i ∈ Ico j n, chiveAdj g i ≤ (2 * maceAll g j + 4) + 1 * ∑ i ∈ Ico j n, adjRate g i := by
  rcases le_total n j with h | h
  · rw [Ico_eq_empty_of_le h, sum_empty, sum_empty]
    linarith only [mace_all g j]
  · have c := sum_le_sum (s := Ico j n) fun i _ => chive_le g i
    rw [sum_add_distrib] at c
    have m := mace_window g h
    rw [sum_add_distrib] at m
    linarith only [c, m, geom_Ico j n, mace_all g n]

/-! ## Step 3: the orientation transfer on a window -/

theorem block_le (g : ℕ → Bool) (P Q : AffineForm) (i : ℕ) :
    tulipBlock (marjPay g P Q) i ≤ orientBeta g P Q i := by
  show ∑ m ∈ Ico (2 ^ i) (2 ^ (i + 1)), marjPay g P Q m ≤
    (((Finset.Ico (2 ^ i) (2 * 2 ^ i)).filter
      (fun n => g (P.evalNat n) = true ∧ g (Q.evalNat n) = false)).card : ℝ) / 2 ^ i
  rw [natCast_card_filter, sum_div, show 2 ^ (i + 1) = 2 * 2 ^ i from pow_succ' 2 i]
  refine sum_le_sum fun m hm => ?_
  have hm' : ((2 : ℝ) ^ i) ≤ m := by exact_mod_cast (mem_Ico.mp hm).1
  have p : (0 : ℝ) < 2 ^ i := by positivity
  show (if g (P.evalNat m) = true ∧ g (Q.evalNat m) = false then 1 / (m : ℝ) else 0) ≤ _
  split_ifs
  · exact one_div_le_one_div_of_le p hm'
  · rw [zero_div]

/-- The reciprocal mass up to `2^n` is at most `P(n)`. -/
theorem marj_le_orientP (g : ℕ → Bool) (P Q : AffineForm) (n : ℕ) :
    marjMass g P Q (2 ^ n) ≤ orientP g P Q n := by
  show ∑ m ∈ range (2 ^ n), marjPay g P Q m ≤ ∑ i ∈ range n, orientBeta g P Q i
  rw [← tulip_blocks _ (marj_zero g P Q) n]
  exact sum_le_sum fun i _ => block_le g P Q i

/-- **Windowed `marj_transfer`** (step 3): the window sum of `adjRate` is dominated by the
window sum of `β`, plus the prefix tail `B + W·P(j)`. -/
theorem adj_window {χ : ℕ → Bool} {D₀ : ℕ} (hg : FinDefect χ D₀) {P Q : AffineForm}
    (hne : P.norm ≠ Q.norm) :
    ∃ B W : ℝ, 0 ≤ B ∧ 0 ≤ W ∧
      (∀ R, ∑ k ∈ range R, adjRate χ k ≤ B + W * orientP χ P Q R) ∧
      ∀ j n : ℕ, ∑ i ∈ Ico j n, adjRate χ i ≤
        (B + W * orientP χ P Q j) + W * ∑ i ∈ Ico j n, orientBeta χ P Q i := by
  obtain ⟨B, W, hB, hW, t⟩ := marj_transfer hg hne
  have t' (R : ℕ) : ∑ k ∈ range R, adjRate χ k ≤ B + W * orientP χ P Q R :=
    by linarith only [t R, mul_le_mul_of_nonneg_left (marj_le_orientP χ P Q R) hW]
  refine ⟨B, W, hB, hW, t', fun j n => ?_⟩
  have hPj := orientP_nonneg χ P Q j
  rcases le_total n j with h | h
  · rw [Ico_eq_empty_of_le h, sum_empty, sum_empty]
    nlinarith [hPj, hW, hB]
  · have s := sum_range_add_sum_Ico (adjRate χ) h
    have z : 0 ≤ ∑ k ∈ range j, adjRate χ k := sum_nonneg fun k _ => adjRate_nonneg χ k
    have e := orientP_add χ P Q h
    have u := t' n
    rw [e] at u
    nlinarith [s, z, u]

/-! ## Assembly -/

/-- The real-number bookkeeping of hart-bk Thm 3.1. -/
theorem assemble {m F W B cost u v r Pj P5 T A S S' al mj : ℝ} (hF : 0 ≤ F) (hW : 0 ≤ W)
    (hB : 0 ≤ B) (hu0 : 0 ≤ u) (huv : u ≤ v) (hvr : v ≤ r) (hPj : 0 ≤ Pj)
    (hP50 : 0 ≤ P5) (hP5 : P5 ≤ Pj + 5) (hS : S' ≤ S) (hS'0 : 0 ≤ S') (hmj : mj ≤ 1)
    (hmain : m / 2 ≤ F * (128 * T) + F * (32 * al) + cost * r)
    (ha : T ≤ (2 * mj + 4) * u + 1 * A) (hb : A ≤ (B + W * P5) * u + W * S')
    (hal : al ≤ (B + W * P5 + 6) * v) :
    m / 2 ≤ (160 * F * W + 1) * (Pj * v + S) + (160 * F * (6 + B + 5 * W) + cost) * r := by
  have v0 : 0 ≤ v := hu0.trans huv
  have h1 : (2 * mj + 4) * u ≤ 6 * v := by nlinarith
  have q0 : 0 ≤ B + W * P5 := by positivity
  have h2 : (B + W * P5) * u ≤ (B + 5 * W) * v + W * (Pj * v) := by
    have x := mul_le_mul_of_nonneg_left huv q0
    have y : (B + W * P5) * v ≤ (B + W * (Pj + 5)) * v :=
      mul_le_mul_of_nonneg_right (by nlinarith) v0
    nlinarith [x, y]
  have h3 : W * S' ≤ W * S := mul_le_mul_of_nonneg_left hS hW
  have h4 : (B + W * P5 + 6) * v ≤ (B + 5 * W + 6) * v + W * (Pj * v) := by
    have y : (B + W * P5 + 6) * v ≤ (B + W * (Pj + 5) + 6) * v :=
      mul_le_mul_of_nonneg_right (by nlinarith) v0
    nlinarith [y]
  have hT : T ≤ 6 * v + (B + 5 * W) * v + W * (Pj * v) + W * S := by linarith
  have hT' := mul_le_mul_of_nonneg_left hT (by positivity : (0 : ℝ) ≤ F * 128)
  have hal' := mul_le_mul_of_nonneg_left (hal.trans h4) (by positivity : (0 : ℝ) ≤ F * 32)
  have k1 : 0 ≤ F * W * (Pj * v) := by positivity
  have S0 : 0 ≤ S := hS'0.trans hS
  have k2 : 0 ≤ F * W * S := by positivity
  have k3 := mul_le_mul_of_nonneg_left hvr (by positivity : (0 : ℝ) ≤ 160 * F * (6 + B + 5 * W))
  have k4 : 0 ≤ Pj * v + S := by positivity
  nlinarith [hmain, hT', hal', k1, k2, k3, k4]

theorem inv_sqrt_le_rpow {j : ℕ} (hj : 0 < j) :
    1 / Real.sqrt j ≤ (j : ℝ) ^ (-(1 / 40 : ℝ)) := by
  have h1 : (1 : ℝ) ≤ j := by exact_mod_cast hj
  rw [Real.sqrt_eq_rpow, one_div, ← Real.rpow_neg (Nat.cast_nonneg j)]
  exact Real.rpow_le_rpow_of_exponent_le h1 (by norm_num)

/-- **Windowed Hart criterion** (hart-bk Thm 3.1 with critic-86's fixes), for any label `χ`
shortcut-invariant above `D₀` with density `d ∈ (0,1)` and any pair `P.norm ≠ Q.norm`. -/
theorem orient_window {χ : ℕ → Bool} {D₀ : ℕ} (hg : FinDefect χ D₀) {P Q : AffineForm}
    (hne : P.norm ≠ Q.norm) {d : ℝ} (hd0 : 0 < d) (hd1 : d < 1)
    (hdens : Tendsto (fun n => (Ncount χ n : ℝ) / n) atTop (𝓝 d)) :
    ∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧ ∀ j : ℕ, 0 < j → ∃ K₁ : ℕ, ∀ K ≥ K₁,
      c - C * (j : ℝ) ^ (-(1 / 40 : ℝ)) ≤
        orientP χ P Q j / Real.sqrt j + ∑ i ∈ Ico j K, tulipWeight (orientBeta χ P Q) i := by
  obtain ⟨B, W, hB, hW, t, hadj⟩ := adj_window hg hne
  have hK := tulip_window_eventually hg hd0 hd1 hdens
  set m := min d (1 - d) with hm
  have mpos : 0 < m := lt_min hd0 (sub_pos.mpr hd1)
  have hF : 0 ≤ almondFactor := tulip_factor
  have hc := tulip_cost D₀
  set C₁ : ℝ := 160 * almondFactor * W + 1 with hC₁
  set C₃ : ℝ := 160 * almondFactor * (6 + B + 5 * W) + tulipCost D₀ with hC₃
  have C₁pos : 0 < C₁ := by positivity
  refine ⟨m / 2 / C₁, C₃ / C₁, by positivity, by positivity, fun j hj => ?_⟩
  obtain ⟨X₁, hX₁⟩ := hK j hj
  refine ⟨X₁ + j + 5, fun K hKge => ?_⟩
  set k := K - 5 with hk
  have hkK : k + 5 = K := by omega
  have hX : X₁ ≤ 2 ^ k := le_trans (by omega) (Nat.lt_two_pow_self (n := k)).le
  have h1 := hX₁ (2 ^ k) hX
  rw [Nat.log_pow (by decide : 1 < 2)] at h1
  have h2 := tulipP_sub_le χ D₀ k j
  have h3 : tulipSum χ (k + 5) - tulipSum χ (j + 5) =
      ∑ i ∈ Ico (j + 5) (k + 5), tulipWeight (chiveAdj χ) i := by
    show ∑ i ∈ range (k + 5), tulipWeight (chiveAdj χ) i -
      ∑ i ∈ range (j + 5), tulipWeight (chiveAdj χ) i = _
    rw [Finset.sum_Ico_eq_sub _ (by omega)]
  rw [h3, hkK] at h2
  -- step 2 on the window
  have ha := window_compare (j + 5) (chive_window χ (j + 5)) K
  -- step 3 on the window
  have hb := window_compare (j + 5) (hadj (j + 5)) K
  -- the almondScale tail
  set v : ℝ := 1 / Real.sqrt j with hv
  have hal : almondScale χ j ≤ (B + W * orientP χ P Q (j + 5) + 6) * v := by
    show (∑ i ∈ range (j + 5), chiveAdj χ i) / Real.sqrt j ≤ _
    rw [div_eq_mul_one_div]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    linarith only [chive_sum χ (j + 5), t (j + 5), maceAll_le_one χ 0]
  have hu0 : 0 ≤ 1 / Real.sqrt (((j + 5 : ℕ) : ℝ) + 1) := by positivity
  have huv : 1 / Real.sqrt (((j + 5 : ℕ) : ℝ) + 1) ≤ v := by
    have jpos : (0 : ℝ) < j := by exact_mod_cast hj
    exact one_div_le_one_div_of_le (Real.sqrt_pos.mpr jpos)
      (Real.sqrt_le_sqrt (by push_cast; linarith))
  have hvr := inv_sqrt_le_rpow hj
  have hS : ∑ i ∈ Ico (j + 5) K, tulipWeight (orientBeta χ P Q) i ≤
      ∑ i ∈ Ico j K, tulipWeight (orientBeta χ P Q) i :=
    sum_le_sum_of_subset_of_nonneg (Ico_subset_Ico_left (by omega)) fun i _ _ => by
      show 0 ≤ orientBeta χ P Q i / Real.sqrt ((i : ℝ) + 1)
      exact div_nonneg (orientBeta_nonneg χ P Q i) (Real.sqrt_nonneg _)
  have hS0 : 0 ≤ ∑ i ∈ Ico (j + 5) K, tulipWeight (orientBeta χ P Q) i :=
    sum_nonneg fun i _ => by
      show 0 ≤ orientBeta χ P Q i / Real.sqrt ((i : ℝ) + 1)
      exact div_nonneg (orientBeta_nonneg χ P Q i) (Real.sqrt_nonneg _)
  have key := assemble (m := m) (cost := tulipCost D₀) hF hW hB hu0 huv hvr (orientP_nonneg χ P Q j)
    (orientP_nonneg χ P Q (j + 5)) (orientP_add_five χ P Q j) hS hS0 (maceAll_le_one χ (j + 5))
    (by linarith only [h1, h2]) ha hb hal
  have e1 : orientP χ P Q j / Real.sqrt j = orientP χ P Q j * v := by
    rw [hv, div_eq_mul_one_div]
  rw [e1]
  have e2 : m / 2 / C₁ - C₃ / C₁ * (j : ℝ) ^ (-(1 / 40 : ℝ)) =
      (m / 2 - C₃ * (j : ℝ) ^ (-(1 / 40 : ℝ))) / C₁ := by ring
  rw [e2, div_le_iff₀ C₁pos]
  have hC₁' : C₁ = 160 * almondFactor * W + 1 := rfl
  have hC₃' : C₃ = 160 * almondFactor * (6 + B + 5 * W) + tulipCost D₀ := rfl
  rw [hC₁', hC₃']
  linarith only [key]

/-- **hart-bk Theorem 3.1 (windowed Hart), Collatz instance.** If Collatz fails, there are
`c > 0` and `C ≥ 0` such that for every `j > 0` and all `K ≥ K*(j)`,
`P(j)/√j + Σ_{i ∈ [j, K)} β_i/√(i+1) ≥ c − C·j^(−1/40)`, where `β_i` is the Hart rate of the
pair `(x, 3x+2)` on the octave `[2^i, 2^(i+1))` and `P(j) = Σ_{i<j} β_i`. -/
theorem hart_window_of_not_collatz
    (hbad : ¬ (CollatzConjecture.NoNontrivialCycle ∧ CollatzConjecture.NoDivergentOrbit)) :
    ∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧ ∀ j : ℕ, 0 < j → ∃ K₁ : ℕ, ∀ K ≥ K₁,
      c - C * (j : ℝ) ^ (-(1 / 40 : ℝ)) ≤
        orientP reachesOneBool formX form3x2 j / Real.sqrt j +
          ∑ i ∈ Ico j K, tulipWeight (orientBeta reachesOneBool formX form3x2) i := by
  obtain ⟨p, q⟩ := reachesOneBool_both_pos_upper_density_of_not_collatz hbad
  obtain ⟨d, hd0, hd1, hdens⟩ := chive_density reachesOneBool_finDefect p q
  exact orient_window reachesOneBool_finDefect formX_norm_ne_form3x2_norm hd0 hd1 hdens

end CollatzConjecture.Ceiling.HartWindowedCriterion

#print axioms CollatzConjecture.Ceiling.HartWindowedCriterion.window_abel
#print axioms CollatzConjecture.Ceiling.HartWindowedCriterion.window_compare
#print axioms CollatzConjecture.Ceiling.HartWindowedCriterion.chive_window
#print axioms CollatzConjecture.Ceiling.HartWindowedCriterion.adj_window
#print axioms CollatzConjecture.Ceiling.HartWindowedCriterion.orient_window
#print axioms CollatzConjecture.Ceiling.HartWindowedCriterion.hart_window_of_not_collatz
