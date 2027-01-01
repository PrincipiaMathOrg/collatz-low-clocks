import Mathlib

/-!
# Ordinary cash receiver clocks have ternary residue measure `< 10⁻⁶`

Part `lean-c94c2e024665`, source n-7e2e8ab652 (Proof section), finite-family form.

A receiver word with `j` ordinary odd steps and `H` halves is a choice of the `H` half
positions among `j + H` slots (`powersetCard H (range (j + H))`, `choose (j+H) H` words).
Each word is assigned (by any rule `cls`) at most one clock residue in
`ZMod (2 * 3^(j-1))`; the level-`j` set is the union over the admitted `H`, and its uniform
measure is `card / (2 * 3^(j-1))`.

* `cash_halves`, `cash_odd`: the original cash requirement `4 K 2^(j+H) < 3^j`, `K = 196609`,
  forces `5H + 95 < 3j` (i.e. `H < (3/5) j - 19`) and `j ≥ 34`.
* `choose_le`: `choose (j+H) H ≤ (8/5)^j (8/3)^H`.
* `geom_le`: `∑_{H ≤ M} (8/3)^H ≤ (8/5) (8/3)^M`.
* `level_term_le`: the level-`j` measure is at most `(12/5) (3/8)^19 (97/100)^j`.
* `measure_sum_lt` (main, every finite family): for every rule `cls` and every
  admissibility predicate `P j H` implying `5H + 95 < 3j`,
  `∑_{34 ≤ j < J} μ_j < 10⁻⁶` for all `J`.
* `cash_measure_sum_lt`: the same with `P` = the cash requirement itself, summed over all
  `j < J` (levels `j < 34` are empty).
* `cash_measure_tsum_le`: the countable union bound `∑' j, μ_j ≤ 80 (3/8)^19 < 10⁻⁶`.

The bound `80 (3/8)^19 ≈ 6.45·10⁻⁷` is the note's constant. Not formalized here: the
one-class-per-word congruence itself (n-1c550f87a2, it is the input `cls`), the explicit
two-half cylinder, and any natural-density transfer (none is asserted).
-/

namespace CashReceiverResidueMeasure

open Finset

/-- **Cash forces few halves.** `4·196609·2^(j+H) < 3^j` implies `5H + 95 < 3j`. -/
theorem cash_halves {j H : ℕ} (h : 4 * 196609 * 2 ^ (j + H) < 3 ^ j) : 5 * H + 95 < 3 * j := by
  by_contra hc
  push Not at hc
  -- `2^(3j) ≤ 2^95 · 2^(5H)`
  have h1 : 2 ^ (3 * j) ≤ 2 ^ 95 * 2 ^ (5 * H) := by
    rw [← pow_add]; exact Nat.pow_le_pow_right two_pos (by omega)
  -- `243^j ≤ 256^j`
  have h2 : 3 ^ (5 * j) ≤ 2 ^ (8 * j) := by
    rw [pow_mul, pow_mul]; exact Nat.pow_le_pow_left (by norm_num) j
  have h5 : (4 * 196609 * 2 ^ (j + H)) ^ 5 < (3 ^ j) ^ 5 :=
    Nat.pow_lt_pow_left h (by norm_num)
  have h6 : (4 * 196609 : ℕ) ^ 5 * 2 ^ (8 * j) ≤ (4 * 196609) ^ 5 * 2 ^ (5 * j) * (2 ^ 95 * 2 ^ (5 * H)) := by
    have : 2 ^ (8 * j) = 2 ^ (5 * j) * 2 ^ (3 * j) := by rw [← pow_add]; ring_nf
    rw [this, mul_assoc]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h1)
  have h7 : (4 * 196609 * 2 ^ (j + H)) ^ 5 = (4 * 196609 : ℕ) ^ 5 * 2 ^ (5 * j) * 2 ^ (5 * H) := by
    rw [mul_pow, ← pow_mul, show (j + H) * 5 = 5 * j + 5 * H by ring, pow_add]; ring
  have h8 : (3 ^ j) ^ 5 = 3 ^ (5 * j) := by rw [← pow_mul, mul_comm]
  rw [h7, h8] at h5
  have hK : (2 : ℕ) ^ 95 < (4 * 196609) ^ 5 := by norm_num
  have hpos : 0 < (4 * 196609 : ℕ) ^ 5 * 2 ^ (5 * j) * 2 ^ (5 * H) := by positivity
  -- chain: K^5 2^(8j) ≤ K^5 2^(5j) 2^95 2^(5H) < 2^95 3^(5j) ≤ 2^95 2^(8j)
  have h9 : (4 * 196609 : ℕ) ^ 5 * 2 ^ (8 * j) < 2 ^ 95 * 2 ^ (8 * j) := by
    calc (4 * 196609 : ℕ) ^ 5 * 2 ^ (8 * j)
        ≤ (4 * 196609) ^ 5 * 2 ^ (5 * j) * (2 ^ 95 * 2 ^ (5 * H)) := h6
      _ = 2 ^ 95 * ((4 * 196609) ^ 5 * 2 ^ (5 * j) * 2 ^ (5 * H)) := by ring
      _ < 2 ^ 95 * 3 ^ (5 * j) := Nat.mul_lt_mul_of_pos_left h5 (by positivity)
      _ ≤ 2 ^ 95 * 2 ^ (8 * j) := Nat.mul_le_mul_left _ h2
  have := lt_of_mul_lt_mul_right h9
  omega

/-- **Cash forces `j ≥ 34`.** -/
theorem cash_odd {j H : ℕ} (h : 4 * 196609 * 2 ^ (j + H) < 3 ^ j) : 34 ≤ j := by
  by_contra hc
  push Not at hc
  have h1 : 4 * 196609 * 2 ^ j ≤ 4 * 196609 * 2 ^ (j + H) :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_right two_pos (by omega))
  have h2 : 3 ^ j ≤ 4 * 196609 * 2 ^ j := by
    interval_cases j <;> norm_num
  omega

/-- `choose (j+H) H ≤ (8/5)^j (8/3)^H`: one term of `(5/8 + 3/8)^(j+H) = 1`. -/
theorem choose_le (j H : ℕ) :
    ((j + H).choose H : ℝ) ≤ (8 / 5) ^ j * (8 / 3) ^ H := by
  have hsum := add_pow (5 / 8 : ℝ) (3 / 8) (j + H)
  rw [show (5 / 8 : ℝ) + 3 / 8 = 1 by norm_num, one_pow] at hsum
  have hterm : (5 / 8 : ℝ) ^ j * (3 / 8) ^ (j + H - j) * ((j + H).choose j : ℝ) ≤ 1 := by
    rw [hsum]
    exact Finset.single_le_sum (f := fun m => (5 / 8 : ℝ) ^ m * (3 / 8) ^ (j + H - m)
        * ((j + H).choose m : ℝ)) (fun m _ => by positivity)
      (mem_range.mpr (by omega))
  rw [Nat.add_sub_cancel_left, Nat.choose_symm_add] at hterm
  have hpos : (0 : ℝ) < (5 / 8) ^ j * (3 / 8) ^ H := by positivity
  have hprod : ((8 : ℝ) / 5) ^ j * (8 / 3) ^ H * ((5 / 8) ^ j * (3 / 8) ^ H) = 1 := by
    rw [show ((8 : ℝ) / 5) ^ j * (8 / 3) ^ H * ((5 / 8) ^ j * (3 / 8) ^ H)
        = ((8 / 5) * (5 / 8)) ^ j * ((8 / 3) * (3 / 8)) ^ H by rw [mul_pow, mul_pow]; ring]
    norm_num
  calc ((j + H).choose H : ℝ)
      = ((8 : ℝ) / 5) ^ j * (8 / 3) ^ H * ((5 / 8) ^ j * (3 / 8) ^ H * ((j + H).choose H : ℝ)) := by
        rw [← mul_assoc, hprod, one_mul]
    _ ≤ ((8 : ℝ) / 5) ^ j * (8 / 3) ^ H * 1 :=
        mul_le_mul_of_nonneg_left hterm (by positivity)
    _ = (8 / 5) ^ j * (8 / 3) ^ H := mul_one _

/-- `∑_{H ≤ M} (8/3)^H ≤ (8/5) (8/3)^M`. -/
theorem geom_le (M : ℕ) : ∑ H ∈ range (M + 1), ((8 : ℝ) / 3) ^ H ≤ 8 / 5 * (8 / 3) ^ M := by
  induction M with
  | zero => norm_num
  | succ M ih =>
    rw [Finset.sum_range_succ]
    have : ((8 : ℝ) / 3) ^ (M + 1) = 8 / 3 * (8 / 3) ^ M := by rw [pow_succ]; ring
    rw [this]
    have hp : (0 : ℝ) ≤ (8 / 3) ^ M := by positivity
    nlinarith

/-- The level-`j` residue set: the union over admitted `H ≤ j` of the classes of all words
with `j` odd steps and `H` halves. -/
def levelSet (j : ℕ) (P : ℕ → ℕ → Prop) [∀ j H, Decidable (P j H)]
    (cls : ℕ → Finset ℕ → ZMod (2 * 3 ^ (j - 1))) : Finset (ZMod (2 * 3 ^ (j - 1))) :=
  ((range (j + 1)).filter (P j)).biUnion
    fun H => (powersetCard H (range (j + H))).image (cls H)

/-- The uniform measure of the level-`j` set in `ZMod (2 * 3^(j-1))`. -/
noncomputable def levelMeasure (j : ℕ) (P : ℕ → ℕ → Prop) [∀ j H, Decidable (P j H)]
    (cls : ℕ → Finset ℕ → ZMod (2 * 3 ^ (j - 1))) : ℝ :=
  (#(levelSet j P cls) : ℝ) / (2 * 3 ^ (j - 1))

/-- The constant `K₀ = (12/5)(3/8)^19`. -/
noncomputable def K0 : ℝ := 12 / 5 * (3 / 8) ^ 19

/-- `(8/15)^j (8/3)^M ≤ (3/8)^19 (97/100)^j` when `5M + 96 ≤ 3j`. -/
theorem core_le {j M : ℕ} (hM : 5 * M + 96 ≤ 3 * j) :
    ((8 : ℝ) / 15) ^ j * (8 / 3) ^ M ≤ (3 / 8) ^ 19 * (97 / 100) ^ j := by
  have hX : (0 : ℝ) ≤ (8 / 15) ^ j * (8 / 3) ^ M := by positivity
  have hY : (0 : ℝ) ≤ (3 / 8) ^ 19 * (97 / 100) ^ j := by positivity
  rw [← pow_le_pow_iff_left₀ hX hY (by norm_num : (5 : ℕ) ≠ 0)]
  -- fifth powers
  have hpow : ((8 : ℝ) / 3) ^ (5 * M) ≤ (8 / 3) ^ (3 * j - 96) :=
    pow_le_pow_right₀ (by norm_num) (by omega)
  have hsplit : ((8 : ℝ) / 3) ^ (3 * j - 96) * (8 / 3) ^ 96 = (8 / 3) ^ (3 * j) := by
    rw [← pow_add]; congr 1; omega
  have hbase : ((8 : ℝ) / 15) ^ 5 * (8 / 3) ^ 3 ≤ (97 / 100) ^ 5 := by norm_num
  calc ((8 / 15 : ℝ) ^ j * (8 / 3) ^ M) ^ 5
      = ((8 : ℝ) / 15) ^ (5 * j) * (8 / 3) ^ (5 * M) := by
        rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm j 5, mul_comm M 5]
    _ ≤ ((8 : ℝ) / 15) ^ (5 * j) * (8 / 3) ^ (3 * j - 96) :=
        mul_le_mul_of_nonneg_left hpow (by positivity)
    _ = ((8 : ℝ) / 15) ^ (5 * j) * (8 / 3) ^ (3 * j) * (3 / 8) ^ 96 := by
        have h1 : ((8 : ℝ) / 3) ^ 96 * (3 / 8) ^ 96 = 1 := by
          rw [← mul_pow]; norm_num
        rw [← hsplit]
        rw [show ((8 : ℝ) / 15) ^ (5 * j) * ((8 / 3) ^ (3 * j - 96) * (8 / 3) ^ 96) * (3 / 8) ^ 96
            = ((8 : ℝ) / 15) ^ (5 * j) * (8 / 3) ^ (3 * j - 96) * ((8 / 3) ^ 96 * (3 / 8) ^ 96)
            by ring, h1, mul_one]
    _ = (((8 : ℝ) / 15) ^ 5 * (8 / 3) ^ 3) ^ j * (3 / 8) ^ 96 := by
        rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm 5 j, mul_comm 3 j]
    _ ≤ (((97 : ℝ) / 100) ^ 5) ^ j * (3 / 8) ^ 95 := by
        apply mul_le_mul (pow_le_pow_left₀ (by positivity) hbase j)
          (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by norm_num))
          (by positivity) (by positivity)
    _ = ((3 / 8 : ℝ) ^ 19 * (97 / 100) ^ j) ^ 5 := by
        rw [mul_pow, ← pow_mul, ← pow_mul]; ring_nf

/-- **Level bound.** If every admitted `H` satisfies `5H + 95 < 3j` and `j ≥ 34`, the
level-`j` measure is at most `K₀ (97/100)^j`. -/
theorem level_term_le (j : ℕ) (hj : 34 ≤ j) (P : ℕ → ℕ → Prop) [∀ j H, Decidable (P j H)]
    (hP : ∀ H, P j H → 5 * H + 95 < 3 * j)
    (cls : ℕ → Finset ℕ → ZMod (2 * 3 ^ (j - 1))) :
    levelMeasure j P cls ≤ K0 * (97 / 100) ^ j := by
  set M := (3 * j - 96) / 5 with hMdef
  have hM : 5 * M + 96 ≤ 3 * j := by omega
  -- card ≤ ∑_{H ≤ M} choose (j+H) H
  have hsub : (range (j + 1)).filter (P j) ⊆ range (M + 1) := by
    intro H hH
    rw [mem_filter] at hH
    have := hP H hH.2
    rw [mem_range]; omega
  have hcard : (#(levelSet j P cls) : ℝ) ≤ ∑ H ∈ range (M + 1), ((j + H).choose H : ℝ) := by
    have h1 : #(levelSet j P cls)
        ≤ ∑ H ∈ (range (j + 1)).filter (P j), #((powersetCard H (range (j + H))).image (cls H)) :=
      card_biUnion_le
    have h2 : ∑ H ∈ (range (j + 1)).filter (P j),
          #((powersetCard H (range (j + H))).image (cls H))
        ≤ ∑ H ∈ (range (j + 1)).filter (P j), (j + H).choose H := by
      apply Finset.sum_le_sum
      intro H _
      calc #((powersetCard H (range (j + H))).image (cls H))
          ≤ #(powersetCard H (range (j + H))) := card_image_le
        _ = (j + H).choose H := by rw [card_powersetCard, card_range]
    have h3 : ∑ H ∈ (range (j + 1)).filter (P j), (j + H).choose H
        ≤ ∑ H ∈ range (M + 1), (j + H).choose H :=
      Finset.sum_le_sum_of_subset hsub
    exact_mod_cast h1.trans (h2.trans h3)
  have hchoose : ∑ H ∈ range (M + 1), ((j + H).choose H : ℝ)
      ≤ (8 / 5) ^ j * (8 / 5 * (8 / 3) ^ M) := by
    calc ∑ H ∈ range (M + 1), ((j + H).choose H : ℝ)
        ≤ ∑ H ∈ range (M + 1), ((8 : ℝ) / 5) ^ j * (8 / 3) ^ H :=
          Finset.sum_le_sum fun H _ => choose_le j H
      _ = (8 / 5) ^ j * ∑ H ∈ range (M + 1), ((8 : ℝ) / 3) ^ H := by rw [Finset.mul_sum]
      _ ≤ (8 / 5) ^ j * (8 / 5 * (8 / 3) ^ M) :=
          mul_le_mul_of_nonneg_left (geom_le M) (by positivity)
  have hden : (2 : ℝ) * 3 ^ (j - 1) = 2 / 3 * 3 ^ j := by
    have : j = (j - 1) + 1 := by omega
    conv_rhs => rw [this, pow_succ]
    ring
  have hden_pos : (0 : ℝ) < 2 * 3 ^ (j - 1) := by positivity
  unfold levelMeasure
  rw [div_le_iff₀ hden_pos]
  have hcore := core_le hM
  calc (#(levelSet j P cls) : ℝ)
      ≤ (8 / 5) ^ j * (8 / 5 * (8 / 3) ^ M) := hcard.trans hchoose
    _ = 12 / 5 * ((8 / 15) ^ j * (8 / 3) ^ M) * (2 / 3 * 3 ^ j) := by
        have h15 : ((8 : ℝ) / 15) ^ j * 3 ^ j = (8 / 5) ^ j := by
          rw [← mul_pow]; norm_num
        rw [show 12 / 5 * (((8 : ℝ) / 15) ^ j * (8 / 3) ^ M) * (2 / 3 * 3 ^ j)
            = 8 / 5 * (8 / 3) ^ M * ((8 / 15) ^ j * 3 ^ j) by ring, h15]
        ring
    _ ≤ 12 / 5 * ((3 / 8) ^ 19 * (97 / 100) ^ j) * (2 / 3 * 3 ^ j) := by
        apply mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hcore (by norm_num)) (by positivity)
    _ = K0 * (97 / 100) ^ j * (2 * 3 ^ (j - 1)) := by rw [hden, K0]; ring

/-- `∑_{j < J} (97/100)^j ≤ 100/3`. -/
theorem geom97_le (J : ℕ) : ∑ j ∈ range J, ((97 : ℝ) / 100) ^ j ≤ 100 / 3 := by
  rw [geom_sum_eq (by norm_num)]
  have : (0 : ℝ) ≤ (97 / 100) ^ J := by positivity
  rw [div_le_iff_of_neg (by norm_num)]
  linarith

/-- `K₀ · 100/3 = 80 (3/8)^19 < 10⁻⁶`. -/
theorem K0_bound : K0 * (100 / 3) = 80 * (3 / 8) ^ 19 ∧ (80 : ℝ) * (3 / 8) ^ 19 < 1 / 10 ^ 6 := by
  refine ⟨by rw [K0]; ring, by norm_num⟩

/-- **Main theorem (finite families).** For every word-to-class rule `cls` and every
admissibility predicate with `P j H → 5H + 95 < 3j`, the total ternary measure of the
receiver residues over levels `34 ≤ j < J` is below `10⁻⁶`, uniformly in `J`. -/
theorem measure_sum_lt (P : ℕ → ℕ → Prop) [∀ j H, Decidable (P j H)]
    (hP : ∀ j H, P j H → 5 * H + 95 < 3 * j)
    (cls : (j : ℕ) → ℕ → Finset ℕ → ZMod (2 * 3 ^ (j - 1))) (J : ℕ) :
    ∑ j ∈ Ico 34 J, levelMeasure j P (cls j) < 1 / 10 ^ 6 := by
  calc ∑ j ∈ Ico 34 J, levelMeasure j P (cls j)
      ≤ ∑ j ∈ Ico 34 J, K0 * (97 / 100) ^ j :=
        Finset.sum_le_sum fun j hj =>
          level_term_le j (mem_Ico.mp hj).1 P (hP j) (cls j)
    _ ≤ ∑ j ∈ range J, K0 * (97 / 100) ^ j :=
        Finset.sum_le_sum_of_subset_of_nonneg
          (fun j hj => mem_range.mpr (mem_Ico.mp hj).2)
          (fun j _ _ => by unfold K0; positivity)
    _ = K0 * ∑ j ∈ range J, ((97 : ℝ) / 100) ^ j := by rw [Finset.mul_sum]
    _ ≤ K0 * (100 / 3) := mul_le_mul_of_nonneg_left (geom97_le J) (by unfold K0; positivity)
    _ < 1 / 10 ^ 6 := by rw [K0_bound.1]; exact K0_bound.2

/-- The cash admissibility predicate `4·196609·2^(j+H) < 3^j`. -/
def Cash (j H : ℕ) : Prop := 4 * 196609 * 2 ^ (j + H) < 3 ^ j

instance (j H : ℕ) : Decidable (Cash j H) := by unfold Cash; infer_instance

/-- Levels `j < 34` carry no cash-admissible word. -/
theorem levelSet_cash_eq_empty {j : ℕ} (hj : j < 34)
    (cls : ℕ → Finset ℕ → ZMod (2 * 3 ^ (j - 1))) : levelSet j Cash cls = ∅ := by
  unfold levelSet
  have : (range (j + 1)).filter (Cash j) = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    intro H _ hH
    exact absurd (cash_odd hH) (by omega)
  rw [this, Finset.biUnion_empty]

/-- Cash levels below `34` have measure `0`. -/
theorem levelMeasure_cash_eq_zero {j : ℕ} (hj : j < 34)
    (cls : ℕ → Finset ℕ → ZMod (2 * 3 ^ (j - 1))) : levelMeasure j Cash cls = 0 := by
  rw [levelMeasure, levelSet_cash_eq_empty hj, Finset.card_empty, Nat.cast_zero, zero_div]

/-- **Cash form.** Summed over all levels `j < J`, the residue measure of cash-admissible
receiver clocks is below `10⁻⁶`. -/
theorem cash_measure_sum_lt (cls : (j : ℕ) → ℕ → Finset ℕ → ZMod (2 * 3 ^ (j - 1))) (J : ℕ) :
    ∑ j ∈ range J, levelMeasure j Cash (cls j) < 1 / 10 ^ 6 := by
  have hP : ∀ j H, Cash j H → 5 * H + 95 < 3 * j := fun j H h => cash_halves h
  by_cases hJ : 34 ≤ J
  · rw [← Finset.sum_range_add_sum_Ico _ hJ]
    have h0 : ∑ j ∈ range 34, levelMeasure j Cash (cls j) = 0 :=
      Finset.sum_eq_zero fun j hj => levelMeasure_cash_eq_zero (mem_range.mp hj) (cls j)
    rw [h0, zero_add]
    exact measure_sum_lt Cash hP cls J
  · have h0 : ∑ j ∈ range J, levelMeasure j Cash (cls j) = 0 :=
      Finset.sum_eq_zero fun j hj =>
        levelMeasure_cash_eq_zero (by have := mem_range.mp hj; omega) (cls j)
    rw [h0]; norm_num

/-- **Countable union bound.** The full series over all levels converges and its sum is at
most `80 (3/8)^19 < 10⁻⁶`. -/
theorem cash_measure_tsum_le (cls : (j : ℕ) → ℕ → Finset ℕ → ZMod (2 * 3 ^ (j - 1))) :
    ∑' j, levelMeasure j Cash (cls j) ≤ 80 * (3 / 8) ^ 19 := by
  have hnn : ∀ j, 0 ≤ levelMeasure j Cash (cls j) := fun j => by
    unfold levelMeasure; positivity
  refine Real.tsum_le_of_sum_range_le hnn fun J => ?_
  have hP : ∀ j H, Cash j H → 5 * H + 95 < 3 * j := fun j H h => cash_halves h
  have hle : ∀ j ∈ range J, levelMeasure j Cash (cls j) ≤ K0 * (97 / 100) ^ j := by
    intro j _
    by_cases hj : 34 ≤ j
    · exact level_term_le j hj Cash (hP j) (cls j)
    · rw [levelMeasure_cash_eq_zero (by omega)]; unfold K0; positivity
  calc ∑ j ∈ range J, levelMeasure j Cash (cls j)
      ≤ ∑ j ∈ range J, K0 * (97 / 100) ^ j := Finset.sum_le_sum hle
    _ = K0 * ∑ j ∈ range J, ((97 : ℝ) / 100) ^ j := by rw [Finset.mul_sum]
    _ ≤ K0 * (100 / 3) := mul_le_mul_of_nonneg_left (geom97_le J) (by unfold K0; positivity)
    _ = 80 * (3 / 8) ^ 19 := K0_bound.1

end CashReceiverResidueMeasure
