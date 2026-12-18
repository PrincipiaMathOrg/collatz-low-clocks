import Mathlib

/-!
# First failure of `R_j = 3^{o_j}/2^j` and the survivor count `G(u, δ)` (n-bade2ebf1c §§1–2)

(a) `first_failure`, `first_failure_ratio`: if `R_{j-1} > 1` and `R_j < 1`, where
`o_j = o_{j-1} + b` with `b ≤ 1`, then step `j` is even (`b = 0`) and `1/2 < R_j < 1`.
Only the last pre-failure value `R_{j-1} > 1` is used.

(b) `G p δ u = #{ω ∈ {0,1}^u : ∀ 1 ≤ l ≤ u, δ + o_l(ω) - p·l > 0}`.
* `G_zero` : `G p δ 0 = 1`.
* `G_full` : `p ≥ 0`, `δ > u·p` ⇒ `G = 2^u`.  At `δ = u·p` with `u ≥ 1` the all-even word gives
  `δ + S_u = 0`, so that word is out; the hypothesis must be strict.
* `G_mid` : `0 < p < 1`, `u ≥ 1`, `0 ≤ δ < u·p` ⇒ `1 ≤ G < 2^u` (all-odd in, all-even out).
* `G_two` : `0 < p < 2/3`, `u ≥ 3`, `δ ≥ 0` ⇒ `2 ≤ G` (the word `1^{u-1}0` is also in).
  The bound `1 < G` can fail for `u ≤ 2`: at `δ = 0`, `p = log₃ 2`, `G 1 = G 2 = 1`.
* `p_pos`, `p_lt` : `0 < log₃ 2 < 2/3`, so `G_mid`, `G_two` apply to `p = logb 3 2`.
-/

namespace CollatzConjecture.FirstFailureCriteria

open Real

theorem first_failure {o j b : ℕ} (hb : b ≤ 1) (hprev : 2 ^ j < 3 ^ o)
    (hnow : 3 ^ (o + b) < 2 ^ (j + 1)) : b = 0 ∧ 2 ^ j < 3 ^ (o + b) := by
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hb with rfl | rfl
  · exact ⟨rfl, hprev⟩
  · rw [pow_succ, pow_succ] at hnow
    omega

theorem first_failure_ratio {o j b : ℕ} (hb : b ≤ 1) (hprev : (1 : ℚ) < 3 ^ o / 2 ^ j)
    (hnow : (3 : ℚ) ^ (o + b) / 2 ^ (j + 1) < 1) :
    b = 0 ∧ (1 : ℚ) / 2 < 3 ^ (o + b) / 2 ^ (j + 1) := by
  have h1 : 2 ^ j < 3 ^ o := by
    have := (one_lt_div (by positivity)).mp hprev
    exact_mod_cast this
  have h2 : 3 ^ (o + b) < 2 ^ (j + 1) := by
    have := (div_lt_one (by positivity)).mp hnow
    exact_mod_cast this
  obtain ⟨rfl, h3⟩ := first_failure hb h1 h2
  refine ⟨rfl, ?_⟩
  have h4 : (2 : ℚ) ^ j < 3 ^ (o + 0) := by exact_mod_cast h3
  rw [lt_div_iff₀ (by positivity), pow_succ]
  linarith

/-- the `i`-th letter of a word of length `u` (`0` past the end) -/
def bit {u : ℕ} (ω : Fin u → Bool) (i : ℕ) : ℕ := if h : i < u then (ω ⟨i, h⟩).toNat else 0

/-- `o_l(ω)`: odd letters among the first `l` -/
def oc {u : ℕ} (ω : Fin u → Bool) (l : ℕ) : ℕ := ∑ i ∈ Finset.range l, bit ω i

def Good (p δ : ℝ) {u : ℕ} (ω : Fin u → Bool) : Prop :=
  ∀ l : ℕ, 1 ≤ l → l ≤ u → 0 < δ + ((oc ω l : ℝ) - p * l)

open Classical in
noncomputable def G (p δ : ℝ) (u : ℕ) : ℕ :=
  (Finset.univ.filter (fun ω : Fin u → Bool => Good p δ ω)).card

theorem oc_prefix {u l : ℕ} {ω : Fin u → Bool} (hl : l ≤ u)
    (h : ∀ i : Fin u, i.val < l → ω i = true) : oc ω l = l := by
  unfold oc
  rw [Finset.sum_congr rfl (g := fun _ => 1)]
  · simp
  · intro i hi
    have hi' := Finset.mem_range.mp hi
    have hu : i < u := lt_of_lt_of_le hi' hl
    simp [bit, hu, h ⟨i, hu⟩ hi']

theorem oc_false {u l : ℕ} : oc (fun _ : Fin u => false) l = 0 := by
  unfold oc
  apply Finset.sum_eq_zero
  intro i _
  unfold bit
  split_ifs <;> simp

theorem good_true {p δ : ℝ} {u : ℕ} (hp1 : p < 1) (hδ0 : 0 ≤ δ) :
    Good p δ (fun _ : Fin u => true) := by
  intro l h1 hl
  rw [oc_prefix hl (fun _ _ => rfl)]
  have : (1 : ℝ) ≤ l := by exact_mod_cast h1
  nlinarith

theorem G_zero (p δ : ℝ) : G p δ 0 = 1 := by
  classical
  unfold G
  have h : ∀ ω : Fin 0 → Bool, Good p δ ω := fun _ _ h1 h2 => absurd (h1.trans h2) (by norm_num)
  simp [h]

theorem G_full {p δ : ℝ} {u : ℕ} (hp : 0 ≤ p) (hδ : (u : ℝ) * p < δ) : G p δ u = 2 ^ u := by
  classical
  unfold G
  rw [Finset.filter_true_of_mem]
  · simp
  · intro ω _ l _ hl
    have h1 : (l : ℝ) * p ≤ u * p := mul_le_mul_of_nonneg_right (by exact_mod_cast hl) hp
    have h2 : (0 : ℝ) ≤ oc ω l := Nat.cast_nonneg _
    nlinarith

theorem G_mid {p δ : ℝ} {u : ℕ} (hp1 : p < 1) (hu : 1 ≤ u) (hδ0 : 0 ≤ δ)
    (hδ : δ < u * p) : 1 ≤ G p δ u ∧ G p δ u < 2 ^ u := by
  classical
  have hin := good_true (u := u) hp1 hδ0
  have hout : ¬ Good p δ (fun _ : Fin u => false) := by
    intro h
    have := h u hu le_rfl
    rw [oc_false] at this
    push_cast at this
    linarith
  constructor
  · unfold G
    exact Finset.card_pos.mpr ⟨_, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hin⟩⟩
  · unfold G
    calc _ < (Finset.univ : Finset (Fin u → Bool)).card :=
          Finset.card_lt_card (Finset.filter_ssubset.mpr ⟨_, Finset.mem_univ _, hout⟩)
      _ = 2 ^ u := by simp

/-- the word `1^{v}0` of length `v + 1` -/
def nearOdd (v : ℕ) : Fin (v + 1) → Bool := fun i => decide (i.val < v)

theorem G_two {p δ : ℝ} {u : ℕ} (hp : p < 2 / 3) (hu : 3 ≤ u) (hδ0 : 0 ≤ δ) :
    2 ≤ G p δ u := by
  classical
  obtain ⟨v, rfl⟩ : ∃ v, u = v + 1 := ⟨u - 1, by omega⟩
  have hw : ∀ l, l ≤ v → oc (nearOdd v) l = l := fun l hl =>
    oc_prefix (by omega) (fun i hi => by simp only [nearOdd, decide_eq_true_eq]; omega)
  have hwu : oc (nearOdd v) (v + 1) = v := by
    have h := hw v le_rfl
    unfold oc at h ⊢
    rw [Finset.sum_range_succ, h]
    simp [bit, nearOdd]
  have hin1 := good_true (u := v + 1) (by linarith : p < 1) hδ0
  have hin2 : Good p δ (nearOdd v) := by
    intro l h1 hl
    rcases Nat.lt_or_ge l (v + 1) with hlt | hge
    · rw [hw l (by omega)]
      have : (1 : ℝ) ≤ l := by exact_mod_cast h1
      nlinarith
    · obtain rfl : l = v + 1 := by omega
      rw [hwu]
      push_cast
      have : (2 : ℝ) ≤ v := by exact_mod_cast (by omega : 2 ≤ v)
      nlinarith
  have hne : (fun _ : Fin (v + 1) => true) ≠ nearOdd v := by
    intro h
    have := congrFun h ⟨v, by omega⟩
    simp [nearOdd] at this
  unfold G
  exact Finset.one_lt_card.mpr ⟨_, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hin1⟩, _,
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hin2⟩, hne⟩

theorem p_pos : 0 < logb 3 2 := logb_pos (by norm_num) (by norm_num)

theorem p_lt : logb 3 2 < 2 / 3 := by
  have h3 : 0 < log 3 := log_pos (by norm_num)
  have key := log_lt_log (by norm_num) (show (2 : ℝ) ^ 3 < 3 ^ 2 by norm_num)
  rw [log_pow, log_pow] at key
  push_cast at key
  rw [logb, div_lt_iff₀ h3]
  linarith

end CollatzConjecture.FirstFailureCriteria
