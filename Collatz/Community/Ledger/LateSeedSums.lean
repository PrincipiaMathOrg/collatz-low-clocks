import Mathlib

/-!
# Elementary sums for the late upper inverse seed bound (n-35b14befd4)

Two estimates used by the seed bound of lean-5eed9ff20a4a.

* `disjoint_sum_le_three`: for pairwise disjoint finite sets `X q` of positive integers,
  `∑_q ∑_{x ∈ X q} x^(-3/2) ≤ 3`. With `X q` the positive `x` whose unique visit to 89 uses `q` odd
  shortcuts, this is `∑_q W_q ≤ 3`; in particular `W_q → 0`.
  It rests on `partial_sum`: `∑_{x=1}^N x^(-3/2) ≤ 3 - 2/√N` (telescoping `sqrt_step`).
* `word_sum`: for `M > 0`, summed over parity words of length `s ≤ S` with `a` odd letters and
  `3^a/2^s ≥ M`, the weights `3^(-a)` total at most `40 M^(-3/2)`, uniformly in `S`. The proof
  bounds the indicator by `(3^a/(M 2^s))^(3/2)`; the `a`-sum is then `r^s / (M √M)` with
  `r = (1+√3)/(2√2) ≤ 39/40`, and the geometric sum is at most `40`.

Here `x^(-3/2)` is written `1 / (x * √x)`. The route-level part of the note (the last affordable
state, the transfer of a `q`-odd prefix, and the class count mod `Q`) is not formalized here.
-/

namespace CollatzConjecture.LateSeedSums
open Finset

theorem sqrt_step (n : ℕ) (hn : 0 < n) :
    1 / (((n : ℝ) + 1) * √((n : ℝ) + 1)) ≤ 2 / √(n : ℝ) - 2 / √((n : ℝ) + 1) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have ha : 0 < √(n : ℝ) := Real.sqrt_pos.mpr hn'
  have hb : 0 < √((n : ℝ) + 1) := Real.sqrt_pos.mpr (by linarith)
  have ha2 : √(n : ℝ) ^ 2 = n := Real.sq_sqrt hn'.le
  have hb2 : √((n : ℝ) + 1) ^ 2 = (n : ℝ) + 1 := Real.sq_sqrt (by linarith)
  have hab : √(n : ℝ) ≤ √((n : ℝ) + 1) := Real.sqrt_le_sqrt (by linarith)
  set a := √(n : ℝ) with ha_def
  set b := √((n : ℝ) + 1) with hb_def
  have key : (b - a) * (b + a) = 1 := by nlinarith
  have h1 : a * b * (a + b) ≤ 2 * b ^ 3 := by
    nlinarith [mul_nonneg (mul_nonneg hb.le (sub_nonneg.mpr hab))
      (by positivity : (0 : ℝ) ≤ 2 * b + a)]
  rw [← hb2, div_sub_div _ _ (ne_of_gt ha) (ne_of_gt hb),
    div_le_div_iff₀ (by positivity) (by positivity)]
  calc 1 * (a * b) = (a * b * (a + b)) * (b - a) := by linear_combination (-(a * b)) * key
    _ ≤ (2 * b ^ 3) * (b - a) := mul_le_mul_of_nonneg_right h1 (sub_nonneg.mpr hab)
    _ = (2 * b - a * 2) * (b ^ 2 * b) := by ring

theorem partial_sum (N : ℕ) (hN : 1 ≤ N) :
    ∑ x ∈ Icc 1 N, 1 / ((x : ℝ) * √(x : ℝ)) ≤ 3 - 2 / √(N : ℝ) := by
  induction N, hN using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    rw [Finset.sum_Icc_succ_top (by omega)]
    have := sqrt_step n hn
    push_cast
    linarith

theorem sum_le_three (X : Finset ℕ) (hX : ∀ x ∈ X, 0 < x) :
    ∑ x ∈ X, 1 / ((x : ℝ) * √(x : ℝ)) ≤ 3 := by
  have hsub : X ⊆ Icc 1 (X.sup id + 1) := by
    intro x hx
    have h1 := hX x hx
    have h2 : x ≤ X.sup id := Finset.le_sup (f := id) hx
    rw [Finset.mem_Icc]
    omega
  calc ∑ x ∈ X, 1 / ((x : ℝ) * √(x : ℝ))
      ≤ ∑ x ∈ Icc 1 (X.sup id + 1), 1 / ((x : ℝ) * √(x : ℝ)) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun x _ _ => by positivity)
    _ ≤ 3 - 2 / √((X.sup id + 1 : ℕ) : ℝ) := partial_sum _ (by omega)
    _ ≤ 3 := by
        have : 0 ≤ 2 / √((X.sup id + 1 : ℕ) : ℝ) := by positivity
        linarith

/-- `∑_q W_q ≤ 3` for any pairwise disjoint family of finite sets of positive integers. -/
theorem disjoint_sum_le_three (I : Finset ℕ) (X : ℕ → Finset ℕ)
    (hd : Set.PairwiseDisjoint (↑I : Set ℕ) X) (hX : ∀ q ∈ I, ∀ x ∈ X q, 0 < x) :
    ∑ q ∈ I, ∑ x ∈ X q, 1 / ((x : ℝ) * √(x : ℝ)) ≤ 3 := by
  rw [← Finset.sum_biUnion hd]
  apply sum_le_three
  intro x hx
  rw [Finset.mem_biUnion] at hx
  obtain ⟨q, hq, hxq⟩ := hx
  exact hX q hq x hxq

/-- Words with `3^a / 2^s ≥ M` carry total weight `∑ 3^(-a) ≤ 40 M^(-3/2)`. -/
theorem word_sum (M : ℝ) (hM : 0 < M) (S : ℕ) :
    ∑ s ∈ range (S + 1), ∑ a ∈ range (s + 1),
      (if M * 2 ^ s ≤ (3 : ℝ) ^ a then (s.choose a : ℝ) / 3 ^ a else 0) ≤ 40 / (M * √M) := by
  have hc : 0 < √(3 : ℝ) := Real.sqrt_pos.mpr (by norm_num)
  have hd : 0 < √(2 : ℝ) := Real.sqrt_pos.mpr (by norm_num)
  have hm : 0 < √M := Real.sqrt_pos.mpr hM
  have hc2 : √(3 : ℝ) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hd2 : √(2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hm2 : √M ^ 2 = M := Real.sq_sqrt hM.le
  set c := √(3 : ℝ) with hc_def
  set d := √(2 : ℝ) with hd_def
  set m := √M with hm_def
  have hd3 : d ^ 3 = 2 * d := by
    have : d ^ 3 = d ^ 2 * d := by ring
    rw [this, hd2]
  have hm3 : M * m = m ^ 3 := by rw [← hm2]; ring
  have point : ∀ s a : ℕ, (if M * 2 ^ s ≤ (3 : ℝ) ^ a then (s.choose a : ℝ) / 3 ^ a else 0) ≤
      (s.choose a : ℝ) * c ^ a / ((2 * d) ^ s) / (M * m) := by
    intro s a
    have hC : (0 : ℝ) ≤ s.choose a := Nat.cast_nonneg _
    split_ifs with h
    · have e3 : (3 : ℝ) ^ a = (c ^ a) ^ 2 := by rw [← pow_mul, mul_comm, pow_mul, hc2]
      have e2 : (2 : ℝ) ^ s = (d ^ s) ^ 2 := by rw [← pow_mul, mul_comm, pow_mul, hd2]
      have h2d : (2 * d) ^ s = (d ^ s) ^ 3 := by rw [← hd3, ← pow_mul, ← pow_mul, mul_comm]
      have hX0 : 0 ≤ m * d ^ s := by positivity
      have hY0 : 0 ≤ c ^ a := by positivity
      have hsq : (m * d ^ s) ^ 2 ≤ (c ^ a) ^ 2 := by
        calc (m * d ^ s) ^ 2 = m ^ 2 * (d ^ s) ^ 2 := mul_pow _ _ _
          _ = M * 2 ^ s := by rw [hm2, ← e2]
          _ ≤ 3 ^ a := h
          _ = (c ^ a) ^ 2 := e3
      have key : m * d ^ s ≤ c ^ a := by nlinarith
      have key3 : (m * d ^ s) ^ 3 ≤ (c ^ a) ^ 3 := by gcongr
      rw [h2d, hm3, div_div, div_le_div_iff₀ (by positivity) (by positivity)]
      calc (s.choose a : ℝ) * ((d ^ s) ^ 3 * m ^ 3) = (s.choose a : ℝ) * (m * d ^ s) ^ 3 := by ring
        _ ≤ (s.choose a : ℝ) * (c ^ a) ^ 3 := mul_le_mul_of_nonneg_left key3 hC
        _ = (s.choose a : ℝ) * c ^ a * 3 ^ a := by rw [e3]; ring
    · positivity
  have hsum_a : ∀ s : ℕ, ∑ a ∈ range (s + 1), (s.choose a : ℝ) * c ^ a / ((2 * d) ^ s) / (M * m) =
      ((c + 1) / (2 * d)) ^ s / (M * m) := by
    intro s
    rw [← Finset.sum_div, ← Finset.sum_div, div_pow, add_pow]
    congr 2
    apply Finset.sum_congr rfl
    intro a _
    rw [one_pow, mul_one, mul_comm]
  set r := (c + 1) / (2 * d) with hr_def
  have hr0 : 0 ≤ r := by positivity
  have hcl : c ≤ 1733 / 1000 := by nlinarith
  have hdl : 1414 / 1000 ≤ d := by nlinarith
  have hr : r ≤ 39 / 40 := by
    rw [hr_def, div_le_iff₀ (by positivity)]
    nlinarith
  have hgeom : ∑ s ∈ range (S + 1), r ^ s ≤ 40 := by
    rw [geom_sum_eq (by linarith : r ≠ 1), div_le_iff_of_neg (by linarith : r - 1 < 0)]
    have := pow_nonneg hr0 (S + 1)
    linarith
  calc ∑ s ∈ range (S + 1), ∑ a ∈ range (s + 1),
        (if M * 2 ^ s ≤ (3 : ℝ) ^ a then (s.choose a : ℝ) / 3 ^ a else 0)
      ≤ ∑ s ∈ range (S + 1), ∑ a ∈ range (s + 1),
        (s.choose a : ℝ) * c ^ a / ((2 * d) ^ s) / (M * m) :=
        Finset.sum_le_sum (fun s _ => Finset.sum_le_sum (fun a _ => point s a))
    _ = ∑ s ∈ range (S + 1), r ^ s / (M * m) :=
        Finset.sum_congr rfl (fun s _ => hsum_a s)
    _ = (∑ s ∈ range (S + 1), r ^ s) / (M * m) := by rw [Finset.sum_div]
    _ ≤ 40 / (M * m) := div_le_div_of_nonneg_right hgeom (by positivity)

#print axioms disjoint_sum_le_three
#print axioms word_sum

end CollatzConjecture.LateSeedSums
