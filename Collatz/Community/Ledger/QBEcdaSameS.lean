import Mathlib
import Collatz.Community.Ledger.SharpFourPhaseFiveOrders

/-!
# ECDA same-`s` elimination in the Q(B) four-letter step model

Step model `SharpFourPhaseSeq.qstep` (`A : v ↦ (v-2)/2`, `C : v ↦ (v+c)/2`,
`D : v ↦ (3v+c)/2`, `E : v ↦ (3v-2)/2`, run from `v = 0` by `qbeta`), block orders
`o3 = DEAC`, `o4 = EACD`, `o5 = ECDA` from `SharpFourPhaseFiveOrders` (arguments: counts
of `A, C, D, E`). Write `X = (1/2)^a`, `Y = (1/2)^g`, `U = (3/2)^d`, `V = (3/2)^e`.

* `eacd_sub_ecda`: `EACD - ECDA = (1 - X) * (c * (2U - UY - 1) + 2 * (1 - UY))`,
  independent of `e`;
* `weighted_ecda`: `(1 - X) (DEAC - ECDA) + X (EACD - ECDA)
     = (1 - X) ((U - 1) X Y ((c + 2) V - 4) + (c + 2) (1 - Y))`;
* `ecda_le_max_of_four_le`: if `4 ≤ (c + 2) V` then `ECDA ≤ max DEAC EACD` (all counts);
* `ecda_le_max_same_s`: in particular for `c ≥ -2/9` and `e ≥ 2`;
* `ecda_le_eacd_of_mul_le_one`: for `0 ≤ c` and `U Y ≤ 1`, `ECDA ≤ EACD`.

So ECDA is never the strict maximum of the four non-CDEA orders at the same counts once
`e ≥ 2`, for every `δ` and every `c ≥ -2/9`. The cases `e ∈ {0, 1}` are not covered here.
Q(B), ChartAsk and the Collatz statements are NOT established here.
-/

namespace CollatzConjecture.QBEcdaSameS

open SharpFourPhaseSeq SharpFourPhaseFiveOrders

theorem qbeta_o345 (c : ℝ) (a g d e : ℕ) :
    qbeta c (o3 a g d e) = ((((1 - (3/2:ℝ)^d) * (-c)) * (3/2:ℝ)^e + (1 - (3/2:ℝ)^e) * 2)
        * (1/2:ℝ)^a + (1 - (1/2:ℝ)^a) * (-2)) * (1/2:ℝ)^g + (1 - (1/2:ℝ)^g) * c ∧
    qbeta c (o4 a g d e) = ((((1 - (3/2:ℝ)^e) * 2) * (1/2:ℝ)^a + (1 - (1/2:ℝ)^a) * (-2))
        * (1/2:ℝ)^g + (1 - (1/2:ℝ)^g) * c) * (3/2:ℝ)^d + (1 - (3/2:ℝ)^d) * (-c) ∧
    qbeta c (o5 a g d e) = ((((1 - (3/2:ℝ)^e) * 2) * (1/2:ℝ)^g + (1 - (1/2:ℝ)^g) * c)
        * (3/2:ℝ)^d + (1 - (3/2:ℝ)^d) * (-c)) * (1/2:ℝ)^a + (1 - (1/2:ℝ)^a) * (-2) := by
  refine ⟨?_, ?_, ?_⟩ <;>
  · simp only [o3, o4, o5, SharpFourPhaseFiveOrders.qbeta_append, qbeta_blk, slope_append,
      slope_blk, mult, fix]
    ring

/-- `EACD - ECDA`, independent of the `E` count. -/
theorem eacd_sub_ecda (c : ℝ) (a g d e : ℕ) :
    qbeta c (o4 a g d e) - qbeta c (o5 a g d e)
      = (1 - (1/2:ℝ)^a) * (c * (2 * (3/2:ℝ)^d - (3/2:ℝ)^d * (1/2:ℝ)^g - 1)
          + 2 * (1 - (3/2:ℝ)^d * (1/2:ℝ)^g)) := by
  obtain ⟨-, h4, h5⟩ := qbeta_o345 c a g d e
  rw [h4, h5]; ring

/-- Weighted identity for the two same-`s` partners of ECDA. -/
theorem weighted_ecda (c : ℝ) (a g d e : ℕ) :
    (1 - (1/2:ℝ)^a) * (qbeta c (o3 a g d e) - qbeta c (o5 a g d e))
      + (1/2:ℝ)^a * (qbeta c (o4 a g d e) - qbeta c (o5 a g d e))
      = (1 - (1/2:ℝ)^a) * (((3/2:ℝ)^d - 1) * (1/2:ℝ)^a * (1/2:ℝ)^g
          * ((c + 2) * (3/2:ℝ)^e - 4) + (c + 2) * (1 - (1/2:ℝ)^g)) := by
  obtain ⟨h3, h4, h5⟩ := qbeta_o345 c a g d e
  rw [h3, h4, h5]; ring

/-- **ECDA elimination at the same counts.** If `4 ≤ (c + 2) (3/2)^e` then ECDA is at
most the larger of DEAC and EACD with the same counts. -/
theorem ecda_le_max_of_four_le {c : ℝ} (a g d e : ℕ) (h4 : 4 ≤ (c + 2) * (3/2:ℝ)^e) :
    qbeta c (o5 a g d e) ≤ max (qbeta c (o3 a g d e)) (qbeta c (o4 a g d e)) := by
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · have h := eacd_sub_ecda c 0 g d e
    simp only [pow_zero, sub_self, zero_mul] at h
    exact le_trans (by linarith) (le_max_right _ _)
  · have hX0 : 0 < (1/2:ℝ)^a := by positivity
    have hX1 : (1/2:ℝ)^a < 1 := pow_lt_one₀ (by norm_num) (by norm_num) (by omega)
    have hU : 1 ≤ (3/2:ℝ)^d := one_le_pow₀ (by norm_num)
    have hY0 : 0 < (1/2:ℝ)^g := by positivity
    have hY1 : (1/2:ℝ)^g ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have hc : 0 ≤ c + 2 := by
      by_contra hneg0
      have hneg := lt_of_not_ge hneg0
      have : (c + 2) * (3/2:ℝ)^e ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg hneg.le (by positivity)
      linarith
    have hW : 0 ≤ ((3/2:ℝ)^d - 1) * (1/2:ℝ)^a * (1/2:ℝ)^g * ((c + 2) * (3/2:ℝ)^e - 4)
        + (c + 2) * (1 - (1/2:ℝ)^g) := by
      have t1 : 0 ≤ ((3/2:ℝ)^d - 1) * (1/2:ℝ)^a * (1/2:ℝ)^g * ((c + 2) * (3/2:ℝ)^e - 4) := by
        apply mul_nonneg (mul_nonneg (mul_nonneg (by linarith) hX0.le) hY0.le) (by linarith)
      have t2 : 0 ≤ (c + 2) * (1 - (1/2:ℝ)^g) := mul_nonneg hc (by linarith)
      linarith
    have hw := weighted_ecda c a g d e
    by_contra hlt0
    have hlt := lt_of_not_ge hlt0
    have l3 : qbeta c (o3 a g d e) - qbeta c (o5 a g d e) < 0 := by
      have := le_max_left (qbeta c (o3 a g d e)) (qbeta c (o4 a g d e)); linarith
    have l4 : qbeta c (o4 a g d e) - qbeta c (o5 a g d e) < 0 := by
      have := le_max_right (qbeta c (o3 a g d e)) (qbeta c (o4 a g d e)); linarith
    have : (1 - (1/2:ℝ)^a) * (qbeta c (o3 a g d e) - qbeta c (o5 a g d e))
        + (1/2:ℝ)^a * (qbeta c (o4 a g d e) - qbeta c (o5 a g d e)) < 0 := by
      have p1 : (1 - (1/2:ℝ)^a) * (qbeta c (o3 a g d e) - qbeta c (o5 a g d e)) < 0 :=
        mul_neg_of_pos_of_neg (by linarith) l3
      have p2 : (1/2:ℝ)^a * (qbeta c (o4 a g d e) - qbeta c (o5 a g d e)) < 0 :=
        mul_neg_of_pos_of_neg hX0 l4
      linarith
    rw [hw] at this
    have : 0 ≤ (1 - (1/2:ℝ)^a) * (((3/2:ℝ)^d - 1) * (1/2:ℝ)^a * (1/2:ℝ)^g
          * ((c + 2) * (3/2:ℝ)^e - 4) + (c + 2) * (1 - (1/2:ℝ)^g)) :=
      mul_nonneg (by linarith) hW
    linarith

/-- For `c ≥ -2/9` and at least two `E` steps, ECDA is beaten by DEAC or EACD with the
same counts (any `a`, `g`, `d`). -/
theorem ecda_le_max_same_s {c : ℝ} (hc : -2 / 9 ≤ c) (a g d : ℕ) {e : ℕ} (he : 2 ≤ e) :
    qbeta c (o5 a g d e) ≤ max (qbeta c (o3 a g d e)) (qbeta c (o4 a g d e)) := by
  apply ecda_le_max_of_four_le
  have h : (9/4:ℝ) ≤ (3/2:ℝ)^e := by
    calc (9/4:ℝ) = (3/2)^2 := by norm_num
      _ ≤ (3/2:ℝ)^e := pow_le_pow_right₀ (by norm_num) he
  have : 0 ≤ c + 2 := by linarith
  nlinarith

/-- The threshold `-2/9` is where `(c + 2) (3/2)^2 = 4`. -/
theorem four_le_iff_two (c : ℝ) : 4 ≤ (c + 2) * (3/2:ℝ)^2 ↔ -2 / 9 ≤ c := by
  constructor <;> intro h <;> nlinarith

/-- With `0 ≤ c` and `U Y ≤ 1`, ECDA is beaten by EACD alone. -/
theorem ecda_le_eacd_of_mul_le_one {c : ℝ} (hc : 0 ≤ c) (a g d e : ℕ)
    (h : (3/2:ℝ)^d * (1/2:ℝ)^g ≤ 1) :
    qbeta c (o5 a g d e) ≤ qbeta c (o4 a g d e) := by
  have hd := eacd_sub_ecda c a g d e
  have hU : 1 ≤ (3/2:ℝ)^d := one_le_pow₀ (by norm_num)
  have hX : (1/2:ℝ)^a ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hin : 0 ≤ c * (2 * (3/2:ℝ)^d - (3/2:ℝ)^d * (1/2:ℝ)^g - 1)
      + 2 * (1 - (3/2:ℝ)^d * (1/2:ℝ)^g) := by
    have : 0 ≤ 2 * (3/2:ℝ)^d - (3/2:ℝ)^d * (1/2:ℝ)^g - 1 := by linarith
    have := mul_nonneg hc this
    linarith
  have := mul_nonneg (show (0:ℝ) ≤ 1 - (1/2:ℝ)^a by linarith) hin
  linarith

end CollatzConjecture.QBEcdaSameS
