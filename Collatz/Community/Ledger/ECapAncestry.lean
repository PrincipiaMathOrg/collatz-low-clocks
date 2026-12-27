import Mathlib

/- E-cap ancestry + q>=14 residue targets (lean-908f7ed4d105, thinking-n).
Abstract only: L abstract real with stated hypotheses (intended
log2(3)-1, not identified); no census instantiation, alpha_f not citable.
Threshold hyps sharper than delegate 0.58<L<0.59: L<1,2/3,3/5 for d=2,3,4. -/

namespace ECapAncestry

theorem backward_le {L : ℝ} (hL : 0 ≤ L) {e : ℕ → ℝ} {a q : ℕ → ℕ}
    (hstep : ∀ i, e (i + 1) = e i + a i - L * q i)
    (ha : ∀ i, 1 ≤ a i) (hq : ∀ i, q i ≤ 13) :
    ∀ i k : ℕ, e i ≤ e (i + k) + k * (13 * L - 1) := by
  intro i k
  induction k with
  | zero => simp
  | succ k ih =>
    have h1 : e (i + k) ≤ e (i + k + 1) + (13 * L - 1) := by
      rw [hstep (i + k)]
      have hai : (1 : ℝ) ≤ a (i + k) := by exact_mod_cast ha (i + k)
      have hqi : (q (i + k) : ℝ) ≤ 13 := by exact_mod_cast hq (i + k)
      have hLq : L * q (i + k) ≤ L * 13 := mul_le_mul_of_nonneg_left hqi hL
      linarith
    have hcast : ((k + 1 : ℕ) : ℝ) = k + 1 := by push_cast; ring
    rw [show i + (k + 1) = i + k + 1 by ring, hcast]
    linarith

theorem parent_lt {L : ℝ} (hL : 0 ≤ L) {e : ℕ → ℝ} {a q : ℕ → ℕ}
    (hstep : ∀ i, e (i + 1) = e i + a i - L * q i)
    (ha : ∀ i, 1 ≤ a i) (hq : ∀ i, q i ≤ 13)
    {T : ℕ} (hT : 1 ≤ T) (heT : e T < 16) :
    e (T - 1) < 15 + 13 * L := by
  have h := hstep (T - 1)
  rw [show T - 1 + 1 = T by omega] at h
  have hai : (1 : ℝ) ≤ a (T - 1) := by exact_mod_cast ha (T - 1)
  have hqi : (q (T - 1) : ℝ) ≤ 13 := by exact_mod_cast hq (T - 1)
  have hLq : L * q (T - 1) ≤ L * 13 := mul_le_mul_of_nonneg_left hqi hL
  linarith

theorem cap_lemma {L : ℝ} (hL : 1 / 3 < L) {e : ℕ → ℝ} {a q : ℕ → ℕ}
    (hstep : ∀ i, e (i + 1) = e i + a i - L * q i)
    (ha : ∀ i, 1 ≤ a i) (hq : ∀ i, q i ≤ 13)
    {T i : ℕ} (hi : i < T) (heT : e T < 16) :
    e i < 15 + 16 * L + (T - 1 - i : ℕ) * (13 * L - 1) - 1 := by
  have hL0 : 0 ≤ L := by linarith
  have hpar := parent_lt hL0 hstep ha hq (by omega) heT
  have hback := backward_le hL0 hstep ha hq i (T - 1 - i)
  rw [show i + (T - 1 - i) = T - 1 by omega] at hback
  linarith

theorem parent_lt_of_lt_eight {L : ℝ} (hL : 0 ≤ L) {e : ℕ → ℝ}
    {a q : ℕ → ℕ}
    (hstep : ∀ i, e (i + 1) = e i + a i - L * q i)
    (ha : ∀ i, 1 ≤ a i) (hq : ∀ i, q i ≤ 13)
    {T : ℕ} (hT : 1 ≤ T) (heT : e T < 8) :
    e (T - 1) < 7 + 13 * L := by
  have h := hstep (T - 1)
  rw [show T - 1 + 1 = T by omega] at h
  have hai : (1 : ℝ) ≤ a (T - 1) := by exact_mod_cast ha (T - 1)
  have hqi : (q (T - 1) : ℝ) ≤ 13 := by exact_mod_cast hq (T - 1)
  have hLq : L * q (T - 1) ≤ L * 13 := mul_le_mul_of_nonneg_left hqi hL
  linarith

theorem cap_lemma_of_lt_eight {L : ℝ} (hL : 1 / 3 < L) {e : ℕ → ℝ}
    {a q : ℕ → ℕ}
    (hstep : ∀ i, e (i + 1) = e i + a i - L * q i)
    (ha : ∀ i, 1 ≤ a i) (hq : ∀ i, q i ≤ 13)
    {T i : ℕ} (hi : i < T) (heT : e T < 8) :
    e i < 7 + 16 * L + (T - 1 - i : ℕ) * (13 * L - 1) - 1 := by
  have hL0 : 0 ≤ L := by linarith
  have hpar := parent_lt_of_lt_eight hL0 hstep ha hq (by omega) heT
  have hback := backward_le hL0 hstep ha hq i (T - 1 - i)
  rw [show i + (T - 1 - i) = T - 1 by omega] at hback
  linarith

theorem threshold_one {L e : ℝ} (hL : 0 ≤ L) (he : 15 + 16 * L < e)
    {q : ℕ} (h : e + 1 - L * q < 16) : 17 ≤ q := by
  by_contra hq
  push_neg at hq
  have hq16 : (q : ℝ) ≤ 16 := by exact_mod_cast (by omega : q ≤ 16)
  have hprod : 0 ≤ L * (16 - q) := mul_nonneg hL (by linarith)
  nlinarith

theorem threshold_two {L e : ℝ} (hL : 0 ≤ L) (hL1 : L < 1)
    (he : 15 + 16 * L < e) {q : ℕ} (h : e + 2 - L * q < 16) : 18 ≤ q := by
  by_contra hq
  push_neg at hq
  have hq17 : (q : ℝ) ≤ 17 := by exact_mod_cast (by omega : q ≤ 17)
  have hprod : 0 ≤ L * (17 - q) := mul_nonneg hL (by linarith)
  nlinarith

theorem threshold_three {L e : ℝ} (hL : 0 ≤ L) (hL1 : L < 2 / 3)
    (he : 15 + 16 * L < e) {q : ℕ} (h : e + 3 - L * q < 16) : 20 ≤ q := by
  by_contra hq
  push_neg at hq
  have hq19 : (q : ℝ) ≤ 19 := by exact_mod_cast (by omega : q ≤ 19)
  have hprod : 0 ≤ L * (19 - q) := mul_nonneg hL (by linarith)
  nlinarith

theorem threshold_four {L e : ℝ} (hL : 0 ≤ L) (hL1 : L < 3 / 5)
    (he : 15 + 16 * L < e) {q : ℕ} (h : e + 4 - L * q < 16) : 22 ≤ q := by
  by_contra hq
  push_neg at hq
  have hq21 : (q : ℝ) ≤ 21 := by exact_mod_cast (by omega : q ≤ 21)
  have hprod : 0 ≤ L * (21 - q) := mul_nonneg hL (by linarith)
  nlinarith

theorem two_mul_eq_one_iff (V : ZMod 4782969) :
    2 * V = 1 ↔ V = 2391485 := by
  constructor
  · intro h
    have hinv : (2391485 : ZMod 4782969) * 2 = 1 := by decide
    calc V = 2391485 * (2 * V) := by
          rw [← mul_assoc, hinv, one_mul]
      _ = 2391485 := by rw [h, mul_one]
  · intro h
    rw [h]; decide

theorem eight_mul_eq_seven_iff (V : ZMod 4782969) :
    8 * V = 7 ↔ V = 597872 := by
  constructor
  · intro h
    have hinv : (4185098 : ZMod 4782969) * 8 = 1 := by decide
    have hV : V = 4185098 * 7 := by
      calc V = 4185098 * (8 * V) := by
            rw [← mul_assoc, hinv, one_mul]
        _ = 4185098 * 7 := by rw [h]
    rw [hV]; decide
  · intro h
    rw [h]; decide

theorem eight_mul_eq_five_iff (V : ZMod 4782969) :
    8 * V = 5 ↔ V = 1793614 := by
  constructor
  · intro h
    have hinv : (4185098 : ZMod 4782969) * 8 = 1 := by decide
    have hV : V = 4185098 * 5 := by
      calc V = 4185098 * (8 * V) := by
            rw [← mul_assoc, hinv, one_mul]
        _ = 4185098 * 5 := by rw [h]
    rw [hV]; decide
  · intro h
    rw [h]; decide

end ECapAncestry
