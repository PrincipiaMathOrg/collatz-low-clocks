import Mathlib
import Collatz.Community.Ledger.TowerPurchaseLemmas

/- Tower purchase price identity + D >= 2^21 + word N formula
(lean-035e8931ff2b, source n-7f3675369c). Abstract hypotheses explicit;
no census constants beyond K = 729 * 959 from the delegate. -/

namespace TowerPriceD21

open CollatzConjecture.TowerPurchaseLemmas

/-- Price identity: `3^{a1-b1} 2^{q1-p1} (27/8)^m = (3/2)^E 2^{beta-alpha}`
with `E = a1 + 3m - b1`, `alpha = p1 - a1`, `beta = q1 - b1` (integers). -/
theorem price_identity (a1 b1 p1 q1 m : ℕ) :
    (3 : ℚ) ^ ((a1 : ℤ) - b1) * (2 : ℚ) ^ ((q1 : ℤ) - p1) * (27 / 8 : ℚ) ^ m
      = (3 / 2 : ℚ) ^ ((a1 : ℤ) + 3 * m - b1)
        * (2 : ℚ) ^ (((q1 : ℤ) - b1) - ((p1 : ℤ) - a1)) := by
  have h27 : (27 / 8 : ℚ) ^ m = (3 : ℚ) ^ (3 * m) / (2 : ℚ) ^ (3 * m) := by
    rw [div_pow, show (27 : ℚ) = 3 ^ 3 by norm_num,
      show (8 : ℚ) = 2 ^ 3 by norm_num, ← pow_mul, ← pow_mul]
  have h3 : (3 : ℚ) ^ ((a1 : ℤ) - b1) * (3 : ℚ) ^ (3 * m)
      = (3 : ℚ) ^ ((a1 : ℤ) + 3 * m - b1) := by
    rw [← zpow_natCast (3 : ℚ) (3 * m),
      ← zpow_add₀ (by norm_num : (3 : ℚ) ≠ 0)]
    congr 1
    push_cast
    ring
  have h2 : (2 : ℚ) ^ ((q1 : ℤ) - p1) / (2 : ℚ) ^ (3 * m)
      = (2 : ℚ) ^ (((q1 : ℤ) - b1) - ((p1 : ℤ) - a1))
        / (2 : ℚ) ^ ((a1 : ℤ) + 3 * m - b1) := by
    rw [← zpow_natCast (2 : ℚ) (3 * m),
      ← zpow_sub₀ (by norm_num : (2 : ℚ) ≠ 0),
      ← zpow_sub₀ (by norm_num : (2 : ℚ) ≠ 0)]
    congr 1
    push_cast
    ring
  calc (3 : ℚ) ^ ((a1 : ℤ) - b1) * (2 : ℚ) ^ ((q1 : ℤ) - p1) * (27 / 8 : ℚ) ^ m
      = ((3 : ℚ) ^ ((a1 : ℤ) - b1) * (3 : ℚ) ^ (3 * m))
        * ((2 : ℚ) ^ ((q1 : ℤ) - p1) / (2 : ℚ) ^ (3 * m)) := by
        rw [h27]; ring
    _ = (3 : ℚ) ^ ((a1 : ℤ) + 3 * m - b1)
        * ((2 : ℚ) ^ (((q1 : ℤ) - b1) - ((p1 : ℤ) - a1))
          / (2 : ℚ) ^ ((a1 : ℤ) + 3 * m - b1)) := by rw [h3, h2]
    _ = (3 / 2 : ℚ) ^ ((a1 : ℤ) + 3 * m - b1)
        * (2 : ℚ) ^ (((q1 : ℤ) - b1) - ((p1 : ℤ) - a1)) := by
        rw [div_zpow]; ring

/-- Integer form of the price bound for `E ≥ 0`, `e = E.toNat`:
`K * 3^e * 2^beta ≤ 2^{e+alpha}`. -/
theorem price_bound_nonneg {alpha beta : ℕ} {E : ℤ} (hE : 0 ≤ E)
    (hprice : (3 / 2 : ℚ) ^ E * (2 : ℚ) ^ ((beta : ℤ) - alpha)
      ≤ 1 / (729 * 959)) :
    729 * 959 * 3 ^ E.toNat * 2 ^ beta ≤ 2 ^ (E.toNat + alpha) := by
  set e := E.toNat with he
  have hEe : E = (e : ℤ) := by rw [he]; exact (Int.toNat_of_nonneg hE).symm
  rw [hEe, zpow_natCast, div_pow, zpow_sub₀ (by norm_num : (2 : ℚ) ≠ 0),
    zpow_natCast, zpow_natCast, div_mul_div_comm] at hprice
  have hden : (0 : ℚ) < (2 : ℚ) ^ e * (2 : ℚ) ^ alpha := by positivity
  rw [div_le_iff₀ hden] at hprice
  have hpow : (2 : ℚ) ^ e * (2 : ℚ) ^ alpha = (2 : ℚ) ^ (e + alpha) := by
    rw [← pow_add]
  have hpos : (0 : ℚ) < 729 * 959 := by norm_num
  have hmul := mul_le_mul_of_nonneg_left hprice hpos.le
  have h1 : (729 * 959 : ℚ) * (3 ^ e * 2 ^ beta) ≤ (2 : ℚ) ^ (e + alpha) := by
    rw [← hpow]
    calc (729 * 959 : ℚ) * (3 ^ e * 2 ^ beta)
        ≤ (729 * 959) * (1 / (729 * 959) * ((2 : ℚ) ^ e * 2 ^ alpha)) := hmul
      _ = (2 : ℚ) ^ e * 2 ^ alpha := by
          rw [← mul_assoc, mul_one_div_cancel (by norm_num), one_mul]
  have hK : ((729 * 959 * 3 ^ e * 2 ^ beta : ℕ) : ℚ)
      ≤ (2 : ℚ) ^ (e + alpha) := by
    have hcast : ((729 * 959 * 3 ^ e * 2 ^ beta : ℕ) : ℚ)
        = (729 * 959 : ℚ) * (3 ^ e * 2 ^ beta) := by push_cast; ring
    rw [hcast]; exact h1
  exact_mod_cast hK

/-- Integer form of the price bound for `E < 0`, `f = (-E).toNat`:
`K * 2^{f+beta} ≤ 3^f * 2^alpha`. -/
theorem price_bound_neg {alpha beta : ℕ} {E : ℤ} (hE : E < 0)
    (hprice : (3 / 2 : ℚ) ^ E * (2 : ℚ) ^ ((beta : ℤ) - alpha)
      ≤ 1 / (729 * 959)) :
    729 * 959 * 2 ^ ((-E).toNat + beta) ≤ 3 ^ (-E).toNat * 2 ^ alpha := by
  set f := (-E).toNat with hf
  have hEe : E = -(f : ℤ) := by
    rw [hf, Int.toNat_of_nonneg (by omega : 0 ≤ -E)]; ring
  rw [hEe, zpow_neg, zpow_natCast, div_pow, inv_div,
    zpow_sub₀ (by norm_num : (2 : ℚ) ≠ 0),
    zpow_natCast, zpow_natCast] at hprice
  -- hprice : (2^f / 3^f) * (2^beta / 2^alpha) ≤ 1 / K
  rw [div_mul_div_comm] at hprice
  have hden : (0 : ℚ) < (3 : ℚ) ^ f * (2 : ℚ) ^ alpha := by positivity
  rw [div_le_iff₀ hden] at hprice
  have hpow : (2 : ℚ) ^ f * (2 : ℚ) ^ beta = (2 : ℚ) ^ (f + beta) := by
    rw [← pow_add]
  have hpos : (0 : ℚ) < 729 * 959 := by norm_num
  have hmul := mul_le_mul_of_nonneg_left hprice hpos.le
  have h1 : (729 * 959 : ℚ) * ((2 : ℚ) ^ f * 2 ^ beta)
      ≤ (3 : ℚ) ^ f * 2 ^ alpha :=
    calc (729 * 959 : ℚ) * ((2 : ℚ) ^ f * 2 ^ beta)
        ≤ (729 * 959) * (1 / (729 * 959) * ((3 : ℚ) ^ f * 2 ^ alpha)) := hmul
      _ = (3 : ℚ) ^ f * 2 ^ alpha := by
          rw [← mul_assoc, mul_one_div_cancel (by norm_num), one_mul]
  have hK : ((729 * 959 * 2 ^ (f + beta) : ℕ) : ℚ)
      ≤ ((3 ^ f * 2 ^ alpha : ℕ) : ℚ) := by
    have hcast1 : ((729 * 959 * 2 ^ (f + beta) : ℕ) : ℚ)
        = (729 * 959 : ℚ) * ((2 : ℚ) ^ f * 2 ^ beta) := by
      push_cast; rw [← hpow]; ring
    have hcast2 : ((3 ^ f * 2 ^ alpha : ℕ) : ℚ)
        = (3 : ℚ) ^ f * 2 ^ alpha := by push_cast; ring
    rw [hcast1, hcast2]; exact h1
  exact_mod_cast hK

/-- Admissible tower purchase density: price `≤ 1/(729*959)`, `2^p1 ∣ D`,
`alpha ≤ p1`, and `E < 2 → 3^{2-E} ∣ D` force `D ≥ 2^21`. -/
theorem D_ge_two_pow_21 {alpha beta p1 D : ℕ} {E : ℤ} (hD : 0 < D)
    (hprice : (3 / 2 : ℚ) ^ E * (2 : ℚ) ^ ((beta : ℤ) - alpha)
      ≤ 1 / (729 * 959))
    (hdvd : 2 ^ p1 ∣ D) (hp : alpha ≤ p1)
    (h3 : E < 2 → 3 ^ (2 - E).toNat ∣ D) :
    2 ^ 21 ≤ D := by
  have h2alpha : 2 ^ alpha ∣ D :=
    dvd_trans (pow_dvd_pow 2 hp) hdvd
  by_cases hE2 : 2 ≤ E
  · -- alpha ≥ 21 from the integer price bound
    have hbound := price_bound_nonneg (by omega) hprice
    set e := E.toNat with he
    have he2 : 2 ≤ e := by rw [he]; omega
    have halpha : 21 ≤ alpha := by
      by_contra hlt
      push_neg at hlt
      obtain ⟨f, hf⟩ : ∃ f, e = 2 + f := ⟨e - 2, by omega⟩
      rw [hf] at hbound
      have h1 : 729 * 959 * 9 * 3 ^ f ≤ 2 ^ 22 * 3 ^ f := by
        calc 729 * 959 * 9 * 3 ^ f
            ≤ (729 * 959 * 9 * 3 ^ f) * 2 ^ beta :=
              Nat.le_mul_of_pos_right _ (pow_pos (by norm_num) beta)
          _ = 729 * 959 * 3 ^ (2 + f) * 2 ^ beta := by
              rw [pow_add]; ring
          _ ≤ 2 ^ (2 + f + alpha) := hbound
          _ = 2 ^ 2 * 2 ^ f * 2 ^ alpha := by
              rw [pow_add, pow_add]
          _ ≤ 2 ^ 2 * 3 ^ f * 2 ^ 20 :=
              Nat.mul_le_mul
                (Nat.mul_le_mul le_rfl
                  (Nat.pow_le_pow_left (by norm_num) f))
                (pow_le_pow_right₀ (by norm_num : (1 : ℕ) ≤ 2) (by omega))
          _ = 2 ^ 22 * 3 ^ f := by ring
      have h2 : 729 * 959 * 9 ≤ 2 ^ 22 :=
        Nat.le_of_mul_le_mul_right h1 (pow_pos (by norm_num) f)
      norm_num at h2
    exact Nat.le_of_dvd hD (dvd_trans (pow_dvd_pow 2 halpha) h2alpha)
  · -- E < 2: factor 2^alpha * 3^{2-E} divides D and is ≥ 2^21
    push_neg at hE2
    have hfact_dvd : 2 ^ alpha * 3 ^ (2 - E).toNat ∣ D :=
      Nat.Coprime.mul_dvd_of_dvd_of_dvd
        (((by decide : Nat.Coprime 2 3).pow_left alpha).pow_right _)
        h2alpha (h3 hE2)
    have hfact_ge : 2 ^ 21 ≤ 2 ^ alpha * 3 ^ (2 - E).toNat := by
      by_cases hE0 : 0 ≤ E
      · have hbound := price_bound_nonneg hE0 hprice
        have he : E.toNat = 0 ∨ E.toNat = 1 := by omega
        rcases he with he | he
        · have hE' : E = 0 := by omega
          rw [hE'] at hbound ⊢
          simp only [Int.toNat_zero, pow_zero, mul_one, zero_add] at hbound
          have h2a : 729 * 959 ≤ 2 ^ alpha :=
            le_trans (Nat.le_mul_of_pos_right _ (pow_pos (by norm_num) beta))
              hbound
          calc 2 ^ 21 ≤ 729 * 959 * 9 := by norm_num
            _ ≤ 2 ^ alpha * 3 ^ (2 : ℤ).toNat :=
                Nat.mul_le_mul_right 9 h2a
        · have hE' : E = 1 := by omega
          rw [hE'] at hbound ⊢
          rw [show (2 - (1 : ℤ)).toNat = 1 by norm_num, pow_one]
          have hbound' : 729 * 959 * 3 * 2 ^ beta ≤ 2 ^ (1 + alpha) := by
            simpa using hbound
          have h1 : 729 * 959 * 3 ≤ 2 ^ (1 + alpha) :=
            le_trans (Nat.le_mul_of_pos_right _ (pow_pos (by norm_num) beta))
              hbound'
          rw [pow_add] at h1
          simp only [pow_one] at h1
          nlinarith [h1]
      · push_neg at hE0
        have hbound := price_bound_neg hE0 hprice
        set f := (-E).toNat with hf
        have h2E : (2 - E).toNat = 2 + f := by
          rw [hf]; omega
        rw [h2E, pow_add]
        calc 2 ^ 21 ≤ 729 * 959 * 9 := by norm_num
          _ ≤ 729 * 959 * 9 * 2 ^ (f + beta) :=
              Nat.le_mul_of_pos_right _ (pow_pos (by norm_num) _)
          _ = 9 * (729 * 959 * 2 ^ (f + beta)) := by ring
          _ ≤ 9 * (3 ^ f * 2 ^ alpha) := Nat.mul_le_mul_left 9 hbound
          _ = 2 ^ alpha * (3 ^ 2 * 3 ^ f) := by ring
    exact le_trans hfact_ge (Nat.le_of_dvd hD hfact_dvd)

/-- The word numerator `N`: even position `i` contributes
`3^{odd count after i} * 2^i`. -/
def wordN : List Bool → ℕ
  | [] => 0
  | false :: w => 3 ^ (w.count true) + 2 * wordN w
  | true :: w => 2 * wordN w

/-- Affine form of the deviation: `dev w e = N/2^p + (3^{odds}/2^p) e`. -/
theorem dev_eq (w : List Bool) (e : ℚ) :
    dev w e = wordN w / 2 ^ w.length
      + (3 ^ (w.count true) : ℚ) / 2 ^ w.length * e := by
  induction w generalizing e with
  | nil => simp [dev, wordN]
  | cons b w ih =>
    cases b
    · simp only [dev, Bool.false_eq_true, Bool.true_eq_false, ite_false, List.length_cons,
        wordN]
      have hcount : (false :: w).count true = w.count true := by
        simp [List.count_cons]
      rw [hcount, ih]
      have h2 : (2 : ℚ) ^ (w.length + 1) = 2 * 2 ^ w.length := by
        rw [pow_succ]; ring
      rw [h2]
      push_cast
      field_simp
      ring
    · simp only [dev, ite_true, List.length_cons, wordN]
      have hcount : (true :: w).count true = w.count true + 1 := by
        simp [List.count_cons]
      rw [hcount, ih]
      have h2 : (2 : ℚ) ^ (w.length + 1) = 2 * 2 ^ w.length := by
        rw [pow_succ]; ring
      rw [h2]
      push_cast
      rw [pow_succ]
      field_simp

/-- `word w (-1) + 1 = wordN w / 2^p`; hence the `N` of `word_neg_one`
equals `wordN w`. -/
theorem word_neg_one_eq (w : List Bool) :
    word w (-1) + 1 = wordN w / 2 ^ w.length := by
  have h := word_dev w 0
  simp only [add_zero] at h
  rw [h, dev_eq]
  simp

theorem word_neg_one_unique (w : List Bool) {N : ℕ}
    (hN : word w (-1) + 1 = N / 2 ^ w.length) : N = wordN w := by
  rw [word_neg_one_eq] at hN
  have hpos : (0 : ℚ) < 2 ^ w.length := by positivity
  have h := congrArg (· * (2 ^ w.length : ℚ)) hN
  simp only [div_mul_cancel₀ _ (ne_of_gt hpos)] at h
  exact_mod_cast h.symm

/-- Sum formula: `wordN w = ∑_{even i} 3^{odd count after i} 2^i`. -/
theorem wordN_eq_sum (w : List Bool) :
    wordN w = ∑ i ∈ Finset.range w.length,
      if w[i]? = some false
        then 3 ^ ((w.drop (i + 1)).count true) * 2 ^ i else 0 := by
  induction w with
  | nil => simp [wordN]
  | cons b w ih =>
    rw [List.length_cons, Finset.sum_range_succ']
    have htail : (∑ i ∈ Finset.range w.length,
          if (b :: w)[i + 1]? = some false
            then 3 ^ (((b :: w).drop (i + 1 + 1)).count true) * 2 ^ (i + 1)
            else 0)
        = 2 * wordN w := by
      rw [ih, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      by_cases hi : w[i]? = some false
      · have hdrop : (b :: w).drop (i + 1 + 1) = w.drop (i + 1) := by
          rw [show i + 1 + 1 = (i + 1) + 1 from rfl, List.drop_succ_cons]
        rw [List.getElem?_cons_succ, hdrop, if_pos hi, if_pos hi, pow_succ]
        ring
      · rw [List.getElem?_cons_succ, if_neg hi, if_neg hi, mul_zero]
    rw [htail]
    cases b
    · simp [wordN]
      ring
    · simp [wordN]

/-- First even position: if `i` is the first even letter, then
`wordN w = 2^i * u` with `u` odd (so `v2(wordN w) = i`). -/
theorem wordN_first_even (w : List Bool) (i : ℕ)
    (hi : w[i]? = some false)
    (hfirst : ∀ j < i, w[j]? = some true) :
    ∃ u : ℕ, wordN w = 2 ^ i * u ∧ ¬ 2 ∣ u := by
  induction w generalizing i with
  | nil => simp at hi
  | cons b w ih =>
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hi
      subst hi
      refine ⟨wordN (false :: w), by simp, ?_⟩
      simp only [wordN]
      have hodd : Odd (3 ^ (w.count true)) :=
        Odd.pow (by decide : Odd 3)
      have : Odd (3 ^ (w.count true) + 2 * wordN w) :=
        hodd.add_even (even_two_mul _)
      exact fun hdvd => by
        obtain ⟨k, hk⟩ := hdvd
        obtain ⟨k', hk'⟩ := this
        omega
    | succ i =>
      have hb : b = true := by
        have h0 := hfirst 0 (by omega)
        simp only [List.getElem?_cons_zero, Option.some.injEq] at h0
        exact h0
      subst hb
      obtain ⟨u, hu, huodd⟩ := ih i
        (by simpa [List.getElem?_cons_succ] using hi)
        (fun j hj => by
          have := hfirst (j + 1) (by omega)
          simpa [List.getElem?_cons_succ] using this)
      exact ⟨u, by simp only [wordN]; rw [hu, pow_succ]; ring, huodd⟩

end TowerPriceD21
