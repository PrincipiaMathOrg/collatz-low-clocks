import Mathlib

/-! BindingC for lean-8f2ea6488aac (thinking-f SplitMu510 binding-c).
Abstract finite algebra, consumer lean-647421c29819 / lean-abec0cdf9a9b
grouping. R = 1049/40, c(s,A) = 25A - (549/100)s, s in 8..25, A <= s.
Coverage, must-absence, persistence and Gamma are NOT established. -/

namespace BindingC

open Finset

/-- The 315 (s, A) pairs. -/
def pairs : Finset (ℕ × ℕ) :=
  ((Finset.Icc 8 25) ×ˢ (Finset.Icc 0 25)).filter (fun p => p.2 ≤ p.1)

/-- 100 * c(s,A), an integer. -/
def c100 (p : ℕ × ℕ) : ℤ := 2500 * p.2 - 549 * p.1

/-- c(s,A) as a rational. -/
def cval (p : ℕ × ℕ) : ℚ := 25 * p.2 - 549 / 100 * p.1

/-- The binding radius. -/
def R : ℚ := 1049 / 40

theorem cval_eq (p : ℕ × ℕ) : cval p = c100 p / 100 := by
  unfold cval c100
  push_cast
  ring

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 8192 in
theorem pairs_card : pairs.card = 315 := by decide

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 8192 in
theorem c100_distinct : (pairs.image c100).card = 315 := by decide

theorem cval_distinct : (pairs.image cval).card = 315 := by
  have h : pairs.image cval = (pairs.image c100).image (fun z : ℤ => (z : ℚ) / 100) := by
    rw [Finset.image_image]
    apply Finset.image_congr
    intro p _
    simp only [Function.comp_apply]
    rw [cval_eq]
  rw [h, Finset.card_image_of_injective _ (by
    intro a b hab
    simp only at hab
    have : (a : ℚ) = b := by linarith
    exact_mod_cast this)]
  exact c100_distinct

-- Classification bridges: 100R = 5245/2, so c < -R iff c100 <= -2623,
-- -R <= c <= R iff -2622 <= c100 <= 2622, c > R iff c100 >= 2623.
theorem lt_iff (p : ℕ × ℕ) : cval p < -R ↔ c100 p ≤ -2623 := by
  rw [cval_eq]
  unfold R
  constructor <;> intro h
  · have h2 : (2 * c100 p : ℚ) < -5245 := by push_cast; linarith
    have h3 : 2 * c100 p < -5245 := by exact_mod_cast h2
    omega
  · have h2 : (2 * c100 p : ℚ) ≤ -5246 := by
      have h3 : 2 * c100 p ≤ -5246 := by omega
      exact_mod_cast h3
    push_cast at h2
    linarith

theorem mid_iff (p : ℕ × ℕ) :
    -R ≤ cval p ∧ cval p ≤ R ↔ -2622 ≤ c100 p ∧ c100 p ≤ 2622 := by
  rw [cval_eq]
  unfold R
  constructor <;> intro h
  · constructor
    · by_contra hc
      push_neg at hc
      have h2 : (2 * c100 p : ℚ) ≤ -5246 := by
        have h3 : 2 * c100 p ≤ -5246 := by omega
        exact_mod_cast h3
      push_cast at h2
      linarith [h.1]
    · by_contra hc
      push_neg at hc
      have h2 : (5246 : ℚ) ≤ 2 * c100 p := by
        have h3 : 5246 ≤ 2 * c100 p := by omega
        exact_mod_cast h3
      push_cast at h2
      linarith [h.2]
  · have h1 : (-2622 : ℚ) ≤ c100 p := by exact_mod_cast h.1
    have h2 : (c100 p : ℚ) ≤ 2622 := by exact_mod_cast h.2
    constructor <;> linarith

theorem gt_iff (p : ℕ × ℕ) : R < cval p ↔ 2623 ≤ c100 p := by
  rw [cval_eq]
  unfold R
  constructor <;> intro h
  · have h2 : (5245 : ℚ) < 2 * c100 p := by push_cast; linarith
    have h3 : 5245 < 2 * c100 p := by exact_mod_cast h2
    omega
  · have h2 : (5246 : ℚ) ≤ 2 * c100 p := by
      have h3 : 5246 ≤ 2 * c100 p := by omega
      exact_mod_cast h3
    push_cast at h2
    linarith

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 8192 in
theorem count_lt : (pairs.filter (fun p => cval p < -R)).card = 56 := by
  have h : pairs.filter (fun p => cval p < -R)
      = pairs.filter (fun p => c100 p ≤ -2623) :=
    Finset.filter_congr (fun p _ => lt_iff p)
  rw [h]
  decide

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 8192 in
theorem count_mid :
    (pairs.filter (fun p => -R ≤ cval p ∧ cval p ≤ R)).card = 38 := by
  have h : pairs.filter (fun p => -R ≤ cval p ∧ cval p ≤ R)
      = pairs.filter (fun p => -2622 ≤ c100 p ∧ c100 p ≤ 2622) :=
    Finset.filter_congr (fun p _ => mid_iff p)
  rw [h]
  decide

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 8192 in
theorem count_gt : (pairs.filter (fun p => R < cval p)).card = 221 := by
  have h : pairs.filter (fun p => R < cval p)
      = pairs.filter (fun p => 2623 ≤ c100 p) :=
    Finset.filter_congr (fun p _ => gt_iff p)
  rw [h]
  decide

theorem no_eq_R (p : ℕ × ℕ) : cval p ≠ R ∧ cval p ≠ -R := by
  constructor <;> intro h <;> rw [cval_eq] at h <;> unfold R at h
  · have h2 : (2 * c100 p : ℚ) = 5245 := by push_cast; linarith
    have h3 : 2 * c100 p = 5245 := by exact_mod_cast h2
    omega
  · have h2 : (2 * c100 p : ℚ) = -5245 := by push_cast; linarith
    have h3 : 2 * c100 p = -5245 := by exact_mod_cast h2
    omega

theorem hundred_cval_int (p : ℕ × ℕ) : ∃ z : ℤ, 100 * cval p = z :=
  ⟨c100 p, by rw [cval_eq]; ring⟩

/-- Amax(s): largest A in 0..s with c(s,A) <= R (c100 <= 2622). -/
def amax (s : ℕ) : ℕ :=
  ((Finset.Icc 0 s).filter (fun A => c100 (s, A) ≤ 2622)).max' (by
    refine ⟨0, ?_⟩
    simp only [Finset.mem_filter, Finset.mem_Icc]
    refine ⟨⟨le_refl 0, Nat.zero_le s⟩, ?_⟩
    unfold c100
    simp
    have : (0 : ℤ) ≤ 549 * s := by positivity
    omega)

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 8192 in
theorem amax_table : ∀ s ∈ Finset.Icc 8 25,
    amax s = if s = 8 then 2 else if s ≤ 13 then 3
      else if s ≤ 17 then 4 else if s ≤ 22 then 5 else 6 := by
  decide

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 8192 in
theorem binding_per_s : ∀ s ∈ Finset.Icc 8 25,
    ((Finset.Icc 0 s).filter
      (fun A => -2622 ≤ c100 (s, A) ∧ c100 (s, A) ≤ 2622)).card
      = if s = 9 ∨ s = 18 then 3 else 2 := by
  decide

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 8192 in
theorem binding_sign_pos :
    (pairs.filter (fun p => -2622 ≤ c100 p ∧ c100 p ≤ 2622
      ∧ 0 < c100 p)).card = 20 := by decide

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 8192 in
theorem binding_sign_neg :
    (pairs.filter (fun p => -2622 ≤ c100 p ∧ c100 p ≤ 2622
      ∧ c100 p < 0)).card = 18 := by decide

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 8192 in
theorem gap_int : ∀ p ∈ pairs, 9 ≤ |2 * |c100 p| - 5245| := by decide

theorem gap_nearest (p : ℕ × ℕ) (hp : p ∈ pairs) :
    9 / 200 ≤ abs (abs (cval p) - R) := by
  have h := gap_int p hp
  have heq : abs (abs (cval p) - R) = |(2 * |c100 p| - 5245 : ℤ)| / 200 := by
    rw [cval_eq]
    unfold R
    push_cast
    rw [abs_div]
    norm_num
    rw [show |(c100 p : ℚ)| / 100 - 1049 / 40
        = (2 * |(c100 p : ℚ)| - 5245) / 200 by ring, abs_div]
    norm_num
  rw [heq]
  have h2 : (9 : ℚ) ≤ |(2 * |c100 p| - 5245 : ℤ)| := by exact_mod_cast h
  linarith

/-- Classification is stable under perturbing R by less than the gap. -/
theorem stable_lt {c dR : ℚ} (hc : c < -R) (hgap : 9 / 200 ≤ abs (abs c - R))
    (hd : |dR| < 9 / 200) : c < -(R + dR) := by
  unfold R at hc hgap ⊢
  have hd1 : dR < 9 / 200 := lt_of_abs_lt hd
  have hc1 : |c| = -c := abs_of_neg (by linarith)
  rw [hc1, abs_of_pos (by linarith : (0 : ℚ) < -c - 1049 / 40)] at hgap
  linarith

theorem stable_gt {c dR : ℚ} (hc : R < c) (hgap : 9 / 200 ≤ abs (abs c - R))
    (hd : |dR| < 9 / 200) : R + dR < c := by
  unfold R at hc hgap ⊢
  have hd1 : dR < 9 / 200 := lt_of_abs_lt hd
  have hc1 : |c| = c := abs_of_pos (by linarith)
  rw [hc1] at hgap
  rw [abs_of_pos (by linarith : (0 : ℚ) < c - 1049 / 40)] at hgap
  linarith

theorem stable_mid {c dR : ℚ} (hc1 : -R ≤ c) (hc2 : c ≤ R)
    (hgap : 9 / 200 ≤ abs (abs c - R)) (hd : |dR| < 9 / 200) :
    -(R + dR) ≤ c ∧ c ≤ R + dR := by
  unfold R at hc1 hc2 hgap ⊢
  have hd1 : -(9 / 200 : ℚ) < dR := neg_lt_of_abs_lt hd
  have habs : |c| ≤ 1049 / 40 - 9 / 200 := by
    have hle : |c| ≤ 1049 / 40 := abs_le.mpr ⟨by linarith, hc2⟩
    rw [abs_of_nonpos (by linarith : |c| - 1049 / 40 ≤ 0)] at hgap
    linarith
  constructor <;> linarith [neg_abs_le c, le_abs_self c]

/-- Abstract pruning implication for the grouping certificate. -/
theorem diff_sign {c diff : ℚ} (hd1 : -R ≤ diff) (hd2 : diff ≤ R) :
    (c < -R → c + diff < 0) ∧ (R < c → 0 < c + diff) := by
  unfold R at hd1 hd2
  constructor <;> intro h <;> unfold R at h <;> linarith

end BindingC
