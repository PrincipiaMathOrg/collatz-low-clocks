import Mathlib

/- Phase-weight minimax + length covariance + phi odds algebra
(lean-54cc50bc310d, sources n-1903cd7d02, n-4752925d94).
Abstract finite algebra only, no census constants. -/

namespace PhaseWeightPhi

open Finset

def mix (a b w : ℝ) : ℝ := w * a + (1 - w) * b

theorem mix_between {a b l u w : ℝ} (hl : l <= w) (hu : w <= u) :
    (mix a b l <= mix a b w ∧ mix a b w <= mix a b u)
      ∨ (mix a b u <= mix a b w ∧ mix a b w <= mix a b l) := by
  unfold mix
  rcases le_total a b with hab | hab
  · right; constructor <;> nlinarith [hl, hu, hab]
  · left; constructor <;> nlinarith [hl, hu, hab]

theorem mix_symmetric_max {a b delta : ℝ} (hd : 0 <= delta) :
    max (mix a b (1 / 2 - delta)) (mix a b (1 / 2 + delta))
      = (a + b) / 2 + delta * |a - b| := by
  unfold mix
  rcases le_total a b with hab | hab
  · have h1 : (1 / 2 + delta) * a + (1 - (1 / 2 + delta)) * b
        <= (1 / 2 - delta) * a + (1 - (1 / 2 - delta)) * b := by
      nlinarith [mul_nonneg hd (sub_nonneg.mpr hab)]
    rw [max_eq_left h1, abs_of_nonpos (by linarith : a - b <= 0)]
    ring
  · have h1 : (1 / 2 - delta) * a + (1 - (1 / 2 - delta)) * b
        <= (1 / 2 + delta) * a + (1 - (1 / 2 + delta)) * b := by
      nlinarith [mul_nonneg hd (sub_nonneg.mpr hab)]
    rw [max_eq_right h1, abs_of_nonneg (by linarith : 0 <= a - b)]
    ring

theorem mix_minimax_error {a b l u w : ℝ} (hl : l <= w) (hu : w <= u) :
    |mix a b w - mix a b ((l + u) / 2)| <= (u - l) * |a - b| / 2 := by
  have h : mix a b w - mix a b ((l + u) / 2)
      = (w - (l + u) / 2) * (a - b) := by unfold mix; ring
  rw [h, abs_mul]
  have hw : |w - (l + u) / 2| <= (u - l) / 2 := by
    rw [abs_le]; constructor <;> linarith
  calc |w - (l + u) / 2| * |a - b|
      <= ((u - l) / 2) * |a - b| :=
        mul_le_mul_of_nonneg_right hw (abs_nonneg _)
    _ = (u - l) * |a - b| / 2 := by ring

variable {ι : Type*} [Fintype ι]

noncomputable def mean (x : ι -> ℝ) : ℝ :=
  (∑ i, x i) / (Fintype.card ι : ℝ)

noncomputable def covPop (x y : ι -> ℝ) : ℝ :=
  (1 / (Fintype.card ι : ℝ)) * ∑ i, (x i - mean x) * (y i - mean y)

/-- Length-weighted mean minus plain mean is Cov(L,f)/mean(L). -/
theorem length_weighted_sub_mean {L f : ι -> ℝ}
    (hL : ∀ i, 0 < L i) (hn : (Fintype.card ι : ℝ) ≠ 0) :
    (∑ i, L i * f i) / (∑ i, L i) - mean f
      = covPop L f / mean L := by
  have hcard : 0 < Fintype.card ι :=
    Nat.pos_of_ne_zero (fun h => hn (by simp [h]))
  haveI : Nonempty ι := Fintype.card_pos_iff.mp hcard
  have hmeanL : mean L ≠ 0 := by
    rw [mean]
    exact div_ne_zero
      (ne_of_gt (Finset.sum_pos (fun i _ => hL i) Finset.univ_nonempty)) hn
  have hsumL : (∑ i, L i) = (Fintype.card ι : ℝ) * mean L := by
    rw [mean]; field_simp
  have hsumF : (∑ i, f i) = (Fintype.card ι : ℝ) * mean f := by
    rw [mean]; field_simp
  have hcov : covPop L f
      = (∑ i, L i * f i) / (Fintype.card ι : ℝ) - mean L * mean f := by
    have hterm : ∀ i : ι, (L i - mean L) * (f i - mean f)
        = L i * f i - mean f * L i - mean L * f i
          + mean L * mean f := by
      intro i; ring
    unfold covPop
    rw [Finset.sum_congr rfl (fun i _ => hterm i)]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib,
      Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hsumL, hsumF]
    field_simp
    ring
  rw [hcov, hsumL]
  field_simp

noncomputable def phi (a g : ℝ) : ℝ := a * g / (1 - (1 - a) * g)

noncomputable def odds (g : ℝ) : ℝ := g / (1 - g)

theorem phi_denom_pos {a g : ℝ} (ha : 0 < a) (hg0 : 0 <= g)
    (hg1 : g < 1) : 0 < 1 - (1 - a) * g := by
  have h : 1 - (1 - a) * g = (1 - g) + a * g := by ring
  rw [h]
  have hag : 0 <= a * g := mul_nonneg ha.le hg0
  linarith

theorem one_sub_phi {a g : ℝ} (ha : 0 < a) (hg0 : 0 <= g)
    (hg1 : g < 1) :
    1 - phi a g = (1 - g) / (1 - (1 - a) * g) := by
  have hd : (1 : ℝ) - (1 - a) * g ≠ 0 :=
    ne_of_gt (phi_denom_pos ha hg0 hg1)
  show 1 - a * g / (1 - (1 - a) * g) = (1 - g) / (1 - (1 - a) * g)
  rw [eq_div_iff hd, sub_mul, one_mul, div_mul_cancel₀ _ hd]
  ring

theorem odds_phi {a g : ℝ} (ha : 0 < a) (hg0 : 0 <= g) (hg1 : g < 1) :
    odds (phi a g) = a * odds g := by
  have hd : (1 : ℝ) - (1 - a) * g ≠ 0 :=
    ne_of_gt (phi_denom_pos ha hg0 hg1)
  have hg : (1 : ℝ) - g ≠ 0 := by linarith
  show phi a g / (1 - phi a g) = a * (g / (1 - g))
  rw [one_sub_phi ha hg0 hg1]
  show (a * g / (1 - (1 - a) * g)) / ((1 - g) / (1 - (1 - a) * g))
      = a * (g / (1 - g))
  rw [div_div_eq_mul_div, div_mul_cancel₀ _ hd, mul_div_assoc]

theorem phi_nonneg {a g : ℝ} (ha : 0 < a) (hg0 : 0 <= g) (hg1 : g < 1) :
    0 <= phi a g :=
  div_nonneg (mul_nonneg ha.le hg0) (phi_denom_pos ha hg0 hg1).le

theorem phi_lt_one {a g : ℝ} (ha : 0 < a) (hg0 : 0 <= g) (hg1 : g < 1) :
    phi a g < 1 := by
  rw [phi, div_lt_one (phi_denom_pos ha hg0 hg1)]
  nlinarith [hg1, ha]

theorem phi_phi {a b g : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hg0 : 0 <= g) (hg1 : g < 1) :
    phi a (phi b g) = phi (a * b) g := by
  have hd1 : (1 : ℝ) - (1 - b) * g ≠ 0 :=
    ne_of_gt (phi_denom_pos hb hg0 hg1)
  have hden : 1 - (1 - a) * phi b g
      = (1 - (1 - a * b) * g) / (1 - (1 - b) * g) := by
    show 1 - (1 - a) * (b * g / (1 - (1 - b) * g))
        = (1 - (1 - a * b) * g) / (1 - (1 - b) * g)
    rw [eq_div_iff hd1, sub_mul, one_mul, ← mul_div_assoc,
      div_mul_cancel₀ _ hd1]
    ring
  show a * phi b g / (1 - (1 - a) * phi b g)
      = a * b * g / (1 - (1 - a * b) * g)
  rw [hden]
  show (a * (b * g / (1 - (1 - b) * g)))
      / ((1 - (1 - a * b) * g) / (1 - (1 - b) * g))
      = a * b * g / (1 - (1 - a * b) * g)
  have hd3 : (1 : ℝ) - (1 - a * b) * g ≠ 0 :=
    ne_of_gt (phi_denom_pos (mul_pos ha hb) hg0 hg1)
  rw [← mul_div_assoc]
  rw [div_div_eq_mul_div, div_mul_cancel₀ _ hd1, mul_assoc]

end PhaseWeightPhi
