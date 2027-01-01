import Mathlib

/-!
Abstract E20 frontier arithmetic for `E a b = (10 + 10a) / (1 - b)`.

Correction to the delegated sign: increasing `b` by `db` stays on the
frontier iff `10 * da = -E a b * db`; equivalently, cutting `b` by `db`
stays on the frontier iff `10 * da = E a b * db`.
No census identification and no persistence is established here.
-/

namespace E20Frontier

/-- Stationary coefficient, abstract form. -/
noncomputable def E (a b : ℝ) : ℝ := (10 + 10 * a) / (1 - b)

theorem frontier_iff {a b da db : ℝ} (hb : b < 1) (hbd : b + db < 1) :
    E (a + da) (b + db) = E a b ↔ 10 * da = -E a b * db := by
  have h1 : (1 : ℝ) - b ≠ 0 := by linarith
  have h2 : (1 : ℝ) - (b + db) ≠ 0 := by linarith
  unfold E
  rw [div_eq_div_iff h2 h1]
  constructor
  · intro h
    have key : 10 * da * (1 - b) = -(10 + 10 * a) * db := by
      linear_combination h
    have hdiv : 10 * da = (-(10 + 10 * a) * db) / (1 - b) := by
      rw [eq_div_iff h1]
      linear_combination key
    rw [hdiv]
    ring
  · intro h
    have hdiv : 10 * da = (-(10 + 10 * a) * db) / (1 - b) := by
      rw [h]
      ring
    have key : 10 * da * (1 - b) = -(10 + 10 * a) * db := by
      rw [hdiv, div_mul_cancel₀ _ h1]
    linear_combination key

theorem frontier_cut_iff {a b da db : ℝ} (hb : b < 1) (hbd : b - db < 1) :
    E (a + da) (b - db) = E a b ↔ 10 * da = E a b * db := by
  have h := frontier_iff (a := a) (b := b) (da := da) (db := -db) hb (by linarith)
  simpa [sub_eq_add_neg] using h

theorem b_cut_gain {a b db : ℝ} (hb : b < 1) (hbd : b - db < 1) :
    E a b - E a (b - db) = E a b * db / (1 - b + db) := by
  have h1 : (1 : ℝ) - b ≠ 0 := by linarith
  have h2 : (1 : ℝ) - b + db ≠ 0 := by linarith
  unfold E
  field_simp
  ring

theorem gain_per_db_antitone {a b db₁ db₂ : ℝ} (ha : 0 ≤ a) (hb : b < 1)
    (h1 : 0 ≤ db₁) (h12 : db₁ ≤ db₂) :
    E a b / (1 - b + db₂) ≤ E a b / (1 - b + db₁) := by
  have hE : 0 ≤ E a b := by
    unfold E
    positivity
  gcongr

theorem floor_a {a b : ℝ} (ha : 0 ≤ a) (hb : b < 1) :
    10 / (1 - b) ≤ E a b := by
  unfold E
  gcongr
  linarith

theorem floor_b {a b : ℝ} (ha : 0 ≤ a) (hb0 : 0 ≤ b) (hb : b < 1) :
    10 + 10 * a ≤ E a b := by
  unfold E
  rw [le_div_iff₀ (by linarith : (0:ℝ) < 1 - b)]
  nlinarith

theorem instance_not_le_fifteen_b_alone {b' : ℝ} (hb' : 0 ≤ b') (hb'1 : b' < 1) :
    15 < E (637784 / 1000000) b' := by
  have h := floor_b (a := 637784 / 1000000) (b := b') (by norm_num) hb' hb'1
  norm_num at h ⊢
  linarith

theorem instance_not_le_fourteen_a_alone {a' : ℝ} (ha' : 0 ≤ a') :
    14 < E a' (288366 / 1000000) := by
  have h := floor_a (a := a') (b := 288366 / 1000000) ha' (by norm_num)
  norm_num at h ⊢
  linarith

theorem instance_not_le_fourteen_b_alone {b' : ℝ} (hb' : 0 ≤ b') (hb'1 : b' < 1) :
    14 < E (637784 / 1000000) b' := by
  have h := instance_not_le_fifteen_b_alone hb' hb'1
  linarith

theorem jensen_gap {a b t : ℝ} (h1 : b + t < 1) (h2 : b - t < 1) :
    (E a (b - t) + E a (b + t)) / 2 - E a b
      = (10 + 10 * a) * t ^ 2 / ((1 - b) * ((1 - b) ^ 2 - t ^ 2)) := by
  have ha : (1 : ℝ) - b ≠ 0 := by linarith
  have hb : (1 : ℝ) - (b - t) ≠ 0 := by linarith
  have hc : (1 : ℝ) - (b + t) ≠ 0 := by linarith
  have hd : (1 : ℝ) - b + t ≠ 0 := by linarith
  have he : (1 : ℝ) - b - t ≠ 0 := by linarith
  have hf : (1 : ℝ) - b * 2 + b ^ 2 - t ^ 2 ≠ 0 := by
    have : (1 - b) ^ 2 - t ^ 2 ≠ 0 := by
      rw [sq_sub_sq]; exact mul_ne_zero hd he
    intro hzero; apply this; linarith [hzero]
  have hg : (1 - b) ^ 2 - t ^ 2 ≠ 0 := by rw [sq_sub_sq]; exact mul_ne_zero hd he
  unfold E
  field_simp [ha, hb, hc, hg]
  ring

theorem jensen_ge {a b t : ℝ} (ha : -1 ≤ a) (h1 : b + t < 1) (h2 : b - t < 1)
    (ht : t ^ 2 < (1 - b) ^ 2) :
    E a b ≤ (E a (b - t) + E a (b + t)) / 2 := by
  have hgap := jensen_gap (a := a) (b := b) (t := t) h1 h2
  have hnonneg : 0 ≤ (10 + 10 * a) * t ^ 2 / ((1 - b) * ((1 - b) ^ 2 - t ^ 2)) := by
    apply div_nonneg
    · nlinarith [sq_nonneg t]
    · apply mul_nonneg (by linarith) (by linarith)
  linarith

end E20Frontier
