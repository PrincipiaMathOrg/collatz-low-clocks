import Mathlib

/-! # Tao §7 as a one-step dynamic program

Pairing the gaps (`b_j = a_{2j-1} + a_{2j}`), Tao's walk `(j, b_{[1,j]})` moves one column per
step, so his two-dimensional renewal process (Lemma 7.6, `Hold`) is not needed: every quantity
of §7 is a solution of a one-step recursion driven by the Pascal law `P(b) = (b-1) 2^{-b}`. -/
namespace CollatzConjecture.TaoWalk
open Real

/-- Pascal (negative binomial `NB(2,1/2)`) law on `{2,3,…}`. -/
noncomputable def pas (b : ℕ) : ℝ := ((b - 1 : ℕ) : ℝ) * (1 / 2) ^ b

lemma pas_nonneg (b : ℕ) : 0 ≤ pas b := by unfold pas; positivity

/-- Generating function: `∑ P(b) (z/2)^b … `, in the form `∑ (b-1)₊ r^b = r²/(1-r)²`. -/
lemma hasSum_sub_one_mul_geom {r : ℝ} (h0 : 0 ≤ r) (h1 : r < 1) :
    HasSum (fun b : ℕ => ((b - 1 : ℕ) : ℝ) * r ^ b) (r ^ 2 / (1 - r) ^ 2) := by
  have hn : ‖r‖ < 1 := by rw [Real.norm_eq_abs, abs_of_nonneg h0]; exact h1
  have A := hasSum_coe_mul_geometric_of_norm_lt_one hn
  have B := hasSum_geometric_of_lt_one h0 h1
  have C : HasSum (fun b : ℕ => if b = 0 then (1:ℝ) else 0) 1 := hasSum_ite_eq 0 1
  have := (A.sub B).add C
  convert this using 1
  · funext b
    rcases Nat.eq_zero_or_pos b with rfl | hb
    · simp
    · rw [if_neg (by omega), Nat.cast_sub (by omega)]; push_cast; ring
  · have : (1 - r) ≠ 0 := by linarith
    field_simp; ring

lemma hasSum_pas_mgf {z : ℝ} (h0 : 0 ≤ z) (h1 : z < 2) :
    HasSum (fun b => pas b * z ^ b) (z ^ 2 / (2 - z) ^ 2) := by
  have := hasSum_sub_one_mul_geom (r := z / 2) (by positivity) (by linarith)
  convert this using 1
  · funext b; unfold pas; rw [mul_assoc, ← mul_pow]; ring_nf
  · have : (2 - z) ≠ 0 := by linarith
    field_simp

lemma hasSum_pas : HasSum pas 1 := by
  have := hasSum_pas_mgf (z := 1) (by norm_num) (by norm_num)
  norm_num at this; exact this

lemma summable_pas : Summable pas := hasSum_pas.summable

lemma tsum_pas : ∑' b, pas b = 1 := hasSum_pas.tsum_eq

lemma pas_three : pas 3 = 1 / 4 := by norm_num [pas]

lemma pas_le (b : ℕ) : pas b ≤ 1 := by
  rw [← tsum_pas]; exact summable_pas.le_tsum b (fun c _ => pas_nonneg c)

/-! ### The one-step expectation -/

/-- `E f(Pascal)`. -/
noncomputable def Ex (f : ℕ → ℝ) : ℝ := ∑' b, pas b * f b

lemma summable_mul {f : ℕ → ℝ} {C : ℝ} (hf : ∀ b, |f b| ≤ C) : Summable fun b => pas b * f b :=
  Summable.of_norm_bounded (g := fun b => pas b * C) (summable_pas.mul_right C) (fun b => by
    rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (pas_nonneg b)]
    exact mul_le_mul_of_nonneg_left (hf b) (pas_nonneg b))

lemma Ex_mono {f g : ℕ → ℝ} {C : ℝ} (hfg : ∀ b, f b ≤ g b) (hf : ∀ b, |f b| ≤ C)
    (hg : ∀ b, |g b| ≤ C) : Ex f ≤ Ex g :=
  Summable.tsum_le_tsum (fun b => mul_le_mul_of_nonneg_left (hfg b) (pas_nonneg b))
    (summable_mul hf) (summable_mul hg)

lemma Ex_const (c : ℝ) : Ex (fun _ => c) = c := by
  unfold Ex; rw [tsum_mul_right, tsum_pas, one_mul]

lemma Ex_le_const {f : ℕ → ℝ} {c : ℝ} (hf : ∀ b, f b ≤ c) (hb : ∀ b, |f b| ≤ |c| + 1 + |c|) :
    Ex f ≤ c := by
  have := Ex_mono (C := |c| + 1 + |c|) hf hb (fun _ => by
    have := le_abs_self c; have := neg_abs_le c; rw [abs_le]; constructor <;> linarith)
  rwa [Ex_const] at this

lemma Ex_nonneg {f : ℕ → ℝ} (hf : ∀ b, 0 ≤ f b) : 0 ≤ Ex f :=
  tsum_nonneg fun b => mul_nonneg (pas_nonneg b) (hf b)

lemma Ex_mgf {z : ℝ} (h0 : 0 ≤ z) (h1 : z < 2) : Ex (fun b => z ^ b) = z ^ 2 / (2 - z) ^ 2 :=
  (hasSum_pas_mgf h0 h1).tsum_eq

/-! ### The dynamic program and the comparison principle -/

/-- `Q k x y = E[∏_{i<k} w(x_i, y_i, b_i) · g(x_k, y_k)]` for the walk `(x, y) ↦ (x + 1, y + b)`. -/
noncomputable def Qrec (w : ℤ → ℤ → ℕ → ℝ) (g : ℤ → ℤ → ℝ) : ℕ → ℤ → ℤ → ℝ
  | 0, x, y => g x y
  | k + 1, x, y => Ex fun b => w x y b * Qrec w g k (x + 1) (y + b)

section
variable {w : ℤ → ℤ → ℕ → ℝ} {g : ℤ → ℤ → ℝ} (hw0 : ∀ x y b, 0 ≤ w x y b)
  (hw1 : ∀ x y b, w x y b ≤ 1) (hg0 : ∀ x y, 0 ≤ g x y) (hg1 : ∀ x y, g x y ≤ 1)
include hw0 hw1 hg0 hg1

lemma Qrec_bounds (k : ℕ) (x y : ℤ) : 0 ≤ Qrec w g k x y ∧ Qrec w g k x y ≤ 1 := by
  induction k generalizing x y with
  | zero => exact ⟨hg0 x y, hg1 x y⟩
  | succ k ih =>
    simp only [Qrec]
    have hb : ∀ b : ℕ, 0 ≤ w x y b * Qrec w g k (x + 1) (y + b) ∧
        w x y b * Qrec w g k (x + 1) (y + b) ≤ 1 := fun b =>
      ⟨mul_nonneg (hw0 _ _ _) (ih _ _).1,
        mul_le_one₀ (hw1 _ _ _) (ih _ _).1 (ih _ _).2⟩
    refine ⟨Ex_nonneg fun b => (hb b).1, Ex_le_const (fun b => (hb b).2) fun b => ?_⟩
    rw [abs_of_nonneg (hb b).1]; norm_num; linarith [(hb b).2]

/-- **Comparison principle.** A bounded nonnegative supersolution dominates `Qrec`. -/
theorem Qrec_le (V : ℕ → ℤ → ℤ → ℝ) (hV0 : ∀ k x y, 0 ≤ V k x y)
    (hVb : ∀ k, ∃ C, ∀ x y, V k x y ≤ C) (hbase : ∀ x y, g x y ≤ V 0 x y)
    (hstep : ∀ k x y, Ex (fun b => w x y b * V k (x + 1) (y + b)) ≤ V (k + 1) x y) :
    ∀ k x y, Qrec w g k x y ≤ V k x y := by
  intro k
  induction k with
  | zero => intro x y; exact hbase x y
  | succ k ih =>
    intro x y
    obtain ⟨C, hC⟩ := hVb k
    refine le_trans (Ex_mono (C := C + 1) (fun b => ?_) (fun b => ?_) (fun b => ?_)) (hstep k x y)
    · exact mul_le_mul_of_nonneg_left (ih _ _) (hw0 _ _ _)
    · have h := Qrec_bounds hw0 hw1 hg0 hg1 k (x + 1) (y + b)
      have h1 : 0 ≤ w x y b * Qrec w g k (x + 1) (y + b) := mul_nonneg (hw0 _ _ _) h.1
      rw [abs_of_nonneg h1]
      have := mul_le_one₀ (hw1 x y b) h.1 h.2
      have := hV0 k (x + 1) (y + b); have := hC (x + 1) (y + b)
      linarith
    · have h1 : 0 ≤ w x y b * V k (x + 1) (y + b) := mul_nonneg (hw0 _ _ _) (hV0 _ _ _)
      rw [abs_of_nonneg h1]
      calc w x y b * V k (x + 1) (y + b) ≤ 1 * V k (x + 1) (y + b) :=
            mul_le_mul_of_nonneg_right (hw1 _ _ _) (hV0 _ _ _)
        _ ≤ C + 1 := by rw [one_mul]; linarith [hC (x + 1) (y + b)]

end

/-! ### Chernoff bound for the Pascal walk -/

/-- `ρ(z) = E z^{Pascal} = z²/(2-z)²`; the walk `y + S_k` stays `≤ s` with probability
`≤ z^{y-s}·ρ(z)^k`… stated as a supersolution: for `0 < z ≤ 1`,
`E[min(1, z^{y+b-s} ρ^k)] ≤ min(1, z^{y-s} ρ^{k+1})`. -/
lemma chernoff_step {z : ℝ} (hz0 : 0 < z) (hz1 : z ≤ 1) (s y : ℤ) (k : ℕ) :
    Ex (fun b : ℕ => min 1 (z ^ (y + b - s) * (z ^ 2 / (2 - z) ^ 2) ^ k)) ≤
      min 1 (z ^ (y - s) * (z ^ 2 / (2 - z) ^ 2) ^ (k + 1)) := by
  have hρ : 0 ≤ z ^ 2 / (2 - z) ^ 2 := by positivity
  have hb : ∀ b : ℕ, |min 1 (z ^ (y + b - s) * (z ^ 2 / (2 - z) ^ 2) ^ k)| ≤ 1 := fun b => by
    rw [abs_of_nonneg (le_min zero_le_one (by positivity))]; exact min_le_left _ _
  apply le_min
  · exact Ex_le_const (fun b => min_le_left _ _) (fun b => by linarith [hb b])
  · calc _ ≤ Ex (fun b : ℕ => z ^ (y - s) * (z ^ 2 / (2 - z) ^ 2) ^ k * z ^ b) := by
          unfold Ex
          refine Summable.tsum_le_tsum (fun b => mul_le_mul_of_nonneg_left ?_ (pas_nonneg b))
            (summable_mul hb) ?_
          · refine (min_le_right _ _).trans (le_of_eq ?_)
            rw [show y + (b : ℤ) - s = (y - s) + (b : ℤ) by ring, zpow_add₀ hz0.ne', zpow_natCast]
            ring
          · exact ((hasSum_pas_mgf hz0.le (by linarith)).summable.mul_left
              (z ^ (y - s) * (z ^ 2 / (2 - z) ^ 2) ^ k)).congr (fun b => by ring)
      _ = _ := by
          unfold Ex
          rw [show (fun b : ℕ => pas b * (z ^ (y - s) * (z ^ 2 / (2 - z) ^ 2) ^ k * z ^ b)) =
            fun b => z ^ (y - s) * (z ^ 2 / (2 - z) ^ 2) ^ k * (pas b * z ^ b) by
              funext b; ring, tsum_mul_left, (hasSum_pas_mgf hz0.le (by linarith)).tsum_eq]
          ring

end CollatzConjecture.TaoWalk
