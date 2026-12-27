import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic

/-! One-sided finite survival estimates for a centered two-point walk. -/
namespace CollatzConjecture.SparseBallot

structure Walk where
  p : ℝ
  left : ℝ
  right : ℝ
  p_nonneg : 0 ≤ p
  p_le_one : p ≤ 1
  left_bound : |left| ≤ 1
  right_bound : |right| ≤ 1
  centered : (1-p)*left+p*right=0
  variance_pos : 0 < (1-p)*left^2+p*right^2

namespace Walk

def variance (w : Walk) : ℝ := (1-w.p)*w.left^2+w.p*w.right^2

theorem variance_positive (w : Walk) : 0 < w.variance := w.variance_pos

/-- Reverse the sign of every increment while keeping the same probabilities. -/
def reversed (w : Walk) : Walk where
  p := w.p
  left := -w.left
  right := -w.right
  p_nonneg := w.p_nonneg
  p_le_one := w.p_le_one
  left_bound := by rw [abs_neg]; exact w.left_bound
  right_bound := by rw [abs_neg]; exact w.right_bound
  centered := by linear_combination -w.centered
  variance_pos := by simpa only [neg_sq] using w.variance_pos

def average (w : Walk) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  (1-w.p)*f (x+w.left)+w.p*f (x+w.right)

theorem average_mono (w : Walk) {f g : ℝ → ℝ} {x : ℝ}
    (hl : f (x+w.left) ≤ g (x+w.left)) (hr : f (x+w.right) ≤ g (x+w.right)) :
    w.average f x ≤ w.average g x :=
  add_le_add (mul_le_mul_of_nonneg_left hl (sub_nonneg.mpr w.p_le_one))
    (mul_le_mul_of_nonneg_left hr w.p_nonneg)

theorem average_const (w : Walk) (c x : ℝ) : w.average (fun _ => c) x=c := by
  unfold average
  ring

theorem average_add (w : Walk) (f g : ℝ → ℝ) (x : ℝ) :
    w.average (fun y => f y+g y) x=w.average f x+w.average g x := by
  unfold average
  ring

theorem average_scale (w : Walk) (c : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    w.average (fun y => c*f y) x=c*w.average f x := by
  unfold average
  ring

theorem average_unit (w : Walk) {f : ℝ → ℝ} {x : ℝ}
    (hl : 0 ≤ f (x+w.left) ∧ f (x+w.left) ≤ 1)
    (hr : 0 ≤ f (x+w.right) ∧ f (x+w.right) ≤ 1) :
    0 ≤ w.average f x ∧ w.average f x ≤ 1 := by
  exact ⟨by simpa only [average_const] using w.average_mono (f := fun _ => 0) (g := f) (x := x) hl.1 hr.1,
    by simpa only [average_const] using w.average_mono (f := f) (g := fun _ => 1) (x := x) hl.2 hr.2⟩

/-- Mass of the words that stay nonnegative at all times through the given length. -/
noncomputable def survive (w : Walk) : ℕ → ℝ → ℝ
  | 0, x => if x < 0 then 0 else 1
  | n+1, x => if x < 0 then 0 else w.average (w.survive n) x

private noncomputable def stay (w : Walk) (R : ℝ) : ℕ → ℝ → ℝ
  | 0, x => if x < 0 then 0 else if R < x then 0 else 1
  | n+1, x => if x < 0 then 0 else if R < x then 0 else w.average (w.stay R n) x

private noncomputable def upper (w : Walk) (R : ℝ) : ℕ → ℝ → ℝ
  | 0, x => if x < 0 then 0 else if R < x then 1 else 0
  | n+1, x => if x < 0 then 0 else if R < x then 1 else w.average (w.upper R n) x

theorem survive_unit (w : Walk) (n : ℕ) (x : ℝ) : 0 ≤ w.survive n x ∧ w.survive n x ≤ 1 := by
  induction n generalizing x with
  | zero =>
    by_cases hx : x < 0 <;> simp [survive,hx]
  | succ n ih =>
    by_cases hx : x < 0
    · simp [survive,hx]
    · simpa only [survive,ite_eq_right hx] using w.average_unit (ih _) (ih _)

private theorem stay_unit (w : Walk) (R : ℝ) (n : ℕ) (x : ℝ) :
    0 ≤ w.stay R n x ∧ w.stay R n x ≤ 1 := by
  induction n generalizing x with
  | zero =>
    by_cases hx : x < 0 <;> by_cases hy : R < x <;> simp [stay,hx,hy]
  | succ n ih =>
    by_cases hx : x < 0
    · simp [stay,hx]
    by_cases hy : R < x
    · simp [stay,hx,hy]
    · simpa only [stay,ite_eq_right hx,ite_eq_right hy] using w.average_unit (ih _) (ih _)

private theorem upper_unit (w : Walk) (R : ℝ) (n : ℕ) (x : ℝ) :
    0 ≤ w.upper R n x ∧ w.upper R n x ≤ 1 := by
  induction n generalizing x with
  | zero =>
    by_cases hx : x < 0 <;> by_cases hy : R < x <;> simp [upper,hx,hy]
  | succ n ih =>
    by_cases hx : x < 0
    · simp [upper,hx]
    by_cases hy : R < x
    · simp [upper,hx,hy]
    · simpa only [upper,ite_eq_right hx,ite_eq_right hy] using w.average_unit (ih _) (ih _)

private theorem survive_le_stop (w : Walk) (R : ℝ) (n : ℕ) (x : ℝ) :
    w.survive n x ≤ w.stay R n x+w.upper R n x := by
  induction n generalizing x with
  | zero =>
    by_cases hx : x < 0 <;> by_cases hy : R < x <;> simp [stay,upper,survive,hx,hy]
  | succ n ih =>
    by_cases hx : x < 0
    · simp [stay,upper,survive,hx]
    by_cases hy : R < x
    · simpa only [stay,upper,ite_eq_right hx,ite_eq_left hy,zero_add] using (w.survive_unit (n+1) x).2
    · rw [stay,upper,survive,ite_eq_right hx,ite_eq_right hy,ite_eq_right hx,ite_eq_right hy,ite_eq_right hx,
        ←average_add]
      exact w.average_mono (ih _) (ih _)

private def potential (R x : ℝ) : ℝ := (x+1)*(R+1-x)

private theorem average_linear (w : Walk) (x : ℝ) :
    w.average (fun y => y+1) x=x+1 := by
  calc
    _ = (x+1)+((1-w.p)*w.left+w.p*w.right) := by unfold average; ring
    _ = _ := by rw [w.centered,add_zero]

private theorem average_potential (w : Walk) (R x : ℝ) :
    w.average (potential R) x=potential R x-w.variance := by
  calc
    _ = potential R x-w.variance+(R-2*x)*((1-w.p)*w.left+w.p*w.right) := by
      unfold average potential variance
      ring
    _ = _ := by rw [w.centered,mul_zero,add_zero]

private theorem two_steps_inside (w : Walk) {R x : ℝ} (hx : 0 ≤ x) (hR : x ≤ R) :
    (-1 ≤ x+w.left ∧ x+w.left ≤ R+1) ∧
    (-1 ≤ x+w.right ∧ x+w.right ≤ R+1) := by
  obtain ⟨hlo,hhi⟩ := abs_le.mp w.left_bound
  obtain ⟨hrlo,hrhi⟩ := abs_le.mp w.right_bound
  exact ⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩⟩

private theorem upper_bound (w : Walk) (R : ℝ) (n : ℕ) (x : ℝ) (hl : -1 ≤ x) :
    (R+1)*w.upper R n x ≤ x+1 := by
  induction n generalizing x with
  | zero =>
    by_cases hx : x < 0
    · simp [upper,hx]; linarith
    by_cases hy : R < x
    · simp [upper,hx,hy]; linarith
    · simp [upper,hx,hy]; linarith
  | succ n ih =>
    by_cases hx : x < 0
    · simp [upper,hx]; linarith
    by_cases hy : R < x
    · simp [upper,hx,hy]; linarith
    have h := w.two_steps_inside (le_of_not_gt hx) (le_of_not_gt hy)
    rw [upper,ite_eq_right hx,ite_eq_right hy,←average_scale,←w.average_linear x]
    exact w.average_mono (ih _ h.1.1) (ih _ h.2.1)

private theorem potential_nonneg {R x : ℝ} (hl : -1 ≤ x) (hr : x ≤ R+1) :
    0 ≤ potential R x := mul_nonneg (by linarith) (by linarith)

private theorem stay_bound (w : Walk) (R : ℝ) (n : ℕ) (x : ℝ) (hl : -1 ≤ x)
    (hr : x ≤ R+1) : (w.variance*n)*w.stay R n x ≤ potential R x := by
  induction n generalizing x with
  | zero => simpa using potential_nonneg hl hr
  | succ n ih =>
    have p0 := potential_nonneg hl hr
    by_cases hx : x < 0
    · simpa [stay,hx] using p0
    by_cases hy : R < x
    · simpa [stay,hx,hy] using p0
    have h := w.two_steps_inside (le_of_not_gt hx) (le_of_not_gt hy)
    have prev := w.average_mono (f := fun y => (w.variance*n)*w.stay R n y)
      (g := potential R) (x := x) (ih _ h.1.1 h.1.2) (ih _ h.2.1 h.2.2)
    rw [w.average_scale,w.average_potential] at prev
    have pr := (w.stay_unit R (n+1) x).2
    rw [stay,ite_eq_right hx,ite_eq_right hy] at pr ⊢
    have variance_part := mul_le_mul_of_nonneg_left pr w.variance_positive.le
    push_cast
    nlinarith

/-- An upper bound for surviving through time n from an arbitrary nonnegative starting height. -/
theorem survive_bound (w : Walk) (n : ℕ) (x : ℝ) (hx : 0 ≤ x) :
    w.survive n x ≤ (1+4/w.variance)*(x+1)/Real.sqrt ((n:ℝ)+1) := by
  let v := w.variance
  have vp : 0 < v := w.variance_positive
  have ww : 0 ≤ 4/v := by positivity
  cases n with
  | zero =>
    simp [survive,not_lt.mpr hx]
    nlinarith
  | succ n =>
    let nR : ℝ := (n:ℝ)+1
    let R := Real.sqrt (nR+1)
    have nR1 : 1 ≤ nR := by dsimp [nR]; linarith [Nat.cast_nonneg (α := ℝ) n]
    have nRp : 0 < nR := by linarith
    have R1 : 1 ≤ R := by
      simpa only [R,Real.sqrt_one] using Real.sqrt_le_sqrt (show (1:ℝ) ≤ nR+1 by linarith)
    have Rp : 0 < R := by linarith
    have R2 : R^2=nR+1 := Real.sq_sqrt (by linarith)
    have shape : Real.sqrt (((n+1:ℕ):ℝ)+1)=R := by simp [R,nR]
    rw [shape,le_div_iff₀ Rp]
    have top := w.upper_bound R (n+1) x (by linarith)
    have top' : R*w.upper R (n+1) x ≤ x+1 :=
      (mul_le_mul_of_nonneg_right (by linarith : R ≤ R+1) (w.upper_unit R (n+1) x).1).trans top
    have inside' : R*w.stay R (n+1) x ≤ (4/v)*(x+1) := by
      by_cases high : R < x
      · rw [stay,ite_eq_right (not_lt.mpr hx),ite_eq_left high,mul_zero]
        positivity
      have area := w.stay_bound R (n+1) x (by linarith) (by linarith)
      change (v*((n+1:ℕ):ℝ))*w.stay R (n+1) x ≤ (x+1)*(R+1-x) at area
      have nRcast : (((n+1:ℕ):ℝ))=nR := by simp [nR]
      rw [nRcast] at area
      have area' := area.trans (mul_le_mul_of_nonneg_left (by linarith : R+1-x ≤ R+1) (by linarith : 0 ≤ x+1))
      have Rlen : R*(R+1) ≤ 4*nR := by
        have t := mul_le_mul_of_nonneg_left R1 Rp.le
        nlinarith
      have A := mul_le_mul_of_nonneg_left area' Rp.le
      have B := mul_le_mul_of_nonneg_left Rlen (by linarith : 0 ≤ x+1)
      have mult : (R*w.stay R (n+1) x)*(v*nR) ≤ ((4/v)*(x+1))*(v*nR) := by
        have form : ((4/v)*(x+1))*(v*nR)=(x+1)*(4*nR) := by field_simp
        rw [form]
        exact (show (R*w.stay R (n+1) x)*(v*nR) ≤ R*((x+1)*(R+1)) by simpa only [mul_assoc,mul_left_comm,mul_comm] using A).trans
          (show R*((x+1)*(R+1)) ≤ (x+1)*(4*nR) by simpa only [mul_assoc,mul_left_comm,mul_comm] using B)
      exact le_of_mul_le_mul_right mult (mul_pos vp nRp)
    have total := mul_le_mul_of_nonneg_right (w.survive_le_stop R (n+1) x) Rp.le
    rw [add_mul,mul_comm (w.stay R _ _) R,mul_comm (w.upper R _ _) R] at total
    change w.survive (n+1) x*R ≤ (1+4/v)*(x+1)
    linarith

end Walk

#print axioms Walk.survive_bound

end CollatzConjecture.SparseBallot
