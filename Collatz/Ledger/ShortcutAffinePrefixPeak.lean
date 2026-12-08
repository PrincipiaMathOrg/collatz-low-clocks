import Collatz.Ledger.ShortcutHeightCap

/-! # A finite maximal inequality on shortcut parity words -/

namespace CollatzConjecture

open Finset Function
open scoped Classical

/-- The affine shortcut operation for a specified parity, with true for even. -/
noncomputable def shortcutParityAffineStep (b : Bool) (x : ℝ) : ℝ :=
  if b then x/2 else (3*x+1)/2

private theorem shortcutParityAffineStep_mono (b : Bool) : Monotone (shortcutParityAffineStep b) := by
  intro x y hxy
  cases b <;> simp only [shortcutParityAffineStep, Bool.false_eq_true, ite_false, ite_true] <;> linarith

private theorem shortcutParityAffineStep_actual (n : ℕ) :
    shortcutParityAffineStep (decide (Even n)) (n : ℝ) = (shortcutStep n : ℝ) := by
  by_cases he : Even n
  · have hn : 2*shortcutStep n = n := by
      rw [shortcutStep, ite_eq_left he]
      have := Nat.even_iff.mp he
      omega
    have hr : 2*(shortcutStep n : ℝ) = (n : ℝ) := by exact_mod_cast hn
    simp [shortcutParityAffineStep, he]
    linarith
  · have hn : 2*shortcutStep n = 3*n+1 := by
      rw [shortcutStep, ite_eq_right he]
      rw [Nat.even_iff] at he
      omega
    have hr : 2*(shortcutStep n : ℝ) = 3*(n : ℝ)+1 := by exact_mod_cast hn
    simp [shortcutParityAffineStep, he]
    linarith

/-- Whether a prescribed affine word crosses the level by its last clock,
including its initial state. -/
def shortcutAffineWordCrosses (R : ℝ) :
    (h : ℕ) → (Fin h → Bool) → ℝ → Prop
  | 0, _, x => R ≤ x
  | h+1, w, x => R ≤ x ∨
      shortcutAffineWordCrosses R h (Fin.tail w) (shortcutParityAffineStep (w 0) x)

noncomputable def shortcutAffineCrossingWordCount (R x : ℝ) (h : ℕ) : ℝ :=
  ∑ w : Fin h → Bool, if shortcutAffineWordCrosses R h w x then 1 else 0

private theorem shortcutAffineCrossingWordCount_eq_card (R x : ℝ) (h : ℕ) :
    shortcutAffineCrossingWordCount R x h =
      ((univ.filter fun w : Fin h → Bool => shortcutAffineWordCrosses R h w x).card : ℝ) := by
  classical
  unfold shortcutAffineCrossingWordCount
  rw [← sum_filter]
  simp

private def shortcutParityWordCons (h : ℕ) :
    Bool × (Fin h → Bool) ≃ (Fin (h+1) → Bool) where
  toFun p := Fin.cons p.1 p.2
  invFun w := (w 0, Fin.tail w)
  left_inv p := by simp
  right_inv w := by simp

private theorem shortcutAffineCrossingWordCount_succ_of_lt {R x : ℝ} (hx : x < R) (h : ℕ) :
    shortcutAffineCrossingWordCount R x (h+1) =
      shortcutAffineCrossingWordCount R (x/2) h +
        shortcutAffineCrossingWordCount R ((3*x+1)/2) h := by
  classical
  let f (w : Fin (h+1) → Bool) : ℝ :=
    if shortcutAffineWordCrosses R (h+1) w x then 1 else 0
  change (∑ w, f w) = _
  rw [← Equiv.sum_comp (shortcutParityWordCons h) f, Fintype.sum_prod_type]
  simp [shortcutAffineCrossingWordCount, shortcutParityWordCons, f,
    shortcutAffineWordCrosses, not_le_of_gt hx, shortcutParityAffineStep, add_comm]

/-- Fair affine shortcut words satisfy a maximal estimate at finite time.
The additive half-unit on the odd branch increases the average by \(1/4\)
at each layer before the first crossing. -/
theorem shortcutAffineCrossingWordCount_mul_le (R : ℝ) (h : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    R * shortcutAffineCrossingWordCount R x h ≤ (2 : ℝ)^h*(x+(h : ℝ)/4) := by
  classical
  induction h generalizing x with
  | zero =>
    by_cases hr : R ≤ x
    · simp [shortcutAffineCrossingWordCount, shortcutAffineWordCrosses, hr]
    · simpa [shortcutAffineCrossingWordCount, shortcutAffineWordCrosses, hr] using hx
  | succ h ih =>
    by_cases hr : R ≤ x
    · have hcard : shortcutAffineCrossingWordCount R x (h+1) = (2 : ℝ)^(h+1) := by
        rw [shortcutAffineCrossingWordCount_eq_card]
        simp [shortcutAffineWordCrosses, hr]
      rw [hcard, mul_comm R]
      exact mul_le_mul_of_nonneg_left (by linarith only [hr, show (0 : ℝ) ≤ (h+1 : ℕ) by positivity])
        (by positivity)
    · rw [shortcutAffineCrossingWordCount_succ_of_lt (lt_of_not_ge hr), mul_add]
      calc
        _ ≤ (2 : ℝ)^h*(x/2+(h : ℝ)/4) +
            (2 : ℝ)^h*((3*x+1)/2+(h : ℝ)/4) :=
          add_le_add (ih (by positivity)) (ih (by positivity))
        _ = _ := by rw [pow_succ]; push_cast; ring

/-- A positive-integer path dominated initially by \(x\) is dominated by the
affine word started at \(x\) for the same actual parity sequence. -/
theorem shortcutAffineWordCrosses_of_actual {R x : ℝ} {h n : ℕ} (hx : (n : ℝ) ≤ x)
    (hcross : ∃ j ≤ h, R ≤ (shortcutStep^[j] n : ℝ)) :
    shortcutAffineWordCrosses R h (shortcutParityWord h n) x := by
  induction h generalizing n x with
  | zero =>
    obtain ⟨j,hj,hh⟩ := hcross
    have hj0 : j = 0 := by omega
    have hRn : R ≤ (n : ℝ) := by simpa [hj0] using hh
    exact hRn.trans hx
  | succ h ih =>
    obtain ⟨j,hj,hh⟩ := hcross
    rw [shortcutAffineWordCrosses]
    cases j with
    | zero => exact Or.inl ((show R ≤ (n : ℝ) by simpa using hh).trans hx)
    | succ j =>
      right
      have htail : Fin.tail (shortcutParityWord (h+1) n) = shortcutParityWord h (shortcutStep n) := by
        funext i
        simp [Fin.tail, shortcutParityWord, iterate_succ_apply]
        by_cases he : Even (shortcutStep^[i.val] (shortcutStep n)) <;> simp [he]
      have hhead : shortcutParityWord (h+1) n 0 = decide (Even n) := by
        by_cases he : Even n <;> simp [shortcutParityWord, he]
      rw [htail,hhead]
      apply ih
      · rw [← shortcutParityAffineStep_actual n]
        exact shortcutParityAffineStep_mono _ hx
      · exact ⟨j,by omega,by simpa only [iterate_succ_apply] using hh⟩

/-- At full binary resolution, the same maximal bound applies to the count
of actual shortcut starts below \(A\) that cross the tested height by clock \(h\). -/
theorem shortcut_crossBy_dyadic_card_mul_le {A h : ℕ} (hAh : A ≤ 2^h) {R : ℝ} (hR : 0 ≤ R) :
    R * (((range A).filter fun n => ∃ j ≤ h, R ≤ (shortcutStep^[j] n : ℝ)).card : ℝ) ≤
      (2 : ℝ)^h*((A : ℝ)+(h : ℝ)/4) := by
  classical
  let S := (range A).filter fun n => ∃ j ≤ h, R ≤ (shortcutStep^[j] n : ℝ)
  have himage : (S.image (shortcutParityWord h)).card = S.card :=
    card_shortcutParityWord_image_of_lt S (fun n hn => (mem_range.mp (mem_filter.mp hn).1).trans_le hAh)
  have hsub : S.image (shortcutParityWord h) ⊆
      univ.filter (fun w => shortcutAffineWordCrosses R h w (A : ℝ)) := by
    intro w hw
    obtain ⟨n,hn,rfl⟩ := mem_image.mp hw
    have hsn := mem_filter.mp hn
    exact mem_filter.mpr ⟨mem_univ _, shortcutAffineWordCrosses_of_actual
      (by exact_mod_cast (mem_range.mp hsn.1).le) hsn.2⟩
  have hc : (S.card : ℝ) ≤ shortcutAffineCrossingWordCount R (A : ℝ) h := by
    rw [shortcutAffineCrossingWordCount_eq_card]
    exact_mod_cast himage ▸ card_le_card hsub
  exact (mul_le_mul_of_nonneg_left hc hR).trans
    (shortcutAffineCrossingWordCount_mul_le R h (by positivity : (0 : ℝ) ≤ A))

#print axioms shortcutAffineCrossingWordCount_mul_le
#print axioms shortcutAffineWordCrosses_of_actual
#print axioms shortcut_crossBy_dyadic_card_mul_le

end CollatzConjecture
