import Collatz.Ledger.EvenTriplingReduction

namespace CollatzConjecture.LocalQRadius
open Function
open private evenTripling_four_digit_lift evenTripling_positive_phase_links evenTripling_odd
  evenTripling_odd_step evenTripling_halve evenTripling_iterate evenTripling_positive_replay
  from Collatz.Ledger.EvenTriplingReduction

set_option maxRecDepth 10000
set_option maxHeartbeats 1500000
set_option exponentiation.threshold 4096

abbrev Bank (P : ℕ → Prop) (R : ℕ) : Prop :=
  ∀ c : ℕ, 0 < c → c % 9 = 1 → c ≤ R → (P c ↔ P (9*c-1))

abbrev Inv (P : ℕ → Prop) : Prop := ∀ x, P x ↔ P (shortcutStep x)

theorem one {P : ℕ → Prop} (hp : Inv P) {R r : ℕ} (bank : Bank P R)
    (hr : r % 4 = 1) (hr3 : r % 3 = 1) (bound : r ≤ R) : P r ↔ P (3*r) := by
  have h12 : r % 12 = 1 := by omega
  let b := (3 * r + 1) / 4
  have hb : 0 < b := by dsimp [b]; omega
  have hb9 : b % 9 = 1 := by dsimp [b]; omega
  have hrOdd : ¬ Even r := Nat.not_even_iff_odd.mpr (Nat.odd_iff.mpr (by omega))
  have hrEven : Even ((3 * r + 1) / 2) := Nat.even_iff.mpr (by omega)
  have hleft : shortcutStep (shortcutStep r) = b := by
    simp only [shortcutStep, ite_eq_right hrOdd, ite_eq_left hrEven]
    dsimp [b]
    omega
  have h3rOdd : ¬ Even (3 * r) := Nat.not_even_iff_odd.mpr (Nat.odd_iff.mpr (by omega))
  have h3rNextOdd : ¬ Even ((3 * (3 * r) + 1) / 2) :=
    Nat.not_even_iff_odd.mpr (Nat.odd_iff.mpr (by omega))
  have hright : shortcutStep (shortcutStep (3 * r)) = 9 * b - 1 := by
    simp only [shortcutStep, ite_eq_right h3rOdd, ite_eq_right h3rNextOdd]
    dsimp [b]
    omega
  have hL := (hp r).trans (hp (shortcutStep r))
  have hR := (hp (3 * r)).trans (hp (shortcutStep (3 * r)))
  rw [hleft] at hL
  rw [hright] at hR
  exact hL.trans ((bank b hb hb9 (by dsimp only [b]; omega)).trans hR.symm)

theorem phases {P : ℕ → Prop} (hp : Inv P) {R q : ℕ} (bank : Bank P R)
    (hq : Odd q) (hq3 : 3 ∣ q) (budget : 1+32*q ≤ R) :
    (P (3*q) ↔ P (27*q+2)) ∧ (P (27*q+2) ↔ P (9*q)) := by
  have hmod := Nat.mod_eq_zero_of_dvd hq3
  exact evenTripling_positive_phase_links hp hq
    (one hp bank (by omega) (by omega) (by omega))
    (one hp bank (by omega) (by omega) budget)

theorem powers {P : ℕ → Prop} (hp : Inv P) {R m : ℕ} (bank : Bank P R)
    (hm : Odd m) (d : ℕ) (budget : 1+32*(3^(d+1)*m) ≤ R) :
    P (3^(d+2)*m) ↔ P (9*m) := by
  induction d with
  | zero => rfl
  | succ d ih =>
    let q := 3^(d+1)*m
    have hqo : Odd q := ((by decide : Odd (3 : ℕ)).pow).mul hm
    have hq3 : 3 ∣ q := by dsimp only [q]; rw [pow_succ', mul_assoc]; exact dvd_mul_right 3 _
    have hm' : 3^(d+1)*m ≤ 3^(d+1+1)*m :=
      Nat.mul_le_mul_right m (Nat.pow_le_pow_right (by decide) (by omega))
    have short : 1+32*q ≤ R := by dsimp only [q]; omega
    have h := phases hp bank hqo hq3 short
    have hlo : 3*q = 3^(d+2)*m := by dsimp only [q]; rw [pow_succ']; ring
    have hhi : 9*q = 3^(d+1+2)*m := by dsimp only [q]; rw [pow_add]; ring
    rw [hlo,hhi] at h
    exact (h.1.trans h.2).symm.trans (ih short)

theorem nine {P : ℕ → Prop} (hp : Inv P) {R m : ℕ} (bank : Bank P R)
    (hm : Odd m) (hm3 : m % 3 ≠ 0) (budget : 2^65*m ≤ R) :
    P m ↔ P (9*m) := by
  obtain ⟨i, hi⟩ := evenTripling_four_digit_lift m hm3
  let j := i.val + 1
  let k := j + 3
  let w := 4 ^ k * ((m % 3) * m)
  have mp : 0 < m := by have u := Nat.odd_iff.mp hm; omega
  have jb : j ≤ 27 := by dsimp only [j]; have hi' := i.isLt; omega
  have kb : k ≤ 30 := by dsimp only [k]; omega
  have scaleW : w ≤ (4^30*2)*m := by
    dsimp only [w]
    rw [← Nat.mul_assoc]
    exact Nat.mul_le_mul_right m
      (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) kb) (by omega))
  have scaleQ : 3^(j+1)*m ≤ 3^28*m :=
    Nat.mul_le_mul_right m (Nat.pow_le_pow_right (by decide) (by omega))
  have powerBank : 1+32*(3^(j+1)*m) ≤ R := by
    norm_num1 at scaleQ budget ⊢
    omega
  have hw81 : w % 81 = 1 := hi
  let b := 72 * (w / 81) + 1
  have hb : 9 * b = 8 * w + 1 := by dsimp only [b]; omega
  have hb8 : b % 8 = 1 := by dsimp only [b]; omega
  have hb9 : b % 9 = 1 := by dsimp only [b]; omega
  have hstep : shortcutStep^[3] b = 1 + w := by
    rw [show b = 1 + 2 ^ 3 * (b / 8) by omega, shortcutIterate_add_pow,
      show shortcutStep^[3] 1 = 2 by decide, show shortcutSlope 3 1 = 9 by decide]
    omega
  have hscale : P (8 * w) ↔ P ((m % 3) * m) := by
    apply (evenTripling_halve hp 3 w).trans
    rw [show w = 2 ^ (2 * k) * ((m % 3) * m) by dsimp only [w]; rw [pow_mul]; norm_num]
    exact evenTripling_halve hp (2 * k) _
  have hb_m : P b ↔ P m := by
    have h := bank b (by omega) hb9 (by norm_num1 at scaleW budget; omega)
    rw [show 9 * b - 1 = 8 * w by omega] at h
    apply h.trans (hscale.trans ?_)
    by_cases hm₁ : m % 3 = 1
    · simp [hm₁]
    · rw [show m % 3 = 2 by omega]
      exact evenTripling_halve hp 1 m
  have hreplay := evenTripling_iterate hp (evenTripling_positive_replay k ((m % 3) * m))
  have hphase : P (1 + 3 ^ k * ((m % 3) * m)) ↔ P (3 ^ (j + 2) * m) := by
    by_cases hm₁ : m % 3 = 1
    · rw [hm₁, one_mul, show 1 + 3 ^ k * m = 3 * (3 ^ (j + 2) * m) + 1 by
        dsimp only [k]; rw [pow_succ]; ring]
      exact (evenTripling_odd hp (((by decide : Odd (3 : ℕ)).pow).mul hm)).symm
    · rw [show m % 3 = 2 by omega]
      have hao : Odd (1 + 3 ^ k * (2 * m)) := by
        rw [Nat.odd_iff, show 1 + 3 ^ k * (2 * m) = 2 * (3 ^ k * m) + 1 by ring]
        omega
      have h := evenTripling_odd_step hp hao (b := 27 * (3 ^ (j + 1) * m) + 2) (by
        dsimp only [k]
        rw [show j + 3 = (j + 1) + 2 by omega, pow_add]
        ring)
      let q := 3 ^ (j + 1) * m
      have hqo : Odd q := ((by decide : Odd (3 : ℕ)).pow).mul hm
      have hq3 : 3 ∣ q := by dsimp only [q]; rw [pow_succ', mul_assoc]; exact dvd_mul_right 3 _
      have hbottom := (phases hp bank hqo hq3 powerBank).1.symm
      rw [show 3 * q = 3 ^ (j + 2) * m by dsimp only [q]; rw [pow_succ']; ring] at hbottom
      exact h.trans hbottom
  exact hb_m.symm.trans ((evenTripling_iterate hp hstep).trans
    (hreplay.trans (hphase.trans (powers hp bank hm j powerBank))))

#print axioms nine
end CollatzConjecture.LocalQRadius
