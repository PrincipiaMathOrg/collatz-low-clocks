import Collatz.Community.Ledger.CycleWordRotation

/-!
# Every state of a nontrivial integral cycle is at least three

If a positive word `w` has positive cycle denominator, integral root and root `≠ 1`, every state
of its realized cycle is odd and `≠ 1`, hence `≥ 3`. With one step `2^a y = 3x + 1 ≤ (10/3) x`
this gives `3^|w| · 2^(Σw) ≤ 10^|w|`, i.e. `Σw ≤ |w| · log₂(10/3)` (sharper than `Σw < 2|w|`).
-/

namespace CollatzConjecture.CycleWordStateBound

open CollatzConjecture.CycleWordRotation

theorem affine_det {w : List ℕ} {x y y' : ℕ} (h1 : AffineWord w x y) (h2 : AffineWord w x y') :
    y = y' := by
  induction h1 generalizing y' with
  | nil x => cases h2; rfl
  | cons hstep _ ih =>
    cases h2 with
    | cons hstep' h2' =>
      have he := Nat.eq_of_mul_eq_mul_left (by positivity) (hstep.trans hstep'.symm)
      subst he
      exact ih h2'

theorem step_bound (M : ℕ) {w : List ℕ} {x z : ℕ} (h : AffineWord w x z) :
    (∀ u v y, w = u ++ v → AffineWord u x y → M ≤ y) →
      M ^ w.length * 2 ^ w.sum * z ≤ (3 * M + 1) ^ w.length * x := by
  induction h with
  | nil x => intro _; simp
  | @cons a w x y z hstep htail ih =>
    intro hall
    have hx : M ≤ x := hall [] (a :: w) x (by simp) (.nil x)
    have ih' := ih (fun u v y' hw hu => hall (a :: u) v y' (by simp [hw]) (.cons hstep hu))
    simp only [List.length_cons, List.sum_cons]
    have e1 : M ^ (w.length + 1) * 2 ^ (a + w.sum) * z =
        M * 2 ^ a * (M ^ w.length * 2 ^ w.sum * z) := by ring
    have e2 : (3 * M + 1) ^ (w.length + 1) * x = (3 * M + 1) ^ w.length * ((3 * M + 1) * x) := by
      ring
    rw [e1, e2]
    calc M * 2 ^ a * (M ^ w.length * 2 ^ w.sum * z)
        ≤ M * 2 ^ a * ((3 * M + 1) ^ w.length * y) := Nat.mul_le_mul_left _ ih'
      _ = (3 * M + 1) ^ w.length * (M * (2 ^ a * y)) := by ring
      _ = (3 * M + 1) ^ w.length * (M * (3 * x + 1)) := by rw [hstep]
      _ ≤ (3 * M + 1) ^ w.length * ((3 * M + 1) * x) := by
          apply Nat.mul_le_mul_left
          nlinarith

theorem state_ge_three (w : List ℕ) (ha : ∀ a ∈ w, 0 < a) (hne : w ≠ [])
    (hd : 0 < cycleDenominator w) (hi : (cycleRoot w).den = 1) (hroot : cycleRoot w ≠ 1)
    (u v : List ℕ) (hw : w = u ++ v) (y : ℕ) (hu : AffineWord u (cycleValue w) y) : 3 ≤ y := by
  subst hw
  have hfull := affineWord_of_integral_root hd hi
  obtain ⟨y', hu', hv'⟩ := affine_split hfull
  have hyy := affine_det hu hu'
  subst hyy
  have hne' : v ++ u ≠ [] := by
    intro h
    apply hne
    simp only [List.append_eq_nil_iff] at h ⊢
    exact ⟨h.2, h.1⟩
  obtain ⟨hd', hi', hr'⟩ := rotate_nontrivial u v ha hne' hd hi hroot
  have hvu : AffineWord (v ++ u) y y := affine_append hv' hu
  have hr := cycleRoot_of_affineWord hne' hvu
  have ha' : ∀ a ∈ v ++ u, 0 < a := by
    intro a hm
    apply ha
    simp only [List.mem_append] at hm ⊢
    tauto
  have hodd := cycleValue_not_even hd' hi' ha'
  have hcv := cycleRoot_eq_cycleValue hd' hi'
  rw [hr] at hcv
  have hy : y = cycleValue (v ++ u) := by exact_mod_cast hcv
  rw [← hy] at hodd
  have hy1 : y ≠ 1 := by
    intro h1
    apply hr'
    rw [hr, h1]
    norm_num
  rcases Nat.even_or_odd y with he | ho
  · exact (hodd he).elim
  · obtain ⟨k, hk⟩ := ho
    omega

theorem pow_bound (w : List ℕ) (ha : ∀ a ∈ w, 0 < a) (hne : w ≠ [])
    (hd : 0 < cycleDenominator w) (hi : (cycleRoot w).den = 1) (hroot : cycleRoot w ≠ 1) :
    3 ^ w.length * 2 ^ w.sum ≤ 10 ^ w.length := by
  have hfull := affineWord_of_integral_root hd hi
  have hb := step_bound 3 hfull
    (fun u v y hw hu => state_ge_three w ha hne hd hi hroot u v hw y hu)
  have hX : 0 < cycleValue w := by
    have hodd := cycleValue_not_even hd hi ha
    rcases Nat.eq_zero_or_pos (cycleValue w) with h0 | h0
    · exact (hodd ⟨0, by omega⟩).elim
    · exact h0
  norm_num at hb
  exact Nat.le_of_mul_le_mul_right hb hX

end CollatzConjecture.CycleWordStateBound
