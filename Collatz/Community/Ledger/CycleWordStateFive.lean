import Collatz.Community.Ledger.CycleWordStateBound

/-!
# Every state of a nontrivial integral cycle is at least five

The last state of a nonempty affine word is `(3x+1)/2^a`, so it is prime to `3`. Together with
oddness and `≠ 1` (`CycleWordStateBound`) every state is `≥ 5`, hence `5^|w| · 2^(Σw) ≤ 16^|w|`.
-/

namespace CollatzConjecture.CycleWordStateFive

open CollatzConjecture.CycleWordRotation CollatzConjecture.CycleWordStateBound

theorem last_not_dvd_three {w : List ℕ} {x z : ℕ} (h : AffineWord w x z) (hne : w ≠ []) :
    ¬ 3 ∣ z := by
  induction h with
  | nil x => exact (hne rfl).elim
  | @cons a w x y z hstep htail ih =>
    by_cases hw : w = []
    · subst hw
      cases htail
      intro h3
      have h3' : 3 ∣ 2 ^ a * y := Dvd.dvd.mul_left h3 _
      rw [hstep] at h3'
      omega
    · exact ih hw

theorem state_ge_five (w : List ℕ) (ha : ∀ a ∈ w, 0 < a) (hne : w ≠ [])
    (hd : 0 < cycleDenominator w) (hi : (cycleRoot w).den = 1) (hroot : cycleRoot w ≠ 1)
    (u v : List ℕ) (hw : w = u ++ v) (y : ℕ) (hu : AffineWord u (cycleValue w) y) : 5 ≤ y := by
  have h3 := state_ge_three w ha hne hd hi hroot u v hw y hu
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
  have hvu : AffineWord (v ++ u) y y := affine_append hv' hu
  have hn3 := last_not_dvd_three hvu hne'
  obtain ⟨hd', hi', _⟩ := rotate_nontrivial u v ha hne' hd hi hroot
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
  rcases Nat.even_or_odd y with he | ho
  · exact (hodd he).elim
  · obtain ⟨k, hk⟩ := ho
    omega

theorem pow_bound_five (w : List ℕ) (ha : ∀ a ∈ w, 0 < a) (hne : w ≠ [])
    (hd : 0 < cycleDenominator w) (hi : (cycleRoot w).den = 1) (hroot : cycleRoot w ≠ 1) :
    5 ^ w.length * 2 ^ w.sum ≤ 16 ^ w.length := by
  have hfull := affineWord_of_integral_root hd hi
  have hb := step_bound 5 hfull
    (fun u v y hw hu => state_ge_five w ha hne hd hi hroot u v hw y hu)
  have hX : 0 < cycleValue w := by
    have hodd := cycleValue_not_even hd hi ha
    rcases Nat.eq_zero_or_pos (cycleValue w) with h0 | h0
    · exact (hodd ⟨0, by omega⟩).elim
    · exact h0
  norm_num at hb
  exact Nat.le_of_mul_le_mul_right hb hX

end CollatzConjecture.CycleWordStateFive
