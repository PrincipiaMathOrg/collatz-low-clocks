import Collatz.Ledger.CycleRealization

/-!
# Rotating a nontrivial integral cycle word

If a positive word `u ++ v` has positive cycle denominator, integral root and root `≠ 1`, then
so does its rotation `v ++ u`. Hence the Cycle Arithmetic open step may assume the word starts
with `1` (every nontrivial integral word contains `1`, `one_mem_of_nontrivial_integral_root`).
-/

namespace CollatzConjecture.CycleWordRotation

theorem affine_append {p q : List ℕ} {b x z : ℕ} (hp : AffineWord p b x)
    (hq : AffineWord q x z) : AffineWord (p ++ q) b z := by
  revert hq
  induction hp with
  | nil => intro hq; simpa using hq
  | cons hstep _ ih => intro hq; exact .cons hstep (ih hq)

theorem affine_split {u v : List ℕ} {x z : ℕ} (h : AffineWord (u ++ v) x z) :
    ∃ y, AffineWord u x y ∧ AffineWord v y z := by
  induction u generalizing x with
  | nil => exact ⟨x, .nil x, by simpa using h⟩
  | cons a u ih =>
    rw [List.cons_append] at h
    cases h with
    | cons hstep htail =>
      obtain ⟨y, h1, h2⟩ := ih htail
      exact ⟨y, .cons hstep h1, h2⟩

theorem rotate_nontrivial (u v : List ℕ) (ha : ∀ a ∈ u ++ v, 0 < a) (hne : v ++ u ≠ [])
    (hd : 0 < cycleDenominator (u ++ v)) (hi : (cycleRoot (u ++ v)).den = 1)
    (hroot : cycleRoot (u ++ v) ≠ 1) :
    0 < cycleDenominator (v ++ u) ∧ (cycleRoot (v ++ u)).den = 1 ∧ cycleRoot (v ++ u) ≠ 1 := by
  have hw := affineWord_of_integral_root hd hi
  obtain ⟨y, hu, hv⟩ := affine_split hw
  have hvu : AffineWord (v ++ u) y y := affine_append hv hu
  have hr := cycleRoot_of_affineWord hne hvu
  refine ⟨cycleDenominator_pos_of_affineWord hne hvu, by simp [hr], ?_⟩
  intro h1
  rw [hr] at h1
  have hy : y = 1 := by exact_mod_cast h1
  have hvpos : ∀ a ∈ v, 0 < a := fun a hm => ha a (List.mem_append_right u hm)
  have hiter := iterate_of_affineWord hv hvpos
  rw [hy] at hiter
  have hodd := cycleValue_not_even hd hi ha
  have hx1 : cycleValue (u ++ v) = 1 := by
    rcases iterate_one_mem (v.length + v.sum) with h | h | h <;> rw [h] at hiter
    · exact hiter.symm
    · exact (hodd (hiter ▸ (by decide : Even (2 : ℕ)))).elim
    · exact (hodd (hiter ▸ (by decide : Even (4 : ℕ)))).elim
  exact hroot (by rw [cycleRoot_eq_cycleValue hd hi, hx1]; norm_num)

/-- The open step may be checked only on words whose first exponent is `1`. -/
theorem long_words_of_head_one (n : ℕ)
    (hhead : ∀ t : List ℕ, n ≤ t.length + 1 → (∀ a ∈ 1 :: t, 0 < a) →
      0 < cycleDenominator (1 :: t) → (cycleRoot (1 :: t)).den = 1 → cycleRoot (1 :: t) = 1)
    (w : List ℕ) (hlen : n ≤ w.length) (ha : ∀ a ∈ w, 0 < a) (hd : 0 < cycleDenominator w)
    (hi : (cycleRoot w).den = 1) : cycleRoot w = 1 := by
  by_contra hroot
  have h1 := one_mem_of_nontrivial_integral_root ha hd hi hroot
  obtain ⟨u, t, rfl⟩ := List.append_of_mem h1
  have hrot := rotate_nontrivial u (1 :: t) ha (by simp) hd hi hroot
  have heq : (1 :: t) ++ u = 1 :: (t ++ u) := rfl
  rw [heq] at hrot
  apply hrot.2.2
  apply hhead (t ++ u)
  · simp only [List.length_append, List.length_cons] at hlen ⊢; omega
  · intro a hm
    apply ha
    simp only [List.mem_cons, List.mem_append] at hm ⊢
    tauto
  · exact hrot.1
  · exact hrot.2.1

end CollatzConjecture.CycleWordRotation
