import Collatz.Community.Ledger.LabelledAvoidance

namespace CollatzConjecture.ComplementaryArcGraph

/-- The shared LabelledAvoidance counting lemma, retaining this module's
original argument order for its modular specialization. -/
theorem card_add_labels_le {α β : Type*} [Fintype α] [Fintype β] {k : ℕ}
    (B : Fin k → α) (hinj : Function.Injective B)
    (T : α → α) (hfixed : ∀ a, T a ≠ a)
    (hforward : ∀ i j : Fin k, i < j → B j ≠ T (B i))
    (π : α → β) (hsurj : Function.Surjective π) (hpres : ∀ a, π (T a) = π a) :
    k + Fintype.card β ≤ Fintype.card α := by
  exact CollatzConjecture.LabelledAvoidance.card_add_labels_le
    π hsurj T hpres hfixed B hinj hforward

#print axioms card_add_labels_le

/-- For a linearly indexed sequence, excluding forward zero differences
already gives injectivity. -/
theorem injective_of_no_forward_zero {A : Type*} [AddGroup A] {k : ℕ}
    (B : Fin k → A) (hzero : ∀ i j : Fin k, i < j → B j - B i ≠ 0) :
    Function.Injective B := by
  intro i j he
  by_contra hne
  rcases lt_or_gt_of_ne hne with hij | hji
  · exact hzero i j hij (by rw [he, sub_self])
  · exact hzero j i hji (by rw [he, sub_self])

/-- The exact finite residue-graph bound from audit G21. Only forward
differences are excluded; the nonzero displacement hypothesis is essential. -/
theorem card_le_modulus_sub_gcd {m k tau : ℕ} (hm : 0 < m)
    (htau : (tau : ZMod m) ≠ 0) (B : Fin k → ZMod m)
    (havoid : ∀ i j : Fin k, i < j →
      B j - B i ≠ 0 ∧ B j - B i ≠ (tau : ZMod m)) :
    k ≤ m - Nat.gcd m tau := by
  classical
  let : NeZero m := ⟨by omega⟩
  let g := Nat.gcd m tau
  have hg : 0 < g := Nat.gcd_pos_of_pos_left tau hm
  let : NeZero g := ⟨by omega⟩
  let π : ZMod m →+* ZMod g :=
    ZMod.castHom (show g ∣ m from Nat.gcd_dvd_left m tau) (ZMod g)
  have hzero : π (tau : ZMod m) = 0 := by
    rw [map_natCast]
    obtain ⟨c, hc⟩ := (show g ∣ tau from Nat.gcd_dvd_right m tau)
    rw [hc, Nat.cast_mul, ZMod.natCast_self, zero_mul]
  have honto : Function.Surjective π := by
    intro y
    refine ⟨(y.val : ZMod m), ?_⟩
    rw [map_natCast]
    exact ZMod.natCast_zmod_val y
  have hpres (a : ZMod m) : π (a + (tau : ZMod m)) = π a := by
    rw [map_add, hzero, add_zero]
  have hfixed (a : ZMod m) : a + (tau : ZMod m) ≠ a := by
    intro h
    apply htau
    exact add_left_cancel (show a + (tau : ZMod m) = a + 0 by simpa using h)
  have hinj := injective_of_no_forward_zero B (fun i j hij => (havoid i j hij).1)
  have hforward : ∀ i j : Fin k, i < j → B j ≠ B i + (tau : ZMod m) := by
    intro i j hij he
    apply (havoid i j hij).2
    rw [he]
    abel
  have hh := card_add_labels_le B hinj (fun a : ZMod m => a + (tau : ZMod m))
    hfixed hforward π honto hpres
  have hb : k + g ≤ m := by simpa only [ZMod.card] using hh
  change k ≤ m - g
  omega

/-- Crossing the exact threshold forces a forward zero or tau difference. -/
theorem exists_forward_difference {m k tau : ℕ} (hm : 0 < m)
    (htau : (tau : ZMod m) ≠ 0) (B : Fin k → ZMod m)
    (hlarge : m - Nat.gcd m tau < k) :
    ∃ i j : Fin k, i < j ∧
      (B j - B i = 0 ∨ B j - B i = (tau : ZMod m)) := by
  by_contra h
  have havoid : ∀ i j : Fin k, i < j →
      B j - B i ≠ 0 ∧ B j - B i ≠ (tau : ZMod m) := by
    intro i j hij
    constructor
    · intro hz
      exact h ⟨i, j, hij, Or.inl hz⟩
    · intro ht
      exact h ⟨i, j, hij, Or.inr ht⟩
  have hh := card_le_modulus_sub_gcd hm htau B havoid
  omega

/-- In the coprime-displacement case, at least one residue is omitted. -/
theorem card_lt_of_coprime {m k tau : ℕ} (hm : 0 < m)
    (htau : (tau : ZMod m) ≠ 0) (B : Fin k → ZMod m)
    (havoid : ∀ i j : Fin k, i < j →
      B j - B i ≠ 0 ∧ B j - B i ≠ (tau : ZMod m))
    (hcop : Nat.Coprime m tau) : k < m := by
  have hh := card_le_modulus_sub_gcd hm htau B havoid
  rw [hcop.gcd_eq_one] at hh
  omega

def sharpSequence : Fin 4 → ZMod 6 := ![4, 2, 5, 3]

theorem sharp_sequence_avoids :
    ∀ i j : Fin 4, i < j →
      sharpSequence j - sharpSequence i ≠ 0 ∧
      sharpSequence j - sharpSequence i ≠ (2 : ZMod 6) := by
  decide

theorem sharp_sequence_attains : 4 = 6 - Nat.gcd 6 2 := by decide

/-- The nonzero residue hypothesis cannot be removed. -/
theorem zero_displacement_counterexample :
    ∃ B : Fin 3 → ZMod 3,
      (∀ i j : Fin 3, i < j →
        B j - B i ≠ 0 ∧ B j - B i ≠ (0 : ZMod 3)) ∧
      ¬ (3 ≤ 3 - Nat.gcd 3 0) := by
  refine ⟨fun i => (i.val : ZMod 3), ?_, ?_⟩
  · decide
  · decide

#print axioms injective_of_no_forward_zero
#print axioms card_le_modulus_sub_gcd
#print axioms exists_forward_difference
#print axioms card_lt_of_coprime
#print axioms sharp_sequence_avoids
#print axioms sharp_sequence_attains
#print axioms zero_displacement_counterexample

end CollatzConjecture.ComplementaryArcGraph
