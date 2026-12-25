import Mathlib.Tactic

/-!
# `(46,324)` receipt arithmetic: forms, union density, Virtual emptiness

Part `lean-2decee4626d2`, from note `n-ae13e75e51`.

Exact arithmetic only: the family forms and residues, the eight
Foot `t`-classes (pairwise disjoint, union count `347009` over the
period `95551488 = 2^17 * 3^6`), the Discounted density bound from
the explicit catalogue hypothesis `t = 1395 mod 2048`, the added
density identity, and emptiness of all `42` affine intersections
between the six `2098`-cylinders and seven Virtual book forms.
Gate membership and Shield/price conclusions are payload
hypotheses, not proved here.
-/

set_option maxHeartbeats 1000000

namespace CollatzConjecture.Receipt46324

attribute [local instance] Classical.propDecidable

/-- The `(46,324)` family at `q = 16457 + 32768 * t`. -/
def cOf (t : ℕ) : ℕ := 46 + 324 * (16457 + 32768 * t)

/-- The owner parent `B = 82 + 576 * q`. -/
def BOf (t : ℕ) : ℕ := 82 + 576 * (16457 + 32768 * t)

theorem forms (t : ℕ) :
    cOf t = 5332114 + 10616832 * t
      ∧ BOf t = 9479314 + 18874368 * t
      ∧ cOf t < BOf t
      ∧ cOf t % 576 = 82
      ∧ cOf t % 147456 = 23698
      ∧ cOf t % 147456 ≠ 65170 := by
  unfold cOf BOf
  omega

/-- Count of a residue class in a full period. -/
theorem card_residue_class {L M r : ℕ} (hM : 0 < M) (hr : r < M)
    (hL : M * (L / M) = L) :
    (Finset.filter (fun t => t % M = r) (Finset.range L)).card
      = L / M := by
  have hset : Finset.filter (fun t => t % M = r) (Finset.range L)
      = Finset.image (fun k => r + M * k) (Finset.range (L / M)) := by
    ext t
    constructor
    · intro ht
      simp only [Finset.mem_filter, Finset.mem_range] at ht
      refine Finset.mem_image.mpr ⟨t / M, ?_, ?_⟩
      · simp only [Finset.mem_range]
        have h1 : M * (t / M) ≤ t := Nat.mul_div_le t M
        by_contra hge
        push_neg at hge
        have h2 : M * (L / M) ≤ M * (t / M) :=
          Nat.mul_le_mul_left M hge
        omega
      · have h := Nat.mod_add_div t M
        rw [ht.2] at h
        omega
    · intro ht
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp ht
      simp only [Finset.mem_range] at hk
      simp only [Finset.mem_filter, Finset.mem_range]
      constructor
      · have h1 : M * k < M * (L / M) :=
          (Nat.mul_lt_mul_left hM).mpr hk
        have h3 : M * (k + 1) ≤ L :=
          (Nat.mul_le_mul_left M hk).trans_eq hL
        have e : M * (k + 1) = M * k + M := by ring
        omega
      · rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr]
  rw [hset, Finset.card_image_of_injective _ (by
    intro a b hab
    dsimp only at hab
    have h1 : M * a = M * b := by omega
    exact Nat.mul_left_cancel hM h1), Finset.card_range]

/-- The period. -/
def period : ℕ := 95551488

/-- A Foot `t`-class as a subset of one period. -/
def classSet (r m : ℕ) : Finset ℕ :=
  Finset.filter (fun t => t % m = r % m) (Finset.range period)

def A0 : Finset ℕ := classSet 35204 32768
def A1 : Finset ℕ := classSet 65567 49152
def A2 : Finset ℕ := classSet 304287 248832
def A3 : Finset ℕ := classSet 17416 16384
def A4 : Finset ℕ := classSet 77892 131072
def A5 : Finset ℕ := classSet 18984 32768
def A6 : Finset ℕ := classSet 539 288
def A7 : Finset ℕ := classSet 353041 186624

def footUnion : Finset ℕ := A0 ∪ A1 ∪ A2 ∪ A3 ∪ A4 ∪ A5 ∪ A6 ∪ A7

theorem card_A0 : A0.card = 2916 := by
  unfold A0 classSet period
  rw [show (35204 % 32768) = 2436 by decide]
  rw [card_residue_class (by decide) (by decide) (by decide)]

theorem card_A1 : A1.card = 1944 := by
  unfold A1 classSet period
  rw [show (65567 % 49152) = 16415 by decide]
  rw [card_residue_class (by decide) (by decide) (by decide)]

theorem card_A2 : A2.card = 384 := by
  unfold A2 classSet period
  rw [show (304287 % 248832) = 55455 by decide]
  rw [card_residue_class (by decide) (by decide) (by decide)]

theorem card_A3 : A3.card = 5832 := by
  unfold A3 classSet period
  rw [show (17416 % 16384) = 1032 by decide]
  rw [card_residue_class (by decide) (by decide) (by decide)]

theorem card_A4 : A4.card = 729 := by
  unfold A4 classSet period
  rw [show (77892 % 131072) = 77892 by decide]
  rw [card_residue_class (by decide) (by decide) (by decide)]

theorem card_A5 : A5.card = 2916 := by
  unfold A5 classSet period
  rw [show (18984 % 32768) = 18984 by decide]
  rw [card_residue_class (by decide) (by decide) (by decide)]

theorem card_A6 : A6.card = 331776 := by
  unfold A6 classSet period
  rw [show (539 % 288) = 251 by decide]
  rw [card_residue_class (by decide) (by decide) (by decide)]

theorem card_A7 : A7.card = 512 := by
  unfold A7 classSet period
  rw [show (353041 % 186624) = 166417 by decide]
  rw [card_residue_class (by decide) (by decide) (by decide)]

theorem disjoint_A0_A1 : Disjoint A0 A1 := by
  rw [Finset.disjoint_left]
  intro t ht1 ht2
  simp only [A0, A1, classSet, Finset.mem_filter, Finset.mem_range] at ht1 ht2
  omega

theorem disjoint_A0_A2 : Disjoint A0 A2 := by
  rw [Finset.disjoint_left]
  intro t ht1 ht2
  simp only [A0, A2, classSet, Finset.mem_filter, Finset.mem_range] at ht1 ht2
  omega

theorem disjoint_A0_A3 : Disjoint A0 A3 := by
  rw [Finset.disjoint_left]
  intro t ht1 ht2
  simp only [A0, A3, classSet, Finset.mem_filter, Finset.mem_range] at ht1 ht2
  omega

theorem disjoint_A0_A4 : Disjoint A0 A4 := by
  rw [Finset.disjoint_left]
  intro t ht1 ht2
  simp only [A0, A4, classSet, Finset.mem_filter, Finset.mem_range] at ht1 ht2
  omega

theorem disjoint_A0_A5 : Disjoint A0 A5 := by
  rw [Finset.disjoint_left]
  intro t ht1 ht2
  simp only [A0, A5, classSet, Finset.mem_filter, Finset.mem_range] at ht1 ht2
  omega

theorem disjoint_A0_A6 : Disjoint A0 A6 := by
  rw [Finset.disjoint_left]
  intro t ht1 ht2
  simp only [A0, A6, classSet, Finset.mem_filter, Finset.mem_range] at ht1 ht2
  omega

theorem disjoint_A0_A7 : Disjoint A0 A7 := by
  rw [Finset.disjoint_left]
  intro t ht1 ht2
  simp only [A0, A7, classSet, Finset.mem_filter, Finset.mem_range] at ht1 ht2
  omega

theorem disjoint_A1_A2 : Disjoint A1 A2 := by
  rw [Finset.disjoint_left]
  intro t ht1 ht2
  simp only [A1, A2, classSet, Finset.mem_filter, Finset.mem_range] at ht1 ht2
  omega

theorem disjoint_A1_A3 : Disjoint A1 A3 := by
  rw [Finset.disjoint_left]
  intro t ht1 ht2
  simp only [A1, A3, classSet, Finset.mem_filter, Finset.mem_range] at ht1 ht2
  omega

theorem disjoint_A1_A4 : Disjoint A1 A4 := by
  rw [Finset.disjoint_left]
  intro t ht1 ht2
  simp only [A1, A4, classSet, Finset.mem_filter, Finset.mem_range] at ht1 ht2
  omega

theorem disjoint_A1_A5 : Disjoint A1 A5 := by
  rw [Finset.disjoint_left]
  intro t ht1 ht2
  simp only [A1, A5, classSet, Finset.mem_filter, Finset.mem_range] at ht1 ht2
  omega

theorem disjoint_A1_A6 : Disjoint A1 A6 := by
  rw [Finset.disjoint_left]
  intro t ht1 ht2
  simp only [A1, A6, classSet, Finset.mem_filter, Finset.mem_range] at ht1 ht2
  omega

theorem disjoint_A1_A7 : Disjoint A1 A7 := by
  rw [Finset.disjoint_left]
  intro t ht1 ht2
  simp only [A1, A7, classSet, Finset.mem_filter, Finset.mem_range] at ht1 ht2
  omega

theorem disjoint_A2_A3 : Disjoint A2 A3 := by
  rw [Finset.disjoint_left]
  intro t ht1 ht2
  simp only [A2, A3, classSet, Finset.mem_filter, Finset.mem_range] at ht1 ht2
  omega

theorem disjoint_A2_A4 : Disjoint A2 A4 := by
  rw [Finset.disjoint_left]
  intro t ht1 ht2
  simp only [A2, A4, classSet, Finset.mem_filter, Finset.mem_range] at ht1 ht2
  omega

theorem disjoint_A2_A5 : Disjoint A2 A5 := by
  rw [Finset.disjoint_left]
  intro t ht1 ht2
  simp only [A2, A5, classSet, Finset.mem_filter, Finset.mem_range] at ht1 ht2
  omega

theorem disjoint_A2_A6 : Disjoint A2 A6 := by
  rw [Finset.disjoint_left]
  intro t ht1 ht2
  simp only [A2, A6, classSet, Finset.mem_filter, Finset.mem_range] at ht1 ht2
  omega

theorem disjoint_A2_A7 : Disjoint A2 A7 := by
  rw [Finset.disjoint_left]
  intro t ht1 ht2
  simp only [A2, A7, classSet, Finset.mem_filter, Finset.mem_range] at ht1 ht2
  omega

theorem disjoint_A3_A4 : Disjoint A3 A4 := by
  rw [Finset.disjoint_left]
  intro t ht1 ht2
  simp only [A3, A4, classSet, Finset.mem_filter, Finset.mem_range] at ht1 ht2
  omega

theorem disjoint_A3_A5 : Disjoint A3 A5 := by
  rw [Finset.disjoint_left]
  intro t ht1 ht2
  simp only [A3, A5, classSet, Finset.mem_filter, Finset.mem_range] at ht1 ht2
  omega

theorem disjoint_A3_A6 : Disjoint A3 A6 := by
  rw [Finset.disjoint_left]
  intro t ht1 ht2
  simp only [A3, A6, classSet, Finset.mem_filter, Finset.mem_range] at ht1 ht2
  omega

theorem disjoint_A3_A7 : Disjoint A3 A7 := by
  rw [Finset.disjoint_left]
  intro t ht1 ht2
  simp only [A3, A7, classSet, Finset.mem_filter, Finset.mem_range] at ht1 ht2
  omega

theorem disjoint_A4_A5 : Disjoint A4 A5 := by
  rw [Finset.disjoint_left]
  intro t ht1 ht2
  simp only [A4, A5, classSet, Finset.mem_filter, Finset.mem_range] at ht1 ht2
  omega

theorem disjoint_A4_A6 : Disjoint A4 A6 := by
  rw [Finset.disjoint_left]
  intro t ht1 ht2
  simp only [A4, A6, classSet, Finset.mem_filter, Finset.mem_range] at ht1 ht2
  omega

theorem disjoint_A4_A7 : Disjoint A4 A7 := by
  rw [Finset.disjoint_left]
  intro t ht1 ht2
  simp only [A4, A7, classSet, Finset.mem_filter, Finset.mem_range] at ht1 ht2
  omega

theorem disjoint_A5_A6 : Disjoint A5 A6 := by
  rw [Finset.disjoint_left]
  intro t ht1 ht2
  simp only [A5, A6, classSet, Finset.mem_filter, Finset.mem_range] at ht1 ht2
  omega

theorem disjoint_A5_A7 : Disjoint A5 A7 := by
  rw [Finset.disjoint_left]
  intro t ht1 ht2
  simp only [A5, A7, classSet, Finset.mem_filter, Finset.mem_range] at ht1 ht2
  omega

theorem disjoint_A6_A7 : Disjoint A6 A7 := by
  rw [Finset.disjoint_left]
  intro t ht1 ht2
  simp only [A6, A7, classSet, Finset.mem_filter, Finset.mem_range] at ht1 ht2
  omega

theorem footUnion_card : footUnion.card = 347009 := by
  unfold footUnion
  rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr ⟨disjoint_A0_A7, disjoint_A1_A7⟩, disjoint_A2_A7⟩, disjoint_A3_A7⟩, disjoint_A4_A7⟩, disjoint_A5_A7⟩, disjoint_A6_A7⟩)]
  rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr ⟨disjoint_A0_A6, disjoint_A1_A6⟩, disjoint_A2_A6⟩, disjoint_A3_A6⟩, disjoint_A4_A6⟩, disjoint_A5_A6⟩)]
  rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr ⟨disjoint_A0_A5, disjoint_A1_A5⟩, disjoint_A2_A5⟩, disjoint_A3_A5⟩, disjoint_A4_A5⟩)]
  rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr ⟨disjoint_A0_A4, disjoint_A1_A4⟩, disjoint_A2_A4⟩, disjoint_A3_A4⟩)]
  rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr ⟨disjoint_A0_A3, disjoint_A1_A3⟩, disjoint_A2_A3⟩)]
  rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨disjoint_A0_A2, disjoint_A1_A2⟩)]
  rw [Finset.card_union_of_disjoint (disjoint_A0_A1)]
  rw [card_A0, card_A1, card_A2, card_A3, card_A4, card_A5, card_A6, card_A7]

theorem union_density :
    (347009 : ℚ) / 95551488 = 347009 / 95551488 ∧
    (347009 : ℚ) / (95551488 * 32768) = 347009 / 3131031158784 := by
  norm_num

theorem added_density :
    ((347009 / 95551488 : ℚ) - 1 / 2048) / 32768
      = 300353 / 3131031158784 := by
  norm_num

/-- Discounted bound from the explicit catalogue hypothesis:
if every Discounted `t` in one period satisfies `t % 2048 = 1395`,
there are at most `46656 = period / 2048` of them. -/
theorem discounted_card_le {Discounted : ℕ → Prop}
    (h : ∀ t, Discounted t → t % 2048 = 1395) :
    (Finset.filter Discounted (Finset.range period)).card ≤ 46656 := by
  have hsub : Finset.filter Discounted (Finset.range period)
      ⊆ Finset.filter (fun t => t % 2048 = 1395) (Finset.range period) := by
    intro t ht
    simp only [Finset.mem_filter, Finset.mem_range] at ht ⊢
    exact ⟨ht.1, h t ht.2⟩
  refine (Finset.card_le_card hsub).trans_eq ?_
  unfold period
  rw [card_residue_class (by decide) (by decide) (by decide)]

/-- The six `2098`-cylinder affine forms `(intercept, slope)`:
`370 + 2592 * (q0 + 32768 * t)` for `q0 = 32054, 29278, 15326` and
`46 + 324 * (q0 + 32768 * t)` for `q0 = 30001, 29873, 30065`. -/
def cylForms : List (ℕ × ℕ) :=
  [(83084338, 84934656), (75888946, 84934656), (39725362, 84934656),
   (9720370, 10616832), (9678898, 10616832), (9741106, 10616832)]

/-- The seven Virtual book parameter forms. -/
def bookForms : List (ℕ × ℕ) :=
  [(18236, 16384), (21877, 16384), (22214, 16384), (23899, 16384),
   (3011, 2048), (3037, 2048), (24911, 16384)]

theorem cyl_residue_2098 :
    ∀ x ∈ cylForms, x.1 % 2304 = 2098 := by
  intro x hx
  simp [cylForms] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> decide

/-- Virtual emptiness: all `42` affine intersections are empty
(gcd obstruction in each case). -/
theorem virtual_empty :
    ∀ x ∈ cylForms, ∀ y ∈ bookForms, ∀ t s : ℕ,
      x.1 + x.2 * t ≠ y.1 + y.2 * s := by
  intro x hx y hy t s
  simp [cylForms] at hx
  simp [bookForms] at hy
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases hy with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    omega

#print axioms forms
#print axioms footUnion_card
#print axioms discounted_card_le
#print axioms virtual_empty

end CollatzConjecture.Receipt46324
