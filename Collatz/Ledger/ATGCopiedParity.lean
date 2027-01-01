import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic

/-!
# Removing an even correction from a copied ATG approximation

I indexes rows and J indexes columns. B indexes copied base groups.
C indexes all correction groups together, for example the pairs of a
positive layer and a projected column. The sets of columns may overlap.

The new approximation has the same column budget. Its squared error is an
exact binary cut cost and is bounded by the old mixed cost plus one per
cell affected by trimming. This finite theorem does not assume a decay rate.
-/

namespace CollatzConjecture.ATGCopiedParity

noncomputable section
open scoped Classical

variable {I J B C : Type}

/-- The group membership maps are shared by all rows. -/
structure Layout (I J B C : Type) where
  base : J → B
  member : C → J → Prop
  marked : I → C → Prop
  hit : I → C → J → Prop
  unique : ∀ i j c d, member c j → hit i c j → member d j → hit i d j → c = d

def Bit (x : ℤ) : Prop := x = 0 ∨ x = 1

def bit (x : ℤ) : ℤ := x % 2

theorem bit_Bit (x : ℤ) : Bit (bit x) := by
  unfold Bit bit
  omega

/-- The correction vertex label corresponding to the chosen parity. -/
def vertex (e p : ℤ) : ℤ := e - (2*e-1)*bit p

theorem vertex_Bit (e p : ℤ) (he : Bit e) : Bit (vertex e p) := by
  have hp := bit_Bit p
  rcases he with rfl | rfl <;> unfold vertex <;> rcases hp with h | h <;> rw [h] <;>
    norm_num [Bit]

/-- Every bit on a correction vertex can be selected independently. -/
theorem vertex_surjective {e v : ℤ} (he : Bit e) (hv : Bit v) :
    vertex e (if e = v then 0 else 1) = v := by
  rcases he with rfl | rfl <;> rcases hv with rfl | rfl <;> norm_num [vertex, bit]

def edge (a b : ℤ) : ℤ := if a = b then 0 else 1

theorem bit_difference {x y : ℤ} (hx : Bit x) (hy : Bit y) :
    (-1 ≤ x-y ∧ x-y ≤ 1) ∧ (x-y)^2 = edge x y := by
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> norm_num [edge]

def rational (z : I → J → ℤ) : Matrix I J ℚ := Matrix.of fun i j => (z i j : ℚ)

namespace Layout

variable (l : Layout I J B C)

/-- Retain a marked group only if the true support contains the whole group. -/
def keep (i : I) (c : C) : Prop := l.marked i c ∧ ∀ j, l.member c j → l.hit i c j

def onCell (i : I) (j : J) (c : C) : Prop := l.member c j ∧ l.keep i c

def covered (i : I) (j : J) : Prop := ∃ c, l.onCell i j c

def lost (i : I) (j : J) : Prop :=
  ∃ c, l.member c j ∧ l.marked i c ∧ ¬ l.keep i c

theorem unique_kept {i : I} {j : J} {c d : C}
    (hc : l.onCell i j c) (hd : l.onCell i j d) : c = d :=
  l.unique i j c d hc.1 (hc.2.2 j hc.1) hd.1 (hd.2.2 j hd.1)

variable [Fintype C]

def copied (active : I → C → Prop) (b : I → B → ℤ) (p : I → C → ℤ)
    (i : I) (j : J) : ℤ :=
  b i (l.base j) + ∑ c, if l.member c j ∧ active i c then p i c else 0

/-- Rational rank is controlled by the total number of column groups,
independently of the masks, multiplicities or coefficient magnitudes. -/
theorem rank_copied [Fintype J] [Fintype B] (active : I → C → Prop)
    (b : I → B → ℤ) (p : I → C → ℤ) :
    (rational (l.copied active b p)).rank ≤ Fintype.card B + Fintype.card C := by
  let A : Matrix I (B ⊕ C) ℚ := Matrix.of fun i x =>
    Sum.elim (fun u => (b i u : ℚ)) (fun c => if active i c then (p i c : ℚ) else 0) x
  let V : Matrix (B ⊕ C) J ℚ := Matrix.of fun x j =>
    Sum.elim (fun u => if u = l.base j then 1 else 0)
      (fun c => if l.member c j then 1 else 0) x
  have h : rational (l.copied active b p) = A * V := by
    ext i j
    simp only [rational, Matrix.of_apply, copied, Matrix.mul_apply, Fintype.sum_sum_type,
      Int.cast_add, Int.cast_sum, A, V, Sum.elim_inl, Sum.elim_inr]
    congr 1
    · simp [mul_ite]
    · apply Finset.sum_congr rfl
      intro c _
      by_cases hm : l.member c j <;> by_cases ha : active i c <;> simp [hm, ha]
  rw [h, ← Fintype.card_sum]
  exact (Matrix.rank_mul_le_left A V).trans (Matrix.rank_le_card_width A)

def lift (e : ℤ) (b : I → B → ℤ) (p : I → C → ℤ) : I → J → ℤ :=
  l.copied l.keep (fun i u => bit (b i u)) (fun i c => (2*e-1)*bit (p i c))

/-- Each terminal edge tests the base bit against its actual uncovered target.
Each internal edge tests the base bit against its correction vertex. -/
def cut (H : I → J → ℤ) (e : ℤ) (b : I → B → ℤ) (p : I → C → ℤ)
    (i : I) (j : J) : ℤ :=
  if l.covered i j then
    ∑ c, if l.member c j ∧ l.keep i c then edge (vertex e (p i c)) (bit (b i (l.base j))) else 0
  else edge (H i j) (bit (b i (l.base j)))

theorem sum_kept {i : I} {j : J} {c : C} (hc : l.onCell i j c) (v : C → ℤ) :
    (∑ d, if l.member d j ∧ l.keep i d then v d else 0) = v c := by
  rw [Finset.sum_eq_single c]
  · exact ite_eq_left hc
  · intro d _ hne
    exact ite_eq_right (fun hd => hne (l.unique_kept hd hc))
  · simp

theorem value_on (b : I → B → ℤ) (p : I → C → ℤ)
    {i : I} {j : J} {c : C} (hc : l.onCell i j c) :
    l.copied l.keep b p i j = b i (l.base j) + p i c := by
  unfold copied
  exact congrArg (b i (l.base j) + ·) (l.sum_kept hc (p i))

theorem value_off (b : I → B → ℤ) (p : I → C → ℤ)
    {i : I} {j : J} (hc : ¬ l.covered i j) :
    l.copied l.keep b p i j = b i (l.base j) := by
  unfold copied
  rw [Finset.sum_eq_zero, add_zero]
  intro c _
  exact ite_eq_right (fun h => hc ⟨c, h⟩)

theorem cut_exact (H : I → J → ℤ) (e : ℤ) (b : I → B → ℤ) (p : I → C → ℤ)
    (he : Bit e) (hH : ∀ i j, Bit (H i j))
    (hitBit : ∀ i c j, l.member c j → l.hit i c j → H i j = e)
    (i : I) (j : J) :
    (-1 ≤ H i j - l.lift e b p i j ∧ H i j - l.lift e b p i j ≤ 1) ∧
    (H i j - l.lift e b p i j)^2 = l.cut H e b p i j := by
  unfold lift cut
  by_cases h : l.covered i j
  · obtain ⟨c, hc⟩ := h
    rw [ite_eq_left (show l.covered i j from ⟨c, hc⟩), l.value_on _ _ hc,
      l.sum_kept hc (fun d => edge (vertex e (p i d)) (bit (b i (l.base j)))),
      hitBit i c j hc.1 (hc.2.2 j hc.1)]
    have move : e - (bit (b i (l.base j)) + (2*e-1)*bit (p i c)) =
        vertex e (p i c) - bit (b i (l.base j)) := by unfold vertex; ring
    rw [move]
    exact bit_difference (vertex_Bit _ _ he) (bit_Bit _)
  · rw [ite_eq_right h, l.value_off _ _ h]
    exact bit_difference (hH i j) (bit_Bit _)

/-- The signed lift remains admissible on the original mask, by zeroing
discarded coefficients. -/
theorem lift_on_original (e : ℤ) (b : I → B → ℤ) (p : I → C → ℤ) :
    l.lift e b p =
      l.copied l.marked (fun i u => bit (b i u))
        (fun i c => if l.keep i c then (2*e-1)*bit (p i c) else 0) := by
  funext i j
  unfold lift copied
  congr 1
  apply Finset.sum_congr rfl
  intro c _
  by_cases h : l.keep i c
  · simp [h, h.1]
  · simp [h]

theorem same_except_loss (b : I → B → ℤ) (p : I → C → ℤ)
    {i : I} {j : J} (h : ¬ l.lost i j) :
    l.copied l.marked b p i j = l.copied l.keep b p i j := by
  unfold copied
  congr 1
  apply Finset.sum_congr rfl
  intro c _
  by_cases hm : l.member c j
  · have hiff : l.marked i c ↔ l.keep i c :=
      ⟨fun ha => Classical.byContradiction fun hn => h ⟨c, hm, ha, hn⟩, fun ha => ha.1⟩
    simp [hm, hiff]
  · simp [hm]

theorem parity (e : ℤ) (b : I → B → ℤ) (p : I → C → ℤ)
    (he : Bit e) (i : I) (j : J) :
    2 ∣ l.copied l.keep b p i j - l.lift e b p i j := by
  unfold lift
  by_cases h : l.covered i j
  · obtain ⟨c, hc⟩ := h
    rw [l.value_on _ _ hc, l.value_on _ _ hc]
    unfold bit
    rcases he with rfl | rfl <;> norm_num <;> omega
  · rw [l.value_off _ _ h, l.value_off _ _ h]
    unfold bit
    omega

/-- A mixed residual with even correction pays the exact signed lift cost
outside the lost cells. Each lost cell costs at most one. -/
theorem cell_bound (H : I → J → ℤ) (e : ℤ) (b : I → B → ℤ) (p : I → C → ℤ)
    (he : Bit e) (hH : ∀ i j, Bit (H i j))
    (hitBit : ∀ i c j, l.member c j → l.hit i c j → H i j = e)
    {i : I} {j : J} {G E : ℤ} (hG : 2 ∣ G)
    (fit : H i j = l.copied l.marked b p i j + G + E) :
    (H i j - l.lift e b p i j)^2 ≤ E^2 + (if l.lost i j then 1 else 0) := by
  have hr := (l.cut_exact H e b p he hH hitBit i j).1
  have hunit : (H i j - l.lift e b p i j)^2 ≤ 1 := by nlinarith [hr.1, hr.2]
  by_cases h : l.lost i j
  · rw [ite_eq_left h]
    linarith [sq_nonneg E]
  rw [ite_eq_right h, add_zero]
  by_cases hE : E = 0
  · rw [l.same_except_loss b p h] at fit
    have heven := l.parity e b p he i j
    have zero : H i j - l.lift e b p i j = 0 := by omega
    simp [zero, hE]
  · apply hunit.trans
    rw [one_le_sq_iff_one_le_abs]
    have hp := le_abs_self E
    have hn := neg_le_abs E
    omega

def energy [Fintype I] [Fintype J] (z : I → J → ℤ) : ℤ :=
  ∑ i, ∑ j, z i j ^ 2

def losses [Fintype I] [Fintype J] : ℤ :=
  ∑ i, ∑ j, if l.lost i j then 1 else 0

/-- Main finite conversion. The constructed approximation depends on the
integer coefficients, layout and exit bit only. It uses no divisible term. -/
theorem remove_even [Fintype I] [Fintype J] [Fintype B]
    (H G E : I → J → ℤ) (e : ℤ) (b : I → B → ℤ) (p : I → C → ℤ)
    (he : Bit e) (hH : ∀ i j, Bit (H i j))
    (hitBit : ∀ i c j, l.member c j → l.hit i c j → H i j = e)
    (hG : ∀ i j, 2 ∣ G i j)
    (fit : ∀ i j, H i j = l.copied l.marked b p i j + G i j + E i j) :
    (rational (l.lift e b p)).rank ≤ Fintype.card B + Fintype.card C ∧
    (∀ i j, -1 ≤ H i j - l.lift e b p i j ∧ H i j - l.lift e b p i j ≤ 1) ∧
    energy (H - l.lift e b p) = ∑ i, ∑ j, l.cut H e b p i j ∧
    energy (H - l.lift e b p) ≤ energy E + l.losses := by
  refine ⟨l.rank_copied _ _ _, fun i j => (l.cut_exact H e b p he hH hitBit i j).1, ?_, ?_⟩
  · apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    exact (l.cut_exact H e b p he hH hitBit i j).2
  · unfold energy losses
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro i _
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro j _
    exact l.cell_bound H e b p he hH hitBit (hG i j) (fit i j)

/-- Two uncovered opposite bits in one row and base group force at least
one cut edge, regardless of the values chosen on the correction vertices. -/
theorem uncovered_pair (H : I → J → ℤ) (e : ℤ) (b : I → B → ℤ) (p : I → C → ℤ)
    {i : I} {j k : J} (hj : ¬ l.covered i j) (hk : ¬ l.covered i k)
    (hbase : l.base j = l.base k) (hop : H i j ≠ H i k) :
    1 ≤ l.cut H e b p i j + l.cut H e b p i k := by
  simp only [cut, ite_eq_right hj, ite_eq_right hk, hbase, edge]
  split_ifs <;> omega

/-- The same forced edge can be charged directly to mixed error wherever
no mask was lost, without any rank or coefficient-size assumption. -/
theorem uncovered_pair_mixed (H G E : I → J → ℤ) (e : ℤ)
    (b : I → B → ℤ) (p : I → C → ℤ)
    (he : Bit e) (hH : ∀ i j, Bit (H i j))
    (hitBit : ∀ i c j, l.member c j → l.hit i c j → H i j = e)
    (hG : ∀ i j, 2 ∣ G i j)
    (fit : ∀ i j, H i j = l.copied l.marked b p i j + G i j + E i j)
    {i : I} {j k : J} (hj : ¬ l.covered i j) (hk : ¬ l.covered i k)
    (nj : ¬ l.lost i j) (nk : ¬ l.lost i k)
    (hbase : l.base j = l.base k) (hop : H i j ≠ H i k) :
    1 ≤ E i j ^ 2 + E i k ^ 2 := by
  have charge (a : J) (ha : ¬ l.lost i a) : l.cut H e b p i a ≤ E i a ^ 2 := by
    rw [← (l.cut_exact H e b p he hH hitBit i a).2]
    simpa only [ite_eq_right ha, add_zero] using
      l.cell_bound H e b p he hH hitBit (hG i a) (fit i a)
  exact (l.uncovered_pair H e b p hj hk hbase hop).trans
    (add_le_add (charge j nj) (charge k nk))

end Layout
end
end CollatzConjecture.ATGCopiedParity

#print axioms CollatzConjecture.ATGCopiedParity.bit_Bit
#print axioms CollatzConjecture.ATGCopiedParity.vertex_Bit
#print axioms CollatzConjecture.ATGCopiedParity.vertex_surjective
#print axioms CollatzConjecture.ATGCopiedParity.bit_difference
#print axioms CollatzConjecture.ATGCopiedParity.Layout.unique_kept
#print axioms CollatzConjecture.ATGCopiedParity.Layout.rank_copied
#print axioms CollatzConjecture.ATGCopiedParity.Layout.sum_kept
#print axioms CollatzConjecture.ATGCopiedParity.Layout.value_on
#print axioms CollatzConjecture.ATGCopiedParity.Layout.value_off
#print axioms CollatzConjecture.ATGCopiedParity.Layout.cut_exact
#print axioms CollatzConjecture.ATGCopiedParity.Layout.lift_on_original
#print axioms CollatzConjecture.ATGCopiedParity.Layout.same_except_loss
#print axioms CollatzConjecture.ATGCopiedParity.Layout.parity
#print axioms CollatzConjecture.ATGCopiedParity.Layout.cell_bound
#print axioms CollatzConjecture.ATGCopiedParity.Layout.remove_even
#print axioms CollatzConjecture.ATGCopiedParity.Layout.uncovered_pair
#print axioms CollatzConjecture.ATGCopiedParity.Layout.uncovered_pair_mixed
