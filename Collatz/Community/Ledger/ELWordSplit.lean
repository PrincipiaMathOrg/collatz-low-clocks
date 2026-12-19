import Mathlib

/-!
# `E_L(t,o)` first-letter splitting and the `W_H` corollaries
(audit n-5cf1193f36, delegate lean-68de4f8c6dc2)

A binary word of length `L` is its set of one-positions `R ⊆ [0, L)`;
`pc R j` = number of ones among the first `j` letters (same formula as
`CycleLemmaSurvivors.pc`).  `E L t o` counts words of length `L` all of
whose nonempty prefixes satisfy `2^(t+j) < 3^(o + pc R j)`, i.e. the
height `(o + pc R j) - p (t + j)`, `p = log 2 / log 3`, stays positive.

The splitting as delegated for arbitrary `t, o` needs the initial-height
hypothesis `2^t < 3^o`: without it the first letter `1` need not survive
its own prefix (e.g. `E 1 10 0 = 0` but `E 0 11 1 = 1`).  We prove the
exact general form with both first-prefix conditions explicit
(`E_succ`), which implies the delegated form under `2^t < 3^o`
(`E_succ_of_height`) and both `W` corollaries (`W_eq`, `E_two_two_eq_W`).
The analytic limit `a(t,o)` is not part of this file and is not claimed.
-/

namespace CollatzConjecture.ELWordSplit

open Finset

/-- Ones among the first `j` letters. -/
def pc (R : Finset ℕ) (j : ℕ) : ℕ := ∑ i ∈ range j, if i ∈ R then 1 else 0

/-- Words of length `L` whose every nonempty prefix keeps
`2^(t+j) < 3^(o + pc R j)`. -/
def Eset (L t o : ℕ) : Finset (Finset ℕ) :=
  (range L).powerset.filter (fun R => ∀ j ∈ Finset.Icc 1 L, 2 ^ (t + j) < 3 ^ (o + pc R j))

/-- `E_L(t,o)`: number of surviving continuations of length `L`. -/
def E (L t o : ℕ) : ℕ := (Eset L t o).card

/-- `W_H`: surviving words of length `H` from height `0`. -/
def W (H : ℕ) : ℕ := E H 0 0

/-- Drop the first letter: one-positions of the tail, shifted down by one. -/
def tail (L : ℕ) (R : Finset ℕ) : Finset ℕ := (range L).filter (fun i => i + 1 ∈ R)

/-- Prepend a letter (`true` = one, `false` = zero) to a word. -/
def cons : Bool → Finset ℕ → Finset ℕ
  | true, S => insert 0 (S.image (· + 1))
  | false, S => S.image (· + 1)

theorem mem_Eset {L t o : ℕ} {R : Finset ℕ} :
    R ∈ Eset L t o ↔ R ⊆ range L ∧ ∀ j ∈ Finset.Icc 1 L, 2 ^ (t + j) < 3 ^ (o + pc R j) := by
  simp [Eset, Finset.mem_powerset]

theorem mem_tail {L i : ℕ} {R : Finset ℕ} : i ∈ tail L R ↔ i < L ∧ i + 1 ∈ R := by
  simp [tail]

theorem tail_subset (L : ℕ) (R : Finset ℕ) : tail L R ⊆ range L := Finset.filter_subset _ _

theorem mem_image_succ {S : Finset ℕ} {i : ℕ} : i + 1 ∈ S.image (· + 1) ↔ i ∈ S := by
  simp [Finset.mem_image]

theorem cons_subset {L : ℕ} {S : Finset ℕ} (hS : S ⊆ range L) (b : Bool) :
    cons b S ⊆ range (L + 1) := by
  intro x hx
  cases b <;> simp only [cons, Finset.mem_insert] at hx
  · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
    have := Finset.mem_range.mp (hS hy)
    exact Finset.mem_range.mpr (by omega)
  · rcases hx with rfl | hx
    · exact Finset.mem_range.mpr (by omega)
    · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
      have := Finset.mem_range.mp (hS hy)
      exact Finset.mem_range.mpr (by omega)

theorem zero_mem_cons_true (S : Finset ℕ) : 0 ∈ cons true S := by simp [cons]

theorem zero_not_mem_cons_false (S : Finset ℕ) : 0 ∉ cons false S := by
  simp [cons, Finset.mem_image]

theorem tail_cons {L : ℕ} {S : Finset ℕ} (hS : S ⊆ range L) (b : Bool) :
    tail L (cons b S) = S := by
  ext i
  rw [mem_tail]
  cases b <;> simp only [cons, Finset.mem_insert]
  · rw [mem_image_succ]
    constructor
    · rintro ⟨-, h⟩; exact h
    · intro h; exact ⟨Finset.mem_range.mp (hS h), h⟩
  · constructor
    · rintro ⟨-, h | h⟩
      · omega
      · exact mem_image_succ.mp h
    · intro h
      exact ⟨Finset.mem_range.mp (hS h), Or.inr (mem_image_succ.mpr h)⟩

theorem cons_tail_of_mem {L : ℕ} {R : Finset ℕ} (hR : R ⊆ range (L + 1)) (h0 : 0 ∈ R) :
    cons true (tail L R) = R := by
  ext x
  cases x with
  | zero => simp [cons, h0]
  | succ i =>
    simp only [cons, Finset.mem_insert, Nat.succ_ne_zero, false_or]
    rw [mem_image_succ, mem_tail]
    constructor
    · rintro ⟨-, h⟩; exact h
    · intro h
      have := Finset.mem_range.mp (hR h)
      exact ⟨by omega, h⟩

theorem cons_tail_of_not_mem {L : ℕ} {R : Finset ℕ} (hR : R ⊆ range (L + 1)) (h0 : 0 ∉ R) :
    cons false (tail L R) = R := by
  ext x
  cases x with
  | zero => simp [cons, Finset.mem_image, h0]
  | succ i =>
    simp only [cons]
    rw [mem_image_succ, mem_tail]
    constructor
    · rintro ⟨-, h⟩; exact h
    · intro h
      have := Finset.mem_range.mp (hR h)
      exact ⟨by omega, h⟩

theorem pc_succ_tail {L j : ℕ} (hj : j ≤ L) (R : Finset ℕ) :
    pc R (j + 1) = (if 0 ∈ R then 1 else 0) + pc (tail L R) j := by
  unfold pc
  rw [Finset.sum_range_succ']
  have hsum : (∑ i ∈ range j, (if i + 1 ∈ R then 1 else 0))
      = ∑ i ∈ range j, (if i ∈ tail L R then 1 else 0) := by
    refine Finset.sum_congr rfl fun i hi => ?_
    have hiL : i < L := lt_of_lt_of_le (Finset.mem_range.mp hi) hj
    by_cases h : i + 1 ∈ R <;> simp [mem_tail, hiL, h]
  rw [hsum]; exact add_comm _ _

theorem pc_one_of_mem {R : Finset ℕ} (h0 : 0 ∈ R) : pc R 1 = 1 := by
  unfold pc; simp [h0]

theorem pc_one_of_not_mem {R : Finset ℕ} (h0 : 0 ∉ R) : pc R 1 = 0 := by
  unfold pc; simp [h0]

/-- First letter `1` branch of the splitting. -/
theorem card_branch_one (L t o : ℕ) :
    ((Eset (L + 1) t o).filter (fun R => 0 ∈ R)).card
      = if 2 ^ (t + 1) < 3 ^ (o + 1) then E L (t + 1) (o + 1) else 0 := by
  by_cases hc : 2 ^ (t + 1) < 3 ^ (o + 1)
  · rw [ite_eq_left hc]
    unfold E
    refine Finset.card_bij' (fun R _ => tail L R) (fun S _ => cons true S) ?_ ?_ ?_ ?_
    · intro R hR
      rw [Finset.mem_filter, mem_Eset] at hR
      obtain ⟨⟨-, hcond⟩, h0⟩ := hR
      rw [mem_Eset]
      refine ⟨tail_subset L R, fun j hj => ?_⟩
      have hjL : j ≤ L := (Finset.mem_Icc.mp hj).2
      have h := hcond (j + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
      rw [pc_succ_tail hjL R, ite_eq_left h0] at h
      have e1 : t + (j + 1) = (t + 1) + j := by ring
      have e2 : o + (1 + pc (tail L R) j) = (o + 1) + pc (tail L R) j := by ring
      rwa [e1, e2] at h
    · intro S hS
      rw [mem_Eset] at hS
      obtain ⟨hSsub, hcond⟩ := hS
      rw [Finset.mem_filter, mem_Eset]
      refine ⟨⟨cons_subset hSsub true, fun j hj => ?_⟩, zero_mem_cons_true S⟩
      obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by have := (Finset.mem_Icc.mp hj).1; omega⟩
      have hj'L : j' ≤ L := by have := (Finset.mem_Icc.mp hj).2; omega
      rw [pc_succ_tail hj'L (cons true S), ite_eq_left (zero_mem_cons_true S), tail_cons hSsub true]
      by_cases hj' : j' = 0
      · subst hj'; simpa [pc] using hc
      · have h := hcond j' (Finset.mem_Icc.mpr ⟨by omega, hj'L⟩)
        have e1 : t + (j' + 1) = (t + 1) + j' := by ring
        have e2 : o + (1 + pc S j') = (o + 1) + pc S j' := by ring
        rwa [e1, e2]
    · intro R hR
      rw [Finset.mem_filter, mem_Eset] at hR
      exact cons_tail_of_mem hR.1.1 hR.2
    · intro S hS
      rw [mem_Eset] at hS
      exact tail_cons hS.1 true
  · rw [ite_eq_right hc, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro R hR h0
    rw [mem_Eset] at hR
    have h := hR.2 1 (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩)
    rw [pc_one_of_mem h0] at h
    exact hc h

/-- First letter `0` branch of the splitting. -/
theorem card_branch_zero (L t o : ℕ) :
    ((Eset (L + 1) t o).filter (fun R => ¬ 0 ∈ R)).card
      = if 2 ^ (t + 1) < 3 ^ o then E L (t + 1) o else 0 := by
  by_cases hc : 2 ^ (t + 1) < 3 ^ o
  · rw [ite_eq_left hc]
    unfold E
    refine Finset.card_bij' (fun R _ => tail L R) (fun S _ => cons false S) ?_ ?_ ?_ ?_
    · intro R hR
      rw [Finset.mem_filter, mem_Eset] at hR
      obtain ⟨⟨-, hcond⟩, h0⟩ := hR
      rw [mem_Eset]
      refine ⟨tail_subset L R, fun j hj => ?_⟩
      have hjL : j ≤ L := (Finset.mem_Icc.mp hj).2
      have h := hcond (j + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
      rw [pc_succ_tail hjL R, ite_eq_right h0, Nat.zero_add] at h
      have e1 : t + (j + 1) = (t + 1) + j := by ring
      rwa [e1] at h
    · intro S hS
      rw [mem_Eset] at hS
      obtain ⟨hSsub, hcond⟩ := hS
      rw [Finset.mem_filter, mem_Eset]
      refine ⟨⟨cons_subset hSsub false, fun j hj => ?_⟩, zero_not_mem_cons_false S⟩
      obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by have := (Finset.mem_Icc.mp hj).1; omega⟩
      have hj'L : j' ≤ L := by have := (Finset.mem_Icc.mp hj).2; omega
      rw [pc_succ_tail hj'L (cons false S), ite_eq_right (zero_not_mem_cons_false S),
        tail_cons hSsub false, Nat.zero_add]
      by_cases hj' : j' = 0
      · subst hj'; simpa [pc] using hc
      · have h := hcond j' (Finset.mem_Icc.mpr ⟨by omega, hj'L⟩)
        have e1 : t + (j' + 1) = (t + 1) + j' := by ring
        rwa [e1]
    · intro R hR
      rw [Finset.mem_filter, mem_Eset] at hR
      exact cons_tail_of_not_mem hR.1.1 hR.2
    · intro S hS
      rw [mem_Eset] at hS
      exact tail_cons hS.1 false
  · rw [ite_eq_right hc, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro R hR h0
    rw [mem_Eset] at hR
    have h := hR.2 1 (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩)
    rw [pc_one_of_not_mem h0, Nat.add_zero] at h
    exact hc h

/-- Exact first-letter splitting of `E_L(t,o)`, both first-prefix
conditions explicit. -/
theorem E_succ (L t o : ℕ) :
    E (L + 1) t o
      = (if 2 ^ (t + 1) < 3 ^ (o + 1) then E L (t + 1) (o + 1) else 0)
        + (if 2 ^ (t + 1) < 3 ^ o then E L (t + 1) o else 0) := by
  have h := Finset.card_filter_add_card_filter_not (s := Eset (L + 1) t o)
    (p := fun R : Finset ℕ => 0 ∈ R)
  rw [card_branch_one, card_branch_zero] at h
  exact h.symm

/-- Delegated splitting form, under the initial-height hypothesis
`2^t < 3^o` (without which it is false; see `E_one_ten_zero`). -/
theorem E_succ_of_height {L t o : ℕ} (h : 2 ^ t < 3 ^ o) :
    E (L + 1) t o
      = E L (t + 1) (o + 1) + (if 2 ^ (t + 1) < 3 ^ o then E L (t + 1) o else 0) := by
  have hc : 2 ^ (t + 1) < 3 ^ (o + 1) := by
    rw [pow_succ, pow_succ]
    have hpos : 0 < 3 ^ o := pow_pos (by norm_num) o
    omega
  rw [E_succ, ite_eq_left hc]

/-- The height hypothesis cannot be dropped. -/
theorem pc_le (R : Finset ℕ) (j : ℕ) : pc R j ≤ j := by
  unfold pc
  calc (∑ i ∈ range j, if i ∈ R then 1 else 0)
      ≤ ∑ _i ∈ range j, 1 := Finset.sum_le_sum fun i _ => by split_ifs <;> simp
    _ = j := by simp

theorem E_one_ten_zero : E 1 10 0 = 0 ∧ E 0 11 1 = 1 := by
  constructor
  · unfold E Eset
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro R _hR hcond
    have h := hcond 1 (Finset.mem_Icc.mpr ⟨le_rfl, le_rfl⟩)
    have hpc := pc_le R 1
    have hcases : pc R 1 = 0 ∨ pc R 1 = 1 := by omega
    rcases hcases with h' | h' <;> rw [h'] at h <;> norm_num at h
  · unfold E Eset
    simp

/-- First letter of a surviving word is forced to be `1`. -/
theorem W_succ (H : ℕ) : W (H + 1) = E H 1 1 := by
  unfold W
  rw [E_succ]
  norm_num

theorem W_eq {H : ℕ} (hH : 1 ≤ H) : W H = E (H - 1) 1 1 := by
  obtain ⟨H', rfl⟩ : ∃ H', H = H' + 1 := ⟨H - 1, by omega⟩
  rw [Nat.add_sub_cancel]
  exact W_succ H'

/-- First two letters of a surviving word are forced to be `1, 1`. -/
theorem E_two_two_eq_W (H : ℕ) : E H 2 2 = W (H + 2) := by
  have h1 : W (H + 2) = E (H + 1) 1 1 := W_succ (H + 1)
  rw [h1, E_succ]
  norm_num

theorem E_two_two_eq_W' {H : ℕ} (hH : 2 ≤ H) : E (H - 2) 2 2 = W H := by
  obtain ⟨H', rfl⟩ : ∃ H', H = H' + 2 := ⟨H - 2, by omega⟩
  rw [Nat.add_sub_cancel]
  exact E_two_two_eq_W H'

#print axioms E_succ
#print axioms E_succ_of_height
#print axioms W_eq
#print axioms E_two_two_eq_W'

end CollatzConjecture.ELWordSplit
