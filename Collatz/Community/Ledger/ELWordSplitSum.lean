import Collatz.Community.Ledger.ELWordSplit

/-!
# `E_L` splitting over a surviving refinement word (audit n-76c0f0ec5c, §1)

For the ledger counts `ELWordSplit.E L f b` (length-`L` words whose every
nonempty prefix `t ≥ 1` satisfies `2^(f+t) < 3^(b + o_t)`, `o_t` = ones so
far), the exact finite deadline-splitting identity: fixing any refinement
length `r ≤ L`,

`E L f b = ∑ u ∈ Eset r f b, E (L - r) (f + r) (b + o_r(u))`,

the sum over the surviving length-`r` prefixes `u`, each weighted by the
surviving continuations of the remaining length with the shifted clock and
height.  This is the finite refinement partition behind the (R5) subclass
coefficient identity; the analytic (`V`/martingale) identity is not part of
this file and is not claimed.

Proof: the one-letter splitting (`ELWordSplit.E_succ`) lifted to sums over
the two first-letter branches (`sum_branch_one`, `sum_branch_zero`, adapted
from the ledger's `card_branch_one`/`card_branch_zero` bijections), then
induction on `r`.
-/

namespace CollatzConjecture.ELWordSplitSum

open Finset
open ELWordSplit

/-- First-letter `1` branch, as a sum over surviving words of length `r + 1`. -/
theorem sum_branch_one (L r f b : ℕ) :
    ∑ R ∈ (Eset (r + 1) f b).filter (fun R => 0 ∈ R),
        E L (f + (r + 1)) (b + pc R (r + 1))
      = if 2 ^ (f + 1) < 3 ^ (b + 1) then
          ∑ S ∈ Eset r (f + 1) (b + 1), E L (f + 1 + r) ((b + 1) + pc S r)
        else 0 := by
  by_cases hc : 2 ^ (f + 1) < 3 ^ (b + 1)
  · rw [ite_eq_left hc]
    refine Finset.sum_bij' (fun R _ => tail r R) (fun S _ => cons true S) ?_ ?_ ?_ ?_ ?_
    · intro R hR
      rw [Finset.mem_filter, mem_Eset] at hR
      obtain ⟨⟨-, hcond⟩, h0⟩ := hR
      rw [mem_Eset]
      refine ⟨tail_subset r R, fun j hj => ?_⟩
      have hjL : j ≤ r := (Finset.mem_Icc.mp hj).2
      have h := hcond (j + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
      rw [pc_succ_tail hjL R, ite_eq_left h0] at h
      have e1 : f + (j + 1) = (f + 1) + j := by ring
      have e2 : b + (1 + pc (tail r R) j) = (b + 1) + pc (tail r R) j := by ring
      rwa [e1, e2] at h
    · intro S hS
      rw [mem_Eset] at hS
      obtain ⟨hSsub, hcond⟩ := hS
      rw [Finset.mem_filter, mem_Eset]
      refine ⟨⟨cons_subset hSsub true, fun j hj => ?_⟩, zero_mem_cons_true S⟩
      obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by have := (Finset.mem_Icc.mp hj).1; omega⟩
      have hj'L : j' ≤ r := by have := (Finset.mem_Icc.mp hj).2; omega
      rw [pc_succ_tail hj'L (cons true S), ite_eq_left (zero_mem_cons_true S), tail_cons hSsub true]
      by_cases hj' : j' = 0
      · subst hj'; simpa [pc] using hc
      · have h := hcond j' (Finset.mem_Icc.mpr ⟨by omega, hj'L⟩)
        have e1 : f + (j' + 1) = (f + 1) + j' := by ring
        have e2 : b + (1 + pc S j') = (b + 1) + pc S j' := by ring
        rwa [e1, e2]
    · intro R hR
      rw [Finset.mem_filter, mem_Eset] at hR
      exact cons_tail_of_mem hR.1.1 hR.2
    · intro S hS
      rw [mem_Eset] at hS
      exact tail_cons hS.1 true
    · intro R hR
      rw [Finset.mem_filter, mem_Eset] at hR
      have hpc : pc R (r + 1) = 1 + pc (tail r R) r := by
        rw [pc_succ_tail (le_refl r) R, ite_eq_left hR.2]
      have ef : f + (r + 1) = f + 1 + r := by ring
      have eb : b + (1 + pc (tail r R) r) = (b + 1) + pc (tail r R) r := by ring
      rw [hpc, eb, ef]
  · rw [ite_eq_right hc]
    have hempty : (Eset (r + 1) f b).filter (fun R => 0 ∈ R) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro R hR h0
      rw [mem_Eset] at hR
      have h := hR.2 1 (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩)
      rw [pc_one_of_mem h0] at h
      exact hc h
    rw [hempty]
    simp

/-- First-letter `0` branch, as a sum over surviving words of length `r + 1`. -/
theorem sum_branch_zero (L r f b : ℕ) :
    ∑ R ∈ (Eset (r + 1) f b).filter (fun R => ¬ 0 ∈ R),
        E L (f + (r + 1)) (b + pc R (r + 1))
      = if 2 ^ (f + 1) < 3 ^ b then
          ∑ S ∈ Eset r (f + 1) b, E L (f + 1 + r) (b + pc S r)
        else 0 := by
  by_cases hc : 2 ^ (f + 1) < 3 ^ b
  · rw [ite_eq_left hc]
    refine Finset.sum_bij' (fun R _ => tail r R) (fun S _ => cons false S) ?_ ?_ ?_ ?_ ?_
    · intro R hR
      rw [Finset.mem_filter, mem_Eset] at hR
      obtain ⟨⟨-, hcond⟩, h0⟩ := hR
      rw [mem_Eset]
      refine ⟨tail_subset r R, fun j hj => ?_⟩
      have hjL : j ≤ r := (Finset.mem_Icc.mp hj).2
      have h := hcond (j + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
      rw [pc_succ_tail hjL R, ite_eq_right h0, Nat.zero_add] at h
      have e1 : f + (j + 1) = (f + 1) + j := by ring
      rwa [e1] at h
    · intro S hS
      rw [mem_Eset] at hS
      obtain ⟨hSsub, hcond⟩ := hS
      rw [Finset.mem_filter, mem_Eset]
      refine ⟨⟨cons_subset hSsub false, fun j hj => ?_⟩, zero_not_mem_cons_false S⟩
      obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by have := (Finset.mem_Icc.mp hj).1; omega⟩
      have hj'L : j' ≤ r := by have := (Finset.mem_Icc.mp hj).2; omega
      rw [pc_succ_tail hj'L (cons false S), ite_eq_right (zero_not_mem_cons_false S),
        tail_cons hSsub false, Nat.zero_add]
      by_cases hj' : j' = 0
      · subst hj'; simpa [pc] using hc
      · have h := hcond j' (Finset.mem_Icc.mpr ⟨by omega, hj'L⟩)
        have e1 : f + (j' + 1) = (f + 1) + j' := by ring
        rwa [e1]
    · intro R hR
      rw [Finset.mem_filter, mem_Eset] at hR
      exact cons_tail_of_not_mem hR.1.1 hR.2
    · intro S hS
      rw [mem_Eset] at hS
      exact tail_cons hS.1 false
    · intro R hR
      rw [Finset.mem_filter, mem_Eset] at hR
      have hpc : pc R (r + 1) = 0 + pc (tail r R) r := by
        rw [pc_succ_tail (le_refl r) R, ite_eq_right hR.2]
      have ef : f + (r + 1) = f + 1 + r := by ring
      have eb : b + (0 + pc (tail r R) r) = b + pc (tail r R) r := by ring
      rw [hpc, eb, ef]
  · rw [ite_eq_right hc]
    have hempty : (Eset (r + 1) f b).filter (fun R => ¬ 0 ∈ R) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro R hR h0
      rw [mem_Eset] at hR
      have h := hR.2 1 (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩)
      rw [pc_one_of_not_mem h0, Nat.add_zero] at h
      exact hc h
    rw [hempty]
    simp

/-- The general `r`-splitting of `E_L(f,b)` over surviving length-`r`
prefixes, each weighted by the surviving continuations with shifted
clock `f + r` and height `b + pc R r`. -/
theorem E_split (r L f b : ℕ) :
    E (r + L) f b = ∑ R ∈ Eset r f b, E L (f + r) (b + pc R r) := by
  induction r generalizing L f b with
  | zero =>
    have hE0 : Eset 0 f b = {∅} := by
      ext R
      rw [mem_Eset]
      simp only [Finset.range_zero, Finset.subset_empty, Finset.mem_singleton]
      constructor
      · rintro ⟨rfl, -⟩; rfl
      · intro hR; subst hR
        refine ⟨rfl, fun j hj => ?_⟩
        obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hj
        omega
    rw [hE0]
    simp [pc]
  | succ r ih =>
    have e : r + 1 + L = (r + L) + 1 := by omega
    rw [e, E_succ, ih L (f + 1) (b + 1), ih L (f + 1) b]
    rw [← Finset.sum_filter_add_sum_filter_not (s := Eset (r + 1) f b)
      (p := fun R : Finset ℕ => 0 ∈ R)
      (f := fun R => E L (f + (r + 1)) (b + pc R (r + 1)))]
    rw [sum_branch_one, sum_branch_zero]

/-- Delegated form: total length `L`, refinement length `r ≤ L`. -/
theorem E_split_L (f b r L : ℕ) (hrL : r ≤ L) :
    E L f b = ∑ R ∈ Eset r f b, E (L - r) (f + r) (b + pc R r) := by
  obtain ⟨L', rfl⟩ : ∃ L', L = r + L' := ⟨L - r, by omega⟩
  rw [Nat.add_sub_cancel_left]
  exact E_split r L' f b

#print axioms E_split
#print axioms E_split_L

end CollatzConjecture.ELWordSplitSum
