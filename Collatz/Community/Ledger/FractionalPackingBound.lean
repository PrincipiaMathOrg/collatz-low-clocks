import Mathlib

/-!
Fractional packing lower bound for ticket covers (lean-bbed1333d9c5):
the finite set-cover dual. If weights `w` on a finite ground set `S` are
nonnegative and every ticket `t` (covering `C t`) carries total weight at
most `1`, then any cover `F` of `S` by tickets has `∑ s, w s ≤ F.card`.
Corollary: a packing of value `W` rules out every cover with `< W`
tickets, so scalable replay on Merge survivors needs new helpers hitting
high-weight survivors, not better ticket selection. This discharges
neither row-314 callback.
-/

namespace CollatzConjecture.FractionalPackingBound

open Finset

/-- Finite fractional packing bound: a fractional packing (nonnegative
weights with per-ticket sums at most `1`) has total value at most the
number of tickets in any cover. -/
theorem fractional_packing_le_card {S T : Type*} [Fintype S] [DecidableEq S]
    (C : T → Finset S) (w : S → ℚ) (hw : ∀ s, 0 ≤ w s)
    (hpack : ∀ t, ∑ s ∈ C t, w s ≤ 1)
    (F : Finset T) (hcover : ∀ s, ∃ t ∈ F, s ∈ C t) :
    ∑ s, w s ≤ F.card := by
  have h1 : ∀ s, w s ≤ ∑ t ∈ F, (if s ∈ C t then w s else 0) := by
    intro s
    obtain ⟨t₀, ht₀F, ht₀C⟩ := hcover s
    have hterm : (if s ∈ C t₀ then w s else 0) = w s := by simp [ht₀C]
    calc w s = (if s ∈ C t₀ then w s else 0) := hterm.symm
      _ ≤ ∑ t ∈ F, (if s ∈ C t then w s else 0) := by
          apply Finset.single_le_sum _ ht₀F
          intro t _
          split_ifs with h
          · exact hw s
          · exact le_refl 0
  calc ∑ s, w s ≤ ∑ s, ∑ t ∈ F, (if s ∈ C t then w s else 0) :=
        Finset.sum_le_sum (fun s _ => h1 s)
    _ = ∑ t ∈ F, ∑ s, (if s ∈ C t then w s else 0) := Finset.sum_comm
    _ = ∑ t ∈ F, ∑ s ∈ C t, w s := by
        apply Finset.sum_congr rfl
        intro t _
        rw [Finset.sum_ite_mem, Finset.univ_inter]
    _ ≤ ∑ t ∈ F, (1 : ℚ) := Finset.sum_le_sum (fun t _ => hpack t)
    _ = F.card := by simp

/-- Corollary form: if a packing of value `W` exists, no cover uses
fewer than `W` tickets. -/
theorem no_cover_lt_of_packing {S T : Type*} [Fintype S] [DecidableEq S]
    (C : T → Finset S) (w : S → ℚ) (hw : ∀ s, 0 ≤ w s)
    (hpack : ∀ t, ∑ s ∈ C t, w s ≤ 1) (W : ℚ) (hW : ∑ s, w s = W) :
    ∀ F : Finset T, (∀ s, ∃ t ∈ F, s ∈ C t) → W ≤ F.card := by
  intro F hF
  rw [← hW]
  exact fractional_packing_le_card C w hw hpack F hF

#print axioms fractional_packing_le_card
#print axioms no_cover_lt_of_packing

end CollatzConjecture.FractionalPackingBound
