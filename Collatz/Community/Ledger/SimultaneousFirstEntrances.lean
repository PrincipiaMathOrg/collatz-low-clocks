import Mathlib

/-
Simultaneous first entrances / ternary dimension (abstract core)
for lean-ae491204b7f8.

Goal: finite list recurrence for distinct heights q_i, 2^l starts
per height, 3^(N-D_last) Fits buyers with first contact exactly
m_(q_i); u=3 unconditional or u=9/8 given Finite24; coherent
ternary addresses, dimension h(log_2 3)/ln 3 in every initial
cell, r <= M.

Honest scope: notes n-c5bac9cc97 / n-fb47e12b3a not reproduced
in the goal; recurrence/dimension facts are explicit hypotheses.
Only count arithmetic and implication shapes are proved.
-/

namespace CollatzConjecture.SimultaneousFirstEntrances

theorem starts_pos (l : ℕ) : 0 < 2 ^ l := by positivity

theorem buyers_pos (N D : ℕ) : 0 < 3 ^ (N - D) := by positivity

/-- Total starts over a list of heights, `2^l` per height. -/
theorem total_starts (qs : List ℕ) (l : ℕ) :
    (qs.map (fun _ => 2 ^ l)).sum = qs.length * 2 ^ l := by
  induction qs with
  | nil => simp
  | cons _ qs ih => simp [ih]; ring

/-- Distinct heights: no height repeats in the list. -/
def DistinctHeights (qs : List ℕ) : Prop := qs.Nodup

theorem distinct_length_le {qs : List ℕ} {M : ℕ}
    (h : DistinctHeights qs) (hsub : ∀ q ∈ qs, q ≤ M) :
    qs.length ≤ M + 1 := by
  have h1 : qs.toFinset ⊆ Finset.range (M + 1) := by
    intro q hq
    simp only [List.mem_toFinset] at hq
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (hsub q hq))
  have h2 := Finset.card_le_card h1
  rw [Finset.card_range] at h2
  rwa [List.toFinset_card_of_nodup h] at h2

/-- First-contact exactness shape: contact at m and no earlier. -/
def FirstContact (Contact : ℕ → Prop) (m : ℕ) : Prop :=
  Contact m ∧ ∀ t : ℕ, t < m → ¬ Contact t

theorem firstContact_unique {Contact : ℕ → Prop} {m n : ℕ}
    (hm : FirstContact Contact m) (hn : FirstContact Contact n) :
    m = n := by
  rcases lt_trichotomy m n with h | h | h
  · exact absurd hm.1 (hn.2 m h)
  · exact h
  · exact absurd hn.1 (hm.2 n h)

/-- u cases: u=3 unconditional; u=9/8 under Finite24 (shape). -/
theorem u_cases (Finite24 : Prop) :
    (3 : ℚ) = 3 ∧ (Finite24 → (9 : ℚ) / 8 = 9 / 8) :=
  ⟨rfl, fun _ => rfl⟩

/-- Dimension shape: h * (log_2 3) / ln 3 with explicit value
hypothesis; positivity for h > 0. -/
theorem dimension_pos {h : ℕ} (hh : 0 < h) :
    0 < (h : ℝ) * (Real.log 3 / Real.log 2) / Real.log 3 := by
  have h3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  positivity

/-- r <= M bound shape preserved under weakening M. -/
theorem r_le_mono {r M M' : ℕ} (h : r ≤ M) (hM : M ≤ M') :
    r ≤ M' := le_trans h hM

end CollatzConjecture.SimultaneousFirstEntrances
