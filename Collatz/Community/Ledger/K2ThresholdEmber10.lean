import Mathlib

open scoped Classical

namespace CollatzConjecture.K2ThresholdEmber10

/-- Odd count in the first `l` letters of a word `ω : ℕ → ℕ`. -/
def oddCount (ω : ℕ → ℕ) (l : ℕ) : ℕ := ∑ i ∈ Finset.range l, ω i

/-- Odd count in the first `l` letters of a finite word `ω : Fin u → ℕ`. -/
def oddCountFin {u : ℕ} (ω : Fin u → ℕ) (l : ℕ) : ℕ :=
  ∑ i ∈ Finset.range l, (if h : i < u then ω ⟨i, h⟩ else 0)

/-- The integer full-recovery threshold `2^c * 2^{u-s} * 3^q`. -/
def k2bound (s q u c : ℕ) : ℕ := 2 ^ c * 2 ^ (u - s) * 3 ^ q

/-- Full recovery at class parameter `j`: every word and prefix beats the threshold. -/
def fullAt (s q u c j : ℕ) : Prop :=
  ∀ (ω : ℕ → ℕ) (l : ℕ), l ≤ u → 2 ^ (c + l - s) * 3 ^ q < j * 3 ^ (oddCount ω l)

/-- Core integer threshold inequality: `j` above the bound beats every prefix. -/
theorem threshold_gt {s q u c j : ℕ} (hu : u ≤ s) (hj : k2bound s q u c < j)
    (ω : ℕ → ℕ) (l : ℕ) (hl : l ≤ u) :
    2 ^ (c + l - s) * 3 ^ q < j * 3 ^ (oddCount ω l) := by
  have hexp : c + l - s ≤ c + (u - s) := by omega
  have hpow : (2 : ℕ) ^ (c + l - s) ≤ (2 : ℕ) ^ c * (2 : ℕ) ^ (u - s) := by
    calc (2 : ℕ) ^ (c + l - s) ≤ (2 : ℕ) ^ (c + (u - s)) :=
          pow_le_pow_right₀ (by norm_num) hexp
      _ = (2 : ℕ) ^ c * (2 : ℕ) ^ (u - s) := pow_add _ _ _
  have hpos : 0 < 3 ^ (oddCount ω l) := pow_pos (by norm_num) _
  calc 2 ^ (c + l - s) * 3 ^ q ≤ ((2 : ℕ) ^ c * (2 : ℕ) ^ (u - s)) * 3 ^ q :=
        Nat.mul_le_mul hpow le_rfl
    _ = k2bound s q u c := by unfold k2bound; ring
    _ < j := hj
    _ ≤ j * 3 ^ (oddCount ω l) := Nat.le_mul_of_pos_right j hpos

theorem full_of_gt {s q u c j : ℕ} (hu : u ≤ s) (hj : k2bound s q u c < j) :
    fullAt s q u c j :=
  fun ω l hl => threshold_gt hu hj ω l hl

/-- Corollary: at most `k2bound` class parameters `≤ J` fail full recovery. -/
theorem card_not_full_le {s q u c J : ℕ} (hu : u ≤ s) :
    ((Finset.Icc 1 J).filter (fun j => ¬ fullAt s q u c j)).card ≤ k2bound s q u c := by
  have hsub : (Finset.Icc 1 J).filter (fun j => ¬ fullAt s q u c j)
      ⊆ Finset.Icc 1 (k2bound s q u c) := by
    intro j hj
    rw [Finset.mem_filter, Finset.mem_Icc] at hj
    rw [Finset.mem_Icc]
    obtain ⟨⟨hj1, _⟩, hnot⟩ := hj
    have hjle : j ≤ k2bound s q u c := by
      by_contra hgt
      push_neg at hgt
      exact hnot (full_of_gt hu hgt)
    exact ⟨hj1, hjle⟩
  calc ((Finset.Icc 1 J).filter (fun j => ¬ fullAt s q u c j)).card
      ≤ (Finset.Icc 1 (k2bound s q u c)).card := Finset.card_le_card hsub
    _ = k2bound s q u c := by simp [Nat.card_Icc]

/-- Extend a finite word by zero outside `range u`. -/
def wordExt {u : ℕ} (ω : Fin u → ℕ) : ℕ → ℕ :=
  fun n => if h : n < u then ω ⟨n, h⟩ else 0

theorem oddCount_wordExt {u : ℕ} (ω : Fin u → ℕ) (l : ℕ) (hl : l ≤ u) :
    oddCount (wordExt ω) l = oddCountFin ω l := by
  show (∑ i ∈ Finset.range l, wordExt ω i)
      = ∑ i ∈ Finset.range l, (if h : i < u then ω ⟨i, h⟩ else 0)
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.mem_range] at hi
  have hiu : i < u := lt_of_lt_of_le hi hl
  simp only [wordExt, dif_pos hiu]

/-- Words in `{0,1}^u` all of whose prefixes beat the threshold at `j`. -/
noncomputable def goodWords (s q c u j : ℕ) : Finset (Fin u → ℕ) :=
  (Fintype.piFinset (fun _ => Finset.range 2)).filter
    (fun ω => ∀ l ≤ u, 2 ^ (c + l - s) * 3 ^ q < j * 3 ^ (oddCountFin ω l))

/-- Above the threshold, every `{0,1}^u` word is good: `G_I` counts all `2^u` words. -/
theorem goodWords_eq_of_gt {s q u c j : ℕ} (hu : u ≤ s) (hj : k2bound s q u c < j) :
    goodWords s q c u j = Fintype.piFinset (fun _ => Finset.range 2) := by
  unfold goodWords
  apply Finset.filter_true_of_mem
  intro ω _
  intro l hl
  have h := threshold_gt hu hj (wordExt ω) l hl
  rwa [oddCount_wordExt ω l hl] at h

theorem goodWords_card_of_gt {s q u c j : ℕ} (hu : u ≤ s) (hj : k2bound s q u c < j) :
    (goodWords s q c u j).card = 2 ^ u := by
  rw [goodWords_eq_of_gt hu hj, Fintype.card_piFinset]
  simp

end CollatzConjecture.K2ThresholdEmber10
