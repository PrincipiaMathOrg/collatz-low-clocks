import Mathlib
import Collatz.Community.Ledger.SliceCard
import Collatz.Community.Ledger.FewMismatchBound

/-!
# Mismatch-slice cardinality and the few-mismatch pair mass

Generic-slope assembly, few-mismatch counting: for a fixed word `w`,
the words `w'` of the same length at mismatch distance exactly `j`
number `Nat.choose w.length j` (Pascal recursion on the head bit,
matching the landed `allWords` recursion), so the few-mismatch words
(`mismatch w w' < m`) number `∑ j < m, choose w.length j`, and their
total pair-process mass is at most that count times `p ^ w.length`
for `1 / 2 ≤ p ≤ 1` by the landed `sum_pairProb_le_card_mul_pow`.
This is the fixed-first-component form of the `fewCard` bound left
paper-only in `FewMismatchBound.lean`; counting a concrete coupled
family (not all same-length words) and the valuation bound remain
paper-only.
-/

namespace TiltWeight

/-- Mismatch slice of a fixed word has binomial cardinality. -/
theorem card_mismatch_eq (w : List Bool) (j : ℕ) :
    ((allWords w.length).filter
      (fun w' => mismatch w w' = j)).card =
        Nat.choose w.length j := by
  induction w generalizing j with
  | nil =>
      cases j with
      | zero => decide
      | succ j => simp [allWords, mismatch]
  | cons a w ih =>
      have hdisj : Disjoint ((allWords w.length).image (List.cons false))
          ((allWords w.length).image (List.cons true)) := by
        rw [Finset.disjoint_left]
        intro x hx hx'
        obtain ⟨u, -, rfl⟩ := Finset.mem_image.mp hx
        obtain ⟨v, -, hv⟩ := Finset.mem_image.mp hx'
        simp at hv
      have hdisjf : Disjoint
          (((allWords w.length).image (List.cons false)).filter
            (fun w' => mismatch (a :: w) w' = j))
          (((allWords w.length).image (List.cons true)).filter
            (fun w' => mismatch (a :: w) w' = j)) :=
        hdisj.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
      have hbranch : ∀ b : Bool,
          (((allWords w.length).image (List.cons b)).filter
              (fun w' => mismatch (a :: w) w' = j)).card =
            ((allWords w.length).filter
              (fun u => (if a ≠ b then 1 else 0) +
                mismatch w u = j)).card := by
        intro b
        have heq :
            ((allWords w.length).image (List.cons b)).filter
                (fun w' => mismatch (a :: w) w' = j) =
              ((allWords w.length).filter
                (fun u => (if a ≠ b then 1 else 0) +
                  mismatch w u = j)).image (List.cons b) := by
          ext x
          simp only [Finset.mem_filter, Finset.mem_image]
          constructor
          · rintro ⟨⟨u, hu, rfl⟩, hk⟩
            exact ⟨u, ⟨hu, by rwa [mismatch_cons_cons] at hk⟩, rfl⟩
          · rintro ⟨u, ⟨hu, hk⟩, rfl⟩
            exact ⟨⟨u, hu, rfl⟩, by rwa [mismatch_cons_cons]⟩
        rw [heq, Finset.card_image_of_injOn]
        intro x _ y _ hxy
        exact List.cons.inj hxy |>.2
      have hlen : (a :: w).length = w.length + 1 := rfl
      rw [hlen, allWords, Finset.filter_union,
        Finset.card_union_of_disjoint hdisjf, hbranch false, hbranch true]
      have hzero : ∀ k : ℕ,
          ((allWords w.length).filter
            (fun u => (0 : ℕ) + mismatch w u = k)).card =
              Nat.choose w.length k := by
        intro k
        simpa using ih k
      have hone : ∀ k : ℕ,
          ((allWords w.length).filter
            (fun u => (1 : ℕ) + mismatch w u = k + 1)).card =
              Nat.choose w.length k := by
        intro k
        have hcongr : (allWords w.length).filter
            (fun u => (1 : ℕ) + mismatch w u = k + 1) =
            (allWords w.length).filter
              (fun u => mismatch w u = k) := by
          apply Finset.filter_congr
          intro u _
          omega
        rw [hcongr, ih k]
      have hone0 :
          ((allWords w.length).filter
            (fun u => (1 : ℕ) + mismatch w u = 0)).card = 0 := by
        have hempty : (allWords w.length).filter
            (fun u => (1 : ℕ) + mismatch w u = 0) = ∅ := by
          ext u
          constructor
          · intro hu
            obtain ⟨-, hk⟩ := Finset.mem_filter.mp hu
            omega
          · intro hu
            simp at hu
        rw [hempty]
        simp
      cases a with
      | false =>
          show ((allWords w.length).filter
                (fun u => (0 : ℕ) + mismatch w u = j)).card +
              ((allWords w.length).filter
                (fun u => (1 : ℕ) + mismatch w u = j)).card =
            Nat.choose (w.length + 1) j
          cases j with
          | zero =>
              rw [hzero 0, hone0]
              simp
          | succ j =>
              rw [hzero (j + 1), hone j, add_comm]
              simp [Nat.choose_succ_succ]
      | true =>
          show ((allWords w.length).filter
                (fun u => (1 : ℕ) + mismatch w u = j)).card +
              ((allWords w.length).filter
                (fun u => (0 : ℕ) + mismatch w u = j)).card =
            Nat.choose (w.length + 1) j
          cases j with
          | zero =>
              rw [hone0, hzero 0]
              simp
          | succ j =>
              rw [hone j, hzero (j + 1)]
              simp [Nat.choose_succ_succ]

/-- Few-mismatch words of a fixed word: exact binomial partial sum. -/
theorem card_mismatch_lt (w : List Bool) (m : ℕ) :
    ((allWords w.length).filter
      (fun w' => mismatch w w' < m)).card =
        ∑ j ∈ Finset.range m, Nat.choose w.length j := by
  rw [Finset.card_eq_sum_card_fiberwise
    (s := (allWords w.length).filter (fun w' => mismatch w w' < m))
    (t := Finset.range m) (f := fun w' => mismatch w w') ?_]
  · apply Finset.sum_congr rfl
    intro j hj
    have heq : ((allWords w.length).filter
          (fun w' => mismatch w w' < m)).filter
          (fun w' => mismatch w w' = j) =
        (allWords w.length).filter (fun w' => mismatch w w' = j) := by
      ext w'
      simp only [Finset.mem_filter]
      constructor
      · rintro ⟨⟨h1, -⟩, h2⟩
        exact ⟨h1, h2⟩
      · rintro ⟨h1, h2⟩
        refine ⟨⟨h1, ?_⟩, h2⟩
        rw [h2]
        exact Finset.mem_range.mp hj
    rw [heq, card_mismatch_eq]
  · intro w' hw'
    exact Finset.mem_range.mpr (Finset.mem_filter.mp hw').2

/-- Few-mismatch pair mass of a fixed word, explicit count form. -/
theorem sum_pairProb_fewMismatch_le {p : ℝ} (hp : 1 / 2 ≤ p)
    (hp1 : p ≤ 1) (w : List Bool) (m : ℕ) :
    (∑ w' ∈ (allWords w.length).filter
        (fun w' => mismatch w w' < m), pairProb p w w') ≤
      (∑ j ∈ Finset.range m, Nat.choose w.length j) *
        p ^ w.length := by
  have h := sum_pairProb_le_card_mul_pow hp hp1
    (((allWords w.length).filter
      (fun w' => mismatch w w' < m)).image (fun w' => (w, w')))
    w.length (fun q hq => by
      obtain ⟨w', hw', rfl⟩ := Finset.mem_image.mp hq
      exact ⟨rfl, mem_allWords.mp (Finset.mem_filter.mp hw').1⟩)
  have hinj : Set.InjOn (fun w' => (w, w'))
      (↑((allWords w.length).filter
        (fun w' => mismatch w w' < m)) : Set (List Bool)) := by
    intro x _ y _ hxy
    exact Prod.mk.injEq .. |>.mp hxy |>.2
  rw [Finset.sum_image hinj, Finset.card_image_of_injOn hinj,
    card_mismatch_lt] at h
  exact h

end TiltWeight
