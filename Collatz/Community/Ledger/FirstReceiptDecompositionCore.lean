import Collatz.Community.Ledger.TraceWeightABeta

open Finset Topology

namespace CollatzConjecture.FirstReceiptDecompositionCore

/- Abstract finite first-receipt decomposition core for
lean-50f5a22096fb (first-receipt decomposition + clopen
integer receipt formalization).

`receipt : α → ℕ` is an abstract first-receipt clock and
`w : α → ℝ` an abstract weight. Proved here:
(1) distinct receipt classes are disjoint;
(2) finite truncation decomposition: the total weight on a
    finite set splits as the sum over receipt classes
    `k < N` plus the tail class `N ≤ receipt x`;
(3) truncated class mass is monotone in `N` for `w ≥ 0`;
(4) a continuous integer receipt clock has clopen fibres.
NOT proved here: identification of `receipt`/`w` with the
conditioned receiver measure, its extension beyond common
physical clocks, or any callback. Collatz is not proved. -/

theorem receipt_classes_disjoint {α : Type*} {receipt : α → ℕ}
    {j k : ℕ} (h : j ≠ k) :
    Disjoint {x | receipt x = j} {x | receipt x = k} := by
  rw [Set.disjoint_left]
  intro x hx hx'
  exact h (hx.symm.trans hx')

theorem truncation_decomposition {α : Type*} {receipt : α → ℕ}
    (s : Finset α) (w : α → ℝ) (N : ℕ) :
    (∑ x ∈ s, w x)
      = (∑ k ∈ Finset.range N,
          ∑ x ∈ s.filter (fun x => receipt x = k), w x)
        + ∑ x ∈ s.filter (fun x => N ≤ receipt x), w x := by
  have h := Finset.sum_fiberwise_of_maps_to
    (s := s) (t := Finset.range (N + 1))
    (g := fun x => min (receipt x) N) (f := w) (M := ℝ)
    (fun x _ => Finset.mem_range.mpr
      (Nat.lt_succ_of_le (Nat.min_le_right _ _)))
  rw [← h, Finset.sum_range_succ]
  congr 1
  · apply Finset.sum_congr rfl
    intro k hk
    rw [Finset.mem_range] at hk
    apply Finset.sum_congr _ (fun _ _ => rfl)
    ext x
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨hx, hxk⟩
      exact ⟨hx, by omega⟩
    · rintro ⟨hx, hxk⟩
      exact ⟨hx, by omega⟩
  · apply Finset.sum_congr _ (fun _ _ => rfl)
    ext x
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨hx, hxk⟩
      exact ⟨hx, by omega⟩
    · rintro ⟨hx, hxk⟩
      exact ⟨hx, by omega⟩

theorem truncation_mass_mono {α : Type*} {receipt : α → ℕ}
    (s : Finset α) {w : α → ℝ} (hw : ∀ x, 0 ≤ w x) {N M : ℕ}
    (hNM : N ≤ M) :
    (∑ k ∈ Finset.range N,
        ∑ x ∈ s.filter (fun x => receipt x = k), w x)
      ≤ ∑ k ∈ Finset.range M,
          ∑ x ∈ s.filter (fun x => receipt x = k), w x := by
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro k hk
    rw [Finset.mem_range] at hk ⊢
    omega
  · intro k _ _
    exact Finset.sum_nonneg (fun x _ => hw x)

theorem truncation_mass_le_total {α : Type*} {receipt : α → ℕ}
    (s : Finset α) {w : α → ℝ} (hw : ∀ x, 0 ≤ w x) (N : ℕ) :
    (∑ k ∈ Finset.range N,
        ∑ x ∈ s.filter (fun x => receipt x = k), w x)
      ≤ ∑ x ∈ s, w x := by
  rw [truncation_decomposition s w N]
  have htail : 0 ≤
      ∑ x ∈ s.filter (fun x => N ≤ receipt x), w x :=
    Finset.sum_nonneg (fun x _ => hw x)
  linarith

theorem receipt_fibre_clopen {α : Type*} [TopologicalSpace α]
    {receipt : α → ℕ} (hcont : Continuous receipt) (k : ℕ) :
    IsClopen (receipt ⁻¹' {k}) :=
  IsClopen.preimage (isClopen_discrete {k}) hcont

end CollatzConjecture.FirstReceiptDecompositionCore
