import Mathlib

/-!
One-step `B*` loss decomposition: abstract finite bookkeeping identity.

For a finite set of weighted nodes with parent weights `w`, alive-child
weights `a`, exit-child hypothetical weights `e` and merger-child
hypothetical weights `r`, the contraction is `c i = w i - a i - e i - r i`.
The total loss `∑ w - ∑ a` splits exactly into contraction + exit + merger,
the same identity holds group-by-group for any finite partition of the
nodes, and on any group where every contraction vanishes the group loss is
exactly exit + merger.  No census numbers are formalized here; this is the
decomposition bookkeeping only.
-/

namespace BStarLossDecomp

variable {ι κ : Type*} [DecidableEq ι] [DecidableEq κ]

/-- Contraction of a node: parent weight minus alive, exit and merger
child weights. -/
def contraction (w a e r : ι → ℝ) (i : ι) : ℝ :=
  w i - a i - e i - r i

/-- (1) Total one-step loss decomposition, exact. -/
theorem total_loss_decomposition (s : Finset ι) (w a e r : ι → ℝ)
    (_hw : ∀ i ∈ s, 0 < w i) (_he : ∀ i ∈ s, 0 ≤ e i)
    (_hr : ∀ i ∈ s, 0 ≤ r i) :
    (∑ i ∈ s, w i) - (∑ i ∈ s, a i)
      = (∑ i ∈ s, contraction w a e r i) + (∑ i ∈ s, e i) + (∑ i ∈ s, r i) := by
  have hc : (∑ i ∈ s, contraction w a e r i)
      = (∑ i ∈ s, w i) - (∑ i ∈ s, a i) - (∑ i ∈ s, e i) - (∑ i ∈ s, r i) := by
    simp [contraction, Finset.sum_sub_distrib]
  rw [hc]; ring

/-- Group loss identity for a single group (any finset of nodes). -/
theorem group_loss_decomposition (t : Finset ι) (w a e r : ι → ℝ) :
    (∑ i ∈ t, w i) - (∑ i ∈ t, a i)
      = (∑ i ∈ t, contraction w a e r i) + (∑ i ∈ t, e i) + (∑ i ∈ t, r i) := by
  have hc : (∑ i ∈ t, contraction w a e r i)
      = (∑ i ∈ t, w i) - (∑ i ∈ t, a i) - (∑ i ∈ t, e i) - (∑ i ∈ t, r i) := by
    simp [contraction, Finset.sum_sub_distrib]
  rw [hc]; ring

/-- (2) Grouped decomposition: for any key function (differ-count, node
type, gap category, …), the group losses over the fibres of the key sum
to the total loss, hence to contraction + exit + merger. -/
theorem grouped_loss_decomposition (s : Finset ι) (key : ι → κ)
    (w a e r : ι → ℝ)
    (hw : ∀ i ∈ s, 0 < w i) (he : ∀ i ∈ s, 0 ≤ e i)
    (hr : ∀ i ∈ s, 0 ≤ r i) :
    (∑ k ∈ s.image key,
        ((∑ i ∈ s.filter (fun i => key i = k), w i)
          - (∑ i ∈ s.filter (fun i => key i = k), a i)))
      = (∑ i ∈ s, contraction w a e r i) + (∑ i ∈ s, e i) + (∑ i ∈ s, r i) := by
  have hmaps : ∀ i ∈ s, key i ∈ s.image key := by
    intro i hi
    exact Finset.mem_image.mpr ⟨i, hi, rfl⟩
  have hw' : (∑ k ∈ s.image key, ∑ i ∈ s.filter (fun i => key i = k), w i)
      = ∑ i ∈ s, w i :=
    Finset.sum_fiberwise_of_maps_to (f := w) hmaps
  have ha' : (∑ k ∈ s.image key, ∑ i ∈ s.filter (fun i => key i = k), a i)
      = ∑ i ∈ s, a i :=
    Finset.sum_fiberwise_of_maps_to (f := a) hmaps
  rw [Finset.sum_sub_distrib, hw', ha']
  exact total_loss_decomposition s w a e r hw he hr

/-- (3) On a group where every contraction vanishes (equal nodes and
differ `g ≥ 1` nodes, by hypothesis), the group loss is exactly
exit + merger. -/
theorem zero_contraction_group_loss (t : Finset ι) (w a e r : ι → ℝ)
    (hc : ∀ i ∈ t, contraction w a e r i = 0) :
    (∑ i ∈ t, w i) - (∑ i ∈ t, a i)
      = (∑ i ∈ t, e i) + (∑ i ∈ t, r i) := by
  have hsum : (∑ i ∈ t, contraction w a e r i) = 0 :=
    Finset.sum_eq_zero hc
  have h := group_loss_decomposition t w a e r
  rw [hsum] at h
  linarith

end BStarLossDecomp
