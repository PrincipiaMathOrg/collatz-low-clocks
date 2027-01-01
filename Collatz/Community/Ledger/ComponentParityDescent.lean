import Mathlib

namespace CollatzConjecture.ComponentParityDescent

/-- Abstract component-descent core. `Phi n` is the component count after
`n` splits, `Paid n` says payment has occurred by split `n`.
Explicit hypotheses (guard/label inheritance, strict old drop, no rank
cycle, legal wallet/actual paths) are NOT proved here; they are packaged
in `hdrop`: at every unpaid prefix, condition (C) — a partner pair in
distinct components — merges two components, exact drop by one. -/
theorem payment_within {Phi : ℕ → ℕ} {Paid : ℕ → Prop}
    (hPhi0 : 1 ≤ Phi 0)
    (hdrop : ∀ n, ¬ Paid n → Phi (n + 1) + 1 = Phi n)
    (hpos : ∀ n, 1 ≤ Phi n) :
    ∃ n ≤ Phi 0 - 1, Paid n := by
  by_contra hcon
  push_neg at hcon
  have hle : ∀ n, Phi n + n ≤ Phi 0 := by
    intro n
    induction n with
    | zero => simp
    | succ k ih =>
      have hpaid : ¬ Paid k := hcon k (by
        by_contra hk
        push_neg at hk
        have := hpos k
        omega)
      have hd := hdrop k hpaid
      omega
  have h1 := hle (Phi 0)
  have h2 := hpos (Phi 0)
  omega

/-- Exact drop formula restated: one (C)-merge lowers the count by one,
so after `n` unpaid splits `Phi n + n = Phi 0`. -/
theorem exact_drop {Phi : ℕ → ℕ} {Paid : ℕ → Prop}
    (hdrop : ∀ n, ¬ Paid n → Phi (n + 1) + 1 = Phi n)
    (hunpaid : ∀ k < n, ¬ Paid k) :
    Phi n + n = Phi 0 := by
  induction n with
  | zero => simp
  | succ k ih =>
    have ih' := ih (fun j hj => hunpaid j (by omega))
    have hd := hdrop k (hunpaid k (by omega))
    omega

/-- Transversal form: one label per component. If `label` is constant on
components (label inheritance) and distinct components carry distinct
labels, then an intra-component pair has equal labels — it does not
count as a (C) partner pair, which needs distinct components/labels. -/
theorem intra_component_not_counted {α β : Type*} {comp : α → β}
    {label : α → β} (hlabel : ∀ x, label x = comp x)
    {x y : α} (h : comp x = comp y) :
    label x = label y ∧ ¬ (label x ≠ label y) := by
  rw [hlabel x, hlabel y]
  exact ⟨h, by simp [h]⟩

/-- Distinct-component partner pairs are exactly label-distinct pairs
under the transversal labelling. -/
theorem distinct_iff_label_distinct {α β : Type*} {comp label : α → β}
    (hlabel : ∀ x, label x = comp x) {x y : α} :
    comp x ≠ comp y ↔ label x ≠ label y := by
  rw [hlabel x, hlabel y]

end CollatzConjecture.ComponentParityDescent
