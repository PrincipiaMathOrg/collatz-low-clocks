import Mathlib
import Collatz.Community.Ledger.Binding7082Stage1

/-! Binding7082Stage3 for lean-7082efdb72e6: arbitrary-interval window
maxima from the anchored bounds in Binding7082Stage1 (anchor at the
least entry k in the interval). Abstract finite algebra only;
coverage/Gamma/persistence NOT established. -/
namespace Binding7082Stage3

open Binding566bStage1 Binding7082Stage1

set_option maxRecDepth 262144 in
theorem entries_nodup : entries.Nodup := by decide

theorem filter_length_le_of_imp_aux {p q : ℕ × ℕ × ℤ → Prop}
    [DecidablePred p] [DecidablePred q] :
    ∀ l : List (ℕ × ℕ × ℤ), (∀ e ∈ l, p e → q e) →
      (l.filter p).length ≤ (l.filter q).length := by
  intro l
  induction l with
  | nil => intro _; simp
  | cons a l ih =>
    intro h
    have ih' := ih (fun e he => h e (List.mem_cons_of_mem a he))
    simp only [List.filter_cons]
    by_cases hp : p a
    · have hq : q a := h a (by simp) hp
      simp [hp, hq]; omega
    · by_cases hq : q a <;> simp [hp, hq] <;> omega

theorem filter_length_le_of_imp {p q : ℕ × ℕ × ℤ → Prop}
    [DecidablePred p] [DecidablePred q]
    (h : ∀ e ∈ entries, p e → q e) :
    (entries.filter p).length ≤ (entries.filter q).length :=
  filter_length_le_of_imp_aux entries h

theorem window_arbitrary_of_anchored (x w : ℤ) (b : ℕ)
    (hanch : ∀ e ∈ entries,
      (entries.filter (fun f => e.2.2 ≤ f.2.2 ∧ f.2.2 ≤ e.2.2 + w)).length
        ≤ b) :
    (entries.filter (fun f => x ≤ f.2.2 ∧ f.2.2 ≤ x + w)).length ≤ b := by
  by_cases hempty :
      entries.filter (fun f => x ≤ f.2.2 ∧ f.2.2 ≤ x + w) = []
  · rw [hempty]; simp
  · obtain ⟨e0, he0⟩ := List.exists_mem_of_ne_nil _ hempty
    have hne : (entries.filter
        (fun f => x ≤ f.2.2 ∧ f.2.2 ≤ x + w)).toFinset.Nonempty :=
      ⟨e0, List.mem_toFinset.mpr he0⟩
    obtain ⟨e, heFin, hmin⟩ := Finset.exists_min_image _
      (fun e => e.2.2) hne
    have he : e ∈ entries.filter
        (fun f => x ≤ f.2.2 ∧ f.2.2 ≤ x + w) := by
      simpa using heFin
    simp only [List.mem_filter, decide_eq_true_eq] at he
    refine le_trans (filter_length_le_of_imp ?_) (hanch e he.1)
    intro f hfmem hf
    have hfmin := hmin f (List.mem_toFinset.mpr
      (List.mem_filter.mpr ⟨hfmem, by simp [hf]⟩))
    constructor
    · exact hfmin
    · linarith [hf.2, he.2.1]

theorem window_arbitrary :
    ∀ x : ℤ,
      (entries.filter (fun f => x ≤ f.2.2 ∧ f.2.2 ≤ x + 500)).length ≤ 4 ∧
      (entries.filter (fun f => x ≤ f.2.2 ∧ f.2.2 ≤ x + 1000)).length
        ≤ 8 ∧
      (entries.filter (fun f => x ≤ f.2.2 ∧ f.2.2 ≤ x + 1311)).length
        ≤ 10 := by
  intro x
  exact ⟨window_arbitrary_of_anchored x 500 4
      (fun e he => (window_bounds e he).1),
    window_arbitrary_of_anchored x 1000 8
      (fun e he => (window_bounds e he).2.1),
    window_arbitrary_of_anchored x 1311 10
      (fun e he => (window_bounds e he).2.2)⟩
end Binding7082Stage3
