import Mathlib

namespace CollatzConjecture.MergerFamilySameClock

/-- Abstract same-clock merger core. The concrete Collatz word family,
its clock, and any density input are explicit parameters/hypotheses;
this file proves only the merger counting interface. In particular a
density statement alone does not give a pointwise callback. -/

theorem clock_eq_of_merged {α β γ : Type*} {clock : α → γ} {merge : α → β}
    {clock' : β → γ} (hcompat : ∀ a, clock' (merge a) = clock a)
    {a b : α} (h : merge a = merge b) : clock a = clock b := by
  rw [← hcompat a, ← hcompat b, h]

theorem merged_card_le {α β : Type*} [DecidableEq β]
    (s : Finset α) (merge : α → β) :
    (s.image merge).card ≤ s.card :=
  Finset.card_image_le

theorem merged_density_le_one {α β : Type*} [DecidableEq β]
    (s : Finset α) (merge : α → β) (hs : 0 < s.card) :
    ((s.image merge).card : ℚ) / s.card ≤ 1 := by
  rw [div_le_one (by exact_mod_cast hs)]
  exact_mod_cast Finset.card_image_le

theorem merged_card_eq_of_injOn {α β : Type*} [DecidableEq β]
    (s : Finset α) (merge : α → β) (hinj : Set.InjOn merge s) :
    (s.image merge).card = s.card :=
  Finset.card_image_of_injOn hinj

/-- If every merged class represented in `s` has at least `k` members
inside `s`, the merged family is at most a `1/k` density slice. -/
theorem mul_merged_card_le_of_fibers {α β : Type*} [DecidableEq α] [DecidableEq β]
    (s : Finset α) (merge : α → β) (k : ℕ)
    (hfiber : ∀ b ∈ s.image merge, k ≤ (s.filter (fun a => merge a = b)).card) :
    k * (s.image merge).card ≤ s.card := by
  calc
    k * (s.image merge).card
        = ∑ b ∈ s.image merge, k := by
          rw [Finset.sum_const, smul_eq_mul, mul_comm]
    _ ≤ ∑ b ∈ s.image merge, (s.filter (fun a => merge a = b)).card :=
          Finset.sum_le_sum hfiber
    _ = s.card := by
          rw [← Finset.card_eq_sum_card_fiberwise]
          intro a _
          exact Finset.mem_image.mpr ⟨a, by assumption, rfl⟩

end CollatzConjecture.MergerFamilySameClock
