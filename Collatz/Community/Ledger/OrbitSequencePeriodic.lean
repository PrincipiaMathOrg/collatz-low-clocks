import Mathlib

/-!
# Sequences read along a periodic orbit are periodic

If `f^[k] x = x` then `n ↦ g (f^[n] x)` is `k`-periodic, hence also `k q`-periodic; and if
`f` maps a finite set `A` injectively into itself then every `x ∈ A` returns:
`∃ k ≥ 1, f^[k] x = x` (cycle-count sequences in n-5f80078fa9 §3 are periodic).
-/

namespace CollatzConjecture.OrbitSequencePeriodic

theorem periodic {α β : Type*} (f : α → α) (g : α → β) {x : α} {k : ℕ}
    (hk : f^[k] x = x) (n : ℕ) : g (f^[n + k] x) = g (f^[n] x) := by
  rw [Function.iterate_add_apply, hk]

theorem periodic_mul {α β : Type*} (f : α → α) (g : α → β) {x : α} {k : ℕ}
    (hk : f^[k] x = x) (q n : ℕ) : g (f^[n + k * q] x) = g (f^[n] x) := by
  have : f^[k * q] x = x := Function.iterate_mul f k q ▸ Function.iterate_fixed hk q
  rw [Function.iterate_add_apply, this]

theorem exists_return {A : Finset ℕ} {f : ℕ → ℕ} (hmap : ∀ x ∈ A, f x ∈ A)
    (hinj : Set.InjOn f A) {x : ℕ} (hx : x ∈ A) : ∃ k, 1 ≤ k ∧ f^[k] x = x := by
  have hmem : ∀ n, f^[n] x ∈ A := by
    intro n
    induction n with
    | zero => exact hx
    | succ n ih => rw [Function.iterate_succ_apply']; exact hmap _ ih
  -- pigeonhole on the first |A|+1 iterates
  have hnot : ¬ Set.InjOn (fun n => f^[n] x) (Finset.range (A.card + 1) : Set ℕ) := by
    intro hi
    have := Finset.card_le_card_of_injOn (fun n => f^[n] x)
      (fun n _ => hmem n) hi
    simp at this
  simp only [Set.InjOn, not_forall] at hnot
  obtain ⟨a, ha, b, hb, hab, hne⟩ := hnot
  -- cancel the common prefix using injectivity
  have cancel : ∀ m i j, f^[m + i] x = f^[m + j] x → f^[i] x = f^[j] x := by
    intro m
    induction m with
    | zero => intro i j h; simpa using h
    | succ m ih =>
      intro i j h
      apply ih
      rw [show m + 1 + i = (m + i) + 1 by ring, show m + 1 + j = (m + j) + 1 by ring,
        Function.iterate_succ_apply', Function.iterate_succ_apply'] at h
      exact hinj (hmem _) (hmem _) h
  rcases lt_or_gt_of_ne hne with h | h
  · refine ⟨b - a, by omega, ?_⟩
    have := cancel a (b - a) 0 (by rw [show a + (b - a) = b by omega]; simpa using hab.symm)
    simpa using this
  · refine ⟨a - b, by omega, ?_⟩
    have := cancel b (a - b) 0 (by rw [show b + (a - b) = a by omega]; simpa using hab)
    simpa using this

end CollatzConjecture.OrbitSequencePeriodic
