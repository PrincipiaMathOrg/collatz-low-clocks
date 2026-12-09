import Collatz.Ledger.ShortcutEndpointChildren
import Collatz.Ledger.ShortcutFirstHitProfile

/-! # Rounded affine endpoints and transport of counted tail records -/

namespace CollatzConjecture

open Function

/-- Rounding the homogeneous parity-word endpoint down commutes with
changing the upper digits of the source at a full dyadic period. -/
theorem shortcut_rounded_homogeneous_lift (m r j : ℕ) :
    3^shortcutOddCount m (r+2^m*j) * (r+2^m*j) / 2^m =
      3^shortcutOddCount m r * r / 2^m + 3^shortcutOddCount m r*j := by
  rw [shortcutOddCount_add_pow]
  rw [show 3^shortcutOddCount m r * (r+2^m*j) =
    3^shortcutOddCount m r * r + (3^shortcutOddCount m r*j)*2^m by ring]
  exact Nat.add_mul_div_right _ _ (by positivity)

/-- A common state at the same counted clock gives equal later states and
odd-input counts at every horizon. -/
theorem shortcut_counted_tail_of_common_hit {u v h : ℕ}
    (hhit : shortcutStep^[h] u = shortcutStep^[h] v)
    (hodd : shortcutOddCount h u = shortcutOddCount h v) :
    ∀ k ≥ h, shortcutStep^[k] u = shortcutStep^[k] v ∧
      shortcutOddCount k u = shortcutOddCount k v := by
  intro k hk
  obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le hk
  constructor
  · rw [Nat.add_comm h s, iterate_add_apply, iterate_add_apply, hhit]
  · rw [shortcutOddCount_add, shortcutOddCount_add, hhit, hodd]

/-- If both paths avoid an observed set before a counted meeting, their
first observation records agree in label, clock and odd-input count. This
also gives equality of the event that the set is ever visited. -/
theorem shortcut_guarded_first_record_iff_of_counted_hit (P : ℕ → Prop) {u v h : ℕ}
    (hhit : shortcutStep^[h] u = shortcutStep^[h] v)
    (hodd : shortcutOddCount h u = shortcutOddCount h v)
    (hu : ∀ j < h, ¬P (shortcutStep^[j] u)) (hv : ∀ j < h, ¬P (shortcutStep^[j] v))
    (k z d : ℕ) :
    (shortcutStep^[k] u = z ∧ P z ∧ (∀ j < k, ¬P (shortcutStep^[j] u)) ∧ shortcutOddCount k u = d) ↔
      (shortcutStep^[k] v = z ∧ P z ∧ (∀ j < k, ¬P (shortcutStep^[j] v)) ∧ shortcutOddCount k v = d) := by
  have step {x y : ℕ}
      (htail : ∀ j ≥ h, shortcutStep^[j] x = shortcutStep^[j] y ∧
        shortcutOddCount j x = shortcutOddCount j y)
      (hx : ∀ j < h, ¬P (shortcutStep^[j] x)) (hy : ∀ j < h, ¬P (shortcutStep^[j] y))
      (hr : shortcutStep^[k] x = z ∧ P z ∧
        (∀ j < k, ¬P (shortcutStep^[j] x)) ∧ shortcutOddCount k x = d) :
      shortcutStep^[k] y = z ∧ P z ∧
        (∀ j < k, ¬P (shortcutStep^[j] y)) ∧ shortcutOddCount k y = d := by
    obtain ⟨hz, hp, hprior, hd⟩ := hr
    have hk : h ≤ k := by by_contra! hk; exact hx k hk (hz.symm ▸ hp)
    refine ⟨(htail k hk).1.symm.trans hz, hp, ?_, (htail k hk).2.symm.trans hd⟩
    intro j hj hpj
    by_cases he : j < h
    · exact hy j he hpj
    · exact hprior j hj ((htail j (by omega)).1.symm ▸ hpj)
  exact ⟨step (shortcut_counted_tail_of_common_hit hhit hodd) hu hv,
    step (shortcut_counted_tail_of_common_hit hhit.symm hodd.symm) hv hu⟩

#print axioms shortcut_rounded_homogeneous_lift
#print axioms shortcut_counted_tail_of_common_hit
#print axioms shortcut_guarded_first_record_iff_of_counted_hit

end CollatzConjecture
