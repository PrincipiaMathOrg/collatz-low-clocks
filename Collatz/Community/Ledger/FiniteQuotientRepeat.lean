import Mathlib

namespace FiniteQuotientRepeat

/-- Bounded-state repeat: any label sequence valued in `Fin n`
repeats within the first `n + 1` terms, giving a positive period
candidate for the avoiding stream. Concrete eR transition table and
rationality identification are unproved inputs. -/
theorem exists_repeat {n : ℕ} (s : ℕ → Fin n) :
    ∃ i j, i < j ∧ j ≤ n ∧ s i = s j := by
  obtain ⟨a, b, hne, hab⟩ :=
    Fintype.exists_ne_map_eq_of_card_lt (fun i : Fin (n + 1) => s i)
      (by simp)
  rcases lt_or_gt_of_ne (fun hh : (a : ℕ) = b => hne (Fin.ext hh)) with hlt | hgt
  · exact ⟨a, b, hlt, Nat.lt_succ_iff.mp b.isLt, hab⟩
  · exact ⟨b, a, hgt, Nat.lt_succ_iff.mp a.isLt, hab.symm⟩

theorem period_pos {n : ℕ} (s : ℕ → Fin n) :
    ∃ i p, 0 < p ∧ s i = s (i + p) := by
  obtain ⟨i, j, hij, -, h⟩ := exists_repeat s
  exact ⟨i, j - i, by omega, by rwa [Nat.add_sub_cancel' hij.le]⟩

theorem sanity : ∃ i j, i < j ∧ j ≤ 2 ∧
    (fun k : ℕ => (⟨k % 2, by omega⟩ : Fin 2)) i =
    (fun k : ℕ => (⟨k % 2, by omega⟩ : Fin 2)) j :=
  exists_repeat _

end FiniteQuotientRepeat
