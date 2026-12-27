import Collatz.Community.Ledger.TriplingOneFamilySparseRequests

/-!
# Contracting prefixes bound the survivors on an affine ray (n-466193fab7, first case)

On a ray `n = x + u·t` with `2^i ∣ u`, all members share the first `i` shortcut parities of `x`,
so `T^i n = T^i x + S·(u/2^i)·t` with `S = shortcutSlope i x`. If `S < 2^i` this prefix contracts:
every member above `(2^i·T^i x − S·x)/(2^i − S)` drops strictly below itself (and stays positive)
within `i` steps. Hence a member that survives the `drops` test of
`TriplingOneFamilySparseRequests` with any fuel `f ≥ i` is at most that bound.
The second (occupancy) case of the source part is not addressed here.
-/

namespace CollatzConjecture.AffineRaySurvivorBound

open Function TriplingOneFamilySparseRequests

theorem shortcutStep_pos {n : ℕ} (h : 0 < n) : 0 < shortcutStep n := by
  unfold shortcutStep
  split_ifs with he
  · obtain ⟨r, hr⟩ := he; omega
  · omega

theorem iterate_pos (j : ℕ) : ∀ {x : ℕ}, 0 < x → 0 < shortcutStep^[j] x := by
  induction j with
  | zero => intro x h; exact h
  | succ j ih => intro x h; rw [iterate_succ_apply]; exact ih (shortcutStep_pos h)

/-- `drops` detects any positive strict descent at a clock within its fuel. -/
theorem drops_of_iterate {n : ℕ} (j : ℕ) : ∀ {f x : ℕ}, j ≤ f →
    0 < shortcutStep^[j] x → shortcutStep^[j] x < n → drops n f x = true := by
  induction j with
  | zero =>
      intro f x _ pos lt
      cases f <;> simp_all [drops]
  | succ j ih =>
      intro f x hj pos lt
      obtain ⟨f, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
      rw [iterate_succ_apply] at pos lt
      simp only [drops, Bool.or_eq_true]
      exact Or.inr (ih (by omega) pos lt)

/-- Survivors of a contracting shared prefix are bounded. -/
theorem survivor_le {x u t i f : ℕ} (hx : 0 < x) (hu : 2 ^ i ∣ u) (hi : i ≤ f)
    (hS : shortcutSlope i x < 2 ^ i)
    (surv : drops (x + u * t) f (x + u * t) = false) :
    x + u * t ≤ (2 ^ i * shortcutStep^[i] x - shortcutSlope i x * x) /
      (2 ^ i - shortcutSlope i x) := by
  obtain ⟨q, rfl⟩ := hu
  by_contra h
  push_neg at h
  suffices lt : shortcutStep^[i] (x + 2 ^ i * q * t) < x + 2 ^ i * q * t by
    have := drops_of_iterate i hi (iterate_pos i (by omega)) lt
    rw [this] at surv
    exact Bool.noConfusion surv
  rw [mul_assoc] at h ⊢
  rw [shortcutIterate_add_pow]
  generalize q * t = m at h ⊢
  generalize shortcutStep^[i] x = a at h ⊢
  generalize shortcutSlope i x = S at h hS ⊢
  generalize 2 ^ i = P at h hS ⊢
  obtain ⟨D, rfl⟩ : ∃ D, P = D + S := ⟨P - S, by omega⟩
  have Dpos : 0 < D := by omega
  rw [Nat.add_sub_cancel] at h
  have hA : (D + S) * a - S * x < (x + (D + S) * m) * D := (Nat.div_lt_iff_lt_mul Dpos).1 h
  have hnpos : 0 < (x + (D + S) * m) * D := Nat.mul_pos (by omega) Dpos
  have hA' : (D + S) * a < S * x + (x + (D + S) * m) * D := by omega
  have e : S * x + (x + (D + S) * m) * D + (D + S) * (S * m) = (D + S) * (x + (D + S) * m) := by
    ring
  have e2 : (D + S) * (a + S * m) = (D + S) * a + (D + S) * (S * m) := by ring
  have key : (D + S) * (a + S * m) < (D + S) * (x + (D + S) * m) := by omega
  exact lt_of_mul_lt_mul_left key (Nat.zero_le _)

end CollatzConjecture.AffineRaySurvivorBound
