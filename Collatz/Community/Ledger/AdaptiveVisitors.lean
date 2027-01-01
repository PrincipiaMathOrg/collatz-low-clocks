import Collatz.Ledger.AllOddExitSwitch

/-!
# Adaptive descent using two alternative visitors

A cheap visitor to each of two affine targets suffices to exclude the caller
as a component minimum.  The visit dates are arbitrary.  No restriction is
imposed on future odd runs, and the choice can depend on their actual exit.
-/

namespace CollatzConjecture.AdaptiveVisitors

open Function

set_option maxHeartbeats 800000
set_option maxRecDepth 8000

/-- Coincidence at possibly different shortcut dates. -/
def Join (x y : ℕ) : Prop := ∃ i j : ℕ, shortcutStep^[i] x = shortcutStep^[j] y

/-- A visitor below the particular caller, with no clock bound. -/
def Cheap (m x : ℕ) : Prop := ∃ y, 0 < y ∧ y < m ∧ Join x y

theorem Join.symm {x y : ℕ} (h : Join x y) : Join y x := by
  obtain ⟨i, j, e⟩ := h
  exact ⟨j, i, e.symm⟩

theorem Join.trans {x y z : ℕ} (h : Join x y) (g : Join y z) : Join x z := by
  obtain ⟨i, j, e⟩ := h
  obtain ⟨p, q, f⟩ := g
  refine ⟨p + i, j + q, ?_⟩
  rw [iterate_add_apply, e, ← iterate_add_apply, Nat.add_comm p j,
    iterate_add_apply, f, iterate_add_apply]

theorem Join.pay {m x : ℕ} (h : Join m x) (hc : Cheap m x) : MeetsSmaller m := by
  obtain ⟨y, hy, hlt, hxy⟩ := hc
  obtain ⟨i, j, e⟩ := h.trans hxy
  obtain ⟨k, hk⟩ := exists_collatzIterate_eq_shortcutIterate i m
  obtain ⟨l, hl⟩ := exists_collatzIterate_eq_shortcutIterate j y
  exact ⟨y, k, l, hy, hlt, hk.trans (e.trans hl.symm)⟩

theorem Join.drop {m x : ℕ} (h : Join m x) (hx : 0 < x) (hxm : x < m) :
    MeetsSmaller m :=
  h.pay ⟨x, hx, hxm, 0, 0, rfl⟩

/-- A maximal odd run joins the input to one of these two companions. -/
theorem companion {x : ℕ} (ho : x % 2 = 1) : Join x (x / 2) ∨ Join x (2 * x + 1) := by
  obtain ⟨e, u, hu, hx⟩ := Nat.exists_eq_two_pow_mul_odd (show x + 1 ≠ 0 by omega)
  have hu₁ := Nat.odd_iff.mp hu
  have hpos : 0 < u := by omega
  cases e with
  | zero => norm_num at hx; omega
  | succ j =>
    have h1 : x + 1 = 2 * (2 ^ j * u) := by rw [hx, pow_succ]; ring
    have hp : 3 ^ j * u % 2 = 1 :=
      Nat.odd_iff.mp ((show Odd (3 : ℕ) by decide).pow.mul hu)
    by_cases h : 3 ^ j * u % 4 = 3
    · left
      have he := allOddExit_shortcutMerger hpos h
      rw [show 2 ^ (j + 1) * u - 1 = x by omega,
        show 2 ^ j * u - 1 = x / 2 by omega] at he
      exact ⟨_, _, he⟩
    · right
      have h' : 3 ^ (j + 1) * u % 4 = 3 := by
        rw [show 3 ^ (j + 1) * u = 3 * (3 ^ j * u) by ring]
        omega
      have he := allOddExit_shortcutMerger hpos h'
      have hd : 2 ^ (j + 1 + 1) * u = 2 * (x + 1) := by rw [hx, pow_succ]; ring
      rw [show 2 ^ (j + 1 + 1) * u - 1 = 2 * x + 1 by omega,
        show 2 ^ (j + 1) * u - 1 = x by omega] at he
      exact ⟨_, _, he.symm⟩

/-- A later value in the open interval (1, 2m) only needs a cheap visitor
to its upper companion.  Even values in the interval descend directly. -/
theorem near {m x : ℕ} (h : Join m x) (lo : 1 < x) (hi : x < 2 * m)
    (hc : Cheap m (2 * x + 1)) : MeetsSmaller m := by
  by_cases he : x % 2 = 0
  · have h1 : Join x (x / 2) := by
      refine ⟨1, 0, ?_⟩
      simp [shortcutStep, Nat.even_iff, he]
    exact (h.trans h1).drop (by omega) (by omega)
  rcases companion (x := x) (by omega) with hc' | hc'
  · exact (h.trans hc').drop (by omega) (by omega)
  · exact (h.trans hc').pay hc

theorem atCaller {m : ℕ} (hm : 1 < m) (hc : Cheap m (2 * m + 1)) : MeetsSmaller m :=
  near ⟨0, 0, rfl⟩ hm (by omega) hc

private theorem liftFour (x : ℕ) (h : x % 2 = 1) : Join x (4 * x + 1) := by
  refine ⟨1, 3, ?_⟩
  let t := x / 2
  have ht : x = 1 + 2 ^ 1 * t := by dsimp [t]; omega
  have hu : 4 * x + 1 = 5 + 2 ^ 3 * t := by norm_num at ht ⊢; omega
  rw [hu, ht, shortcutIterate_add_pow, shortcutIterate_add_pow,
    show shortcutStep^[1] 1 = 2 by decide, show shortcutSlope 1 1 = 3 by decide,
    show shortcutStep^[3] 5 = 2 by decide, show shortcutSlope 3 5 = 3 by decide]

private theorem firstArm {m : ℕ} (h : m % 8 = 7) :
    Join m (128 * m + 89) ∧ Join m (256 * m + 179) := by
  let t := m / 8
  have ht : m = 7 + 2 ^ 3 * t := by dsimp [t]; omega
  have hy : 128 * m + 89 = 985 + 2 ^ 10 * t := by norm_num at ht ⊢; omega
  have hz : 256 * m + 179 = 1971 + 2 ^ 11 * t := by norm_num at ht ⊢; omega
  refine ⟨⟨3, 10, ?_⟩, ⟨3, 11, ?_⟩⟩
  · rw [hy, ht, shortcutIterate_add_pow, shortcutIterate_add_pow,
      show shortcutStep^[3] 7 = 26 by decide, show shortcutSlope 3 7 = 27 by decide,
      show shortcutStep^[10] 985 = 26 by decide, show shortcutSlope 10 985 = 27 by decide]
  · rw [hz, ht, shortcutIterate_add_pow, shortcutIterate_add_pow,
      show shortcutStep^[3] 7 = 26 by decide, show shortcutSlope 3 7 = 27 by decide,
      show shortcutStep^[11] 1971 = 26 by decide, show shortcutSlope 11 1971 = 27 by decide]

private theorem secondArm {m : ℕ} (h : m % 8 = 3) :
    ∃ x, Join m x ∧ 1 < x ∧ x < 2 * m ∧
      Join (2 * x + 1) (16 * m + 17) ∧ Join (2 * x + 1) (32 * m + 35) := by
  let t := m / 8
  let x := 4 + 9 * t
  have ht : m = 3 + 2 ^ 3 * t := by dsimp [t]; omega
  have hy : 16 * m + 17 = 65 + 2 ^ 4 * (8 * t) := by norm_num at ht ⊢; omega
  have hz : 32 * m + 35 = 131 + 2 ^ 5 * (8 * t) := by norm_num at ht ⊢; omega
  have hj := liftFour (2 * x + 1) (by omega)
  refine ⟨x, ⟨3, 0, ?_⟩, by dsimp [x]; omega, by dsimp [x]; norm_num at ht; omega,
    hj.trans ⟨0, 4, ?_⟩, hj.trans ⟨0, 5, ?_⟩⟩
  · rw [ht, shortcutIterate_add_pow, show shortcutStep^[3] 3 = 4 by decide,
      show shortcutSlope 3 3 = 9 by decide]
    rfl
  · rw [iterate_zero_apply, hy, shortcutIterate_add_pow,
      show shortcutStep^[4] 65 = 37 by decide, show shortcutSlope 4 65 = 9 by decide]
    dsimp [x]
    omega
  · rw [iterate_zero_apply, hz, shortcutIterate_add_pow,
      show shortcutStep^[5] 131 = 37 by decide, show shortcutSlope 5 131 = 9 by decide]
    dsimp [x]
    omega

/-- The two arms only require contacts with the named targets. Both dates of each
contact can vary with the input. The eventual orbit is otherwise unrestricted. -/
theorem adaptive {m : ℕ} (hm : 1 < m)
    (h₁ : Cheap m (128 * m + 89) ∨ Cheap m (256 * m + 179))
    (h₂ : Cheap m (16 * m + 17) ∨ Cheap m (32 * m + 35)) :
    MeetsSmaller m := by
  by_cases he : m % 2 = 0
  · have h : Join m (m / 2) := by
      refine ⟨1, 0, ?_⟩
      simp [shortcutStep, Nat.even_iff, he]
    exact h.drop (by omega) (by omega)
  by_cases h4 : m % 4 = 1
  · let t := m / 4
    have ht : m = 1 + 2 ^ 2 * t := by dsimp [t]; omega
    have h : Join m (1 + 3 * t) := by
      refine ⟨2, 0, ?_⟩
      rw [ht, shortcutIterate_add_pow, show shortcutStep^[2] 1 = 1 by decide,
        show shortcutSlope 2 1 = 3 by decide]
      rfl
    exact h.drop (by omega) (by norm_num at ht; omega)
  by_cases h8 : m % 8 = 7
  · obtain ⟨ha, hb⟩ := firstArm h8
    exact h₁.elim ha.pay hb.pay
  obtain ⟨x, hx, lo, hi, ha, hb⟩ := secondArm (m := m) (by omega)
  apply near hx lo hi
  rcases h₂ with ⟨z, hz, hlt, hc⟩ | ⟨z, hz, hlt, hc⟩
  · exact ⟨z, hz, hlt, ha.trans hc⟩
  · exact ⟨z, hz, hlt, hb.trans hc⟩

/-- An unconditional application to one trit cylinder, with no binary
hypothesis. The conclusion permits input-dependent clocks. -/
theorem progression {m : ℕ} (h : m % 43046721 = 21539124) : MeetsSmaller m := by
  let t := m / 43046721
  have ht : m = 21539124 + 43046721 * t := by dsimp [t]; omega
  refine adaptive (by omega) (Or.inl ?_) (Or.inl ?_)
  · refine ⟨16789503 + 2 ^ 18 * (128 * t), by positivity, ?_, 0, 18, ?_⟩
    · norm_num
      omega
    · rw [iterate_zero_apply, shortcutIterate_add_pow,
        show shortcutStep^[18] 16789503 = 2757007961 by decide,
        show shortcutSlope 18 16789503 = 43046721 by decide]
      omega
  · refine ⟨21249215 + 2 ^ 15 * (1296 * t), by positivity, ?_, 0, 15, ?_⟩
    · norm_num
      omega
    · rw [iterate_zero_apply, shortcutIterate_add_pow,
        show shortcutStep^[15] 21249215 = 344626001 by decide,
        show shortcutSlope 15 21249215 = 531441 by decide]
      omega

end CollatzConjecture.AdaptiveVisitors

#print axioms CollatzConjecture.AdaptiveVisitors.companion
#print axioms CollatzConjecture.AdaptiveVisitors.near
#print axioms CollatzConjecture.AdaptiveVisitors.atCaller
#print axioms CollatzConjecture.AdaptiveVisitors.adaptive
#print axioms CollatzConjecture.AdaptiveVisitors.progression
