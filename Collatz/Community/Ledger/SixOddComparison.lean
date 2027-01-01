import Collatz.Ledger.MixedResiduesMore

/-!
A one-sixteenth comparison for an arbitrary number of OOOOOOE blocks.
The two exits are specified by low bits of the actual shortcut state.
The statements concern a smaller meeting and do not assume termination.
-/

namespace CollatzConjecture.SixOddComparison
open Function

set_option maxRecDepth 12000
set_option maxHeartbeats 1600000

def A (x : ℕ) : ℕ := 4096 * x + 5567
def B (x : ℕ) : ℕ := 8192 * x + 9063

/-- The 28 odd shortcuts encode 28 powers of three at the caller. -/
theorem enter {m : ℕ} (h : m % 22876792454961 = 2502149174760) :
    ∃ y : ℕ, 0 < y ∧ 16 * y < m ∧ shortcutStep^[28] y = A m := by
  let t := m / 22876792454961
  have hm : m = 2502149174760 + 22876792454961 * t := by dsimp [t]; omega
  refine ⟨120259084287 + 2 ^ 28 * (4096 * t), by positivity, ?_, ?_⟩
  · norm_num
    omega
  · rw [shortcutIterate_add_pow,
      show shortcutStep^[28] 120259084287 = 10248803019822527 by decide,
      show shortcutSlope 28 120259084287 = 22876792454961 by decide]
    unfold A
    omega

theorem initial {x : ℕ} (h : x % 16 = 7) :
    shortcutStep^[3] (A x) = B (shortcutStep^[4] x) := by
  let t := x / 16
  have hx : x = 7 + 2 ^ 4 * t := by dsimp [t]; omega
  have hb : A x = 34239 + 2 ^ 3 * (8192 * t) := by unfold A; norm_num; omega
  rw [hb, shortcutIterate_add_pow, hx, shortcutIterate_add_pow,
    show shortcutStep^[3] 34239 = 115559 by decide,
    show shortcutSlope 3 34239 = 27 by decide,
    show shortcutStep^[4] 7 = 13 by decide,
    show shortcutSlope 4 7 = 27 by decide]
  unfold B
  omega

theorem repeatSix {x : ℕ} (h : x % 128 = 63) :
    shortcutStep^[7] (B x) = B (shortcutStep^[7] x) := by
  let t := x / 128
  have hx : x = 63 + 2 ^ 7 * t := by dsimp [t]; omega
  have hb : B x = 525159 + 2 ^ 7 * (8192 * t) := by unfold B; norm_num; omega
  rw [hb, shortcutIterate_add_pow, hx, shortcutIterate_add_pow,
    show shortcutStep^[7] 525159 = 2990951 by decide,
    show shortcutSlope 7 525159 = 729 by decide,
    show shortcutStep^[7] 63 = 364 by decide,
    show shortcutSlope 7 63 = 729 by decide]
  unfold B
  omega

theorem exitG {x : ℕ} (h : x % 134217728 = 68470783) :
    shortcutStep^[40] (B x) = (shortcutStep^[27] x) := by
  let t := x / 134217728
  have hx : x = 68470783 + 2 ^ 27 * t := by dsimp [t]; omega
  have hb : B x = 560912663399 + 2 ^ 40 * (1 * t) := by unfold B; norm_num; omega
  rw [hb, shortcutIterate_add_pow, hx, shortcutIterate_add_pow,
    show shortcutStep^[40] 560912663399 = 1778772935 by decide,
    show shortcutSlope 40 560912663399 = 3486784401 by decide,
    show shortcutStep^[27] 68470783 = 1778772935 by decide,
    show shortcutSlope 27 68470783 = 3486784401 by decide]
  omega

theorem exitE {x : ℕ} (h : x % 33554432 = 23778303) :
    shortcutStep^[38] (B x) = (shortcutStep^[25] x) := by
  let t := x / 33554432
  have hx : x = 23778303 + 2 ^ 25 * t := by dsimp [t]; omega
  have hb : B x = 194791867239 + 2 ^ 38 * (1 * t) := by unfold B; norm_num; omega
  rw [hb, shortcutIterate_add_pow, hx, shortcutIterate_add_pow,
    show shortcutStep^[38] 194791867239 = 274545020 by decide,
    show shortcutSlope 38 194791867239 = 387420489 by decide,
    show shortcutStep^[25] 23778303 = 274545020 by decide,
    show shortcutSlope 25 23778303 = 387420489 by decide]
  omega

/-- End at either of the two exits following n complete six-odd blocks. -/
def Runs : ℕ → ℕ → Prop
  | 0, x => x % 134217728 = 68470783 ∨ x % 33554432 = 23778303
  | n + 1, x => x % 128 = 63 ∧ Runs n (shortcutStep^[7] x)

theorem follow {n x : ℕ} (h : Runs n x) :
    ∃ i : ℕ, (i = 7 * n + 27 ∨ i = 7 * n + 25) ∧
      shortcutStep^[i + 13] (B x) = shortcutStep^[i] x := by
  induction n generalizing x with
  | zero =>
    rw [Runs] at h
    rcases h with h | h
    · exact ⟨27, Or.inl rfl, exitG h⟩
    · exact ⟨25, Or.inr rfl, exitE h⟩
  | succ n ih =>
    rw [Runs] at h
    obtain ⟨i, hi, join⟩ := ih h.2
    refine ⟨i + 7, by omega, ?_⟩
    rw [show i + 7 + 13 = (i + 13) + 7 by omega, iterate_add_apply,
      repeatSix h.1, join, iterate_add_apply]

/-- The helper is positive and smaller by a factor exceeding sixteen.
Its shortcut date exceeds the source date by exactly forty steps. -/
theorem smaller {m n : ℕ} (ht : m % 22876792454961 = 2502149174760)
    (h₀ : m % 16 = 7) (h : Runs n (shortcutStep^[4] m)) :
    ∃ y i : ℕ, 0 < y ∧ 16 * y < m ∧ (i = 7 * n + 31 ∨ i = 7 * n + 29) ∧
      shortcutStep^[i] m = shortcutStep^[i + 40] y := by
  obtain ⟨y, hy, lt, start⟩ := enter ht
  obtain ⟨i, hi, join⟩ := follow h
  refine ⟨y, i + 4, hy, lt, by omega, ?_⟩
  rw [show i + 4 + 40 = (i + 13) + (3 + 28) by omega,
    iterate_add_apply (f := shortcutStep) (i + 13) (3 + 28),
    iterate_add_apply (f := shortcutStep) 3 28, start, initial h₀,
    join, iterate_add_apply]

theorem meetsSmaller {m n : ℕ} (ht : m % 22876792454961 = 2502149174760)
    (h₀ : m % 16 = 7) (h : Runs n (shortcutStep^[4] m)) : MeetsSmaller m := by
  obtain ⟨y, i, hy, lt, _, join⟩ := smaller ht h₀ h
  obtain ⟨j, hj⟩ := exists_collatzIterate_eq_shortcutIterate i m
  obtain ⟨k, hk⟩ := exists_collatzIterate_eq_shortcutIterate (i+40) y
  exact ⟨y, j, k, hy, by omega, hj.trans (join.trans hk.symm)⟩

theorem repeatThirty {x : ℕ} (h : x % 1073741824 = 686820351) :
    shortcutStep^[30] (B x) = B (shortcutStep^[30] x) := by
  let t := x / 1073741824
  have hx : x = 686820351 + 2 ^ 30 * t := by dsimp [t]; omega
  have hb : B x = 5626432324455 + 2 ^ 30 * (8192 * t) := by unfold B; norm_num; omega
  rw [hb, shortcutIterate_add_pow, hx, shortcutIterate_add_pow,
    show shortcutStep^[30] 5626432324455 = 493312463610727 by decide,
    show shortcutSlope 30 5626432324455 = 94143178827 by decide,
    show shortcutStep^[30] 686820351 = 60218806592 by decide,
    show shortcutSlope 30 686820351 = 94143178827 by decide]
  unfold B
  omega

/-- A finite list of returns in any order, followed by either terminal test.
The second index is the source shortcut time from this state to agreement. -/
inductive Schedule : ℕ → ℕ → Prop
  | g {x : ℕ} : x % 134217728 = 68470783 → Schedule x 27
  | e {x : ℕ} : x % 33554432 = 23778303 → Schedule x 25
  | short {x k : ℕ} : x % 128 = 63 →
      Schedule (shortcutStep^[7] x) k → Schedule x (k + 7)
  | long {x k : ℕ} : x % 1073741824 = 686820351 →
      Schedule (shortcutStep^[30] x) k → Schedule x (k + 30)

theorem followSchedule {x k : ℕ} (h : Schedule x k) :
    shortcutStep^[k + 13] (B x) = shortcutStep^[k] x := by
  induction h with
  | g h => exact exitG h
  | e h => exact exitE h
  | @short x k h _ ih =>
    rw [show k + 7 + 13 = (k + 13) + 7 by omega, iterate_add_apply,
        repeatSix h, ih, iterate_add_apply]
  | @long x k h _ ih =>
    rw [show k + 30 + 13 = (k + 13) + 30 by omega, iterate_add_apply,
        repeatThirty h, ih, iterate_add_apply]

theorem scheduleSmaller {m k : ℕ} (ht : m % 22876792454961 = 2502149174760)
    (h₀ : m % 16 = 7) (h : Schedule (shortcutStep^[4] m) k) :
    ∃ y : ℕ, 0 < y ∧ 16 * y < m ∧
      shortcutStep^[k + 4] m = shortcutStep^[k + 44] y := by
  obtain ⟨y, hy, lt, start⟩ := enter ht
  refine ⟨y, hy, lt, ?_⟩
  rw [show k + 44 = (k + 13) + (3 + 28) by omega,
    iterate_add_apply (f := shortcutStep) (k + 13) (3 + 28),
    iterate_add_apply (f := shortcutStep) 3 28, start, initial h₀,
    followSchedule h, iterate_add_apply]

theorem scheduleMeetsSmaller {m k : ℕ} (ht : m % 22876792454961 = 2502149174760)
    (h₀ : m % 16 = 7) (h : Schedule (shortcutStep^[4] m) k) : MeetsSmaller m := by
  obtain ⟨y, hy, lt, join⟩ := scheduleSmaller ht h₀ h
  obtain ⟨j, hj⟩ := exists_collatzIterate_eq_shortcutIterate (k+4) m
  obtain ⟨i, hi⟩ := exists_collatzIterate_eq_shortcutIterate (k+44) y
  exact ⟨y, j, i, hy, by omega, hj.trans (join.trans hi.symm)⟩

/-- When x has an accepted schedule, the larger partner B x itself has
a strongly smaller visitor, with no ternary guard on x. -/
theorem partnerMeetsSmaller {x k : ℕ} (h : Schedule x k) : MeetsSmaller (B x) := by
  have hx : 0 < x := by cases h <;> omega
  obtain ⟨i, hi⟩ := exists_collatzIterate_eq_shortcutIterate (k+13) (B x)
  obtain ⟨j, hj⟩ := exists_collatzIterate_eq_shortcutIterate k x
  exact ⟨x, i, j, hx, by unfold B; omega, hi.trans ((followSchedule h).trans hj.symm)⟩

end CollatzConjecture.SixOddComparison

#print axioms CollatzConjecture.SixOddComparison.smaller
#print axioms CollatzConjecture.SixOddComparison.meetsSmaller
#print axioms CollatzConjecture.SixOddComparison.scheduleSmaller
#print axioms CollatzConjecture.SixOddComparison.scheduleMeetsSmaller
#print axioms CollatzConjecture.SixOddComparison.partnerMeetsSmaller
