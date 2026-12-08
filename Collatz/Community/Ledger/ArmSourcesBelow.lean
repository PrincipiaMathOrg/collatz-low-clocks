import Collatz.Community.Ledger.AllClockAncestors
import Collatz.Ledger.FourfoldSideScarcity

/-! # Ordinary and shortcut hits of a target that is two modulo three

The shortcut orbit of `n` omits exactly the values `3 * m + 1` after an odd
`m`. A target `x` with `x % 3 = 2` is never of that form, so `n` reaches `x`
under the ordinary map exactly when it hits `x` under the shortcut map. This
turns `AllClockAncestors.allClock_count_bound` into a bound on the odd starts
below `z` that enter through the full alternate arm `4 * z`.
-/

namespace CollatzConjecture
namespace AllClockAncestors

open Function InselmannHeightBand

private theorem sc_even {x : ℕ} (h : Even x) : shortcutStep x = collatzStep x := by
  unfold shortcutStep collatzStep
  rw [ite_eq_left h, ite_eq_left h]

private theorem sc_odd {x : ℕ} (h : ¬Even x) :
    shortcutStep x = collatzStep (collatzStep x) := by
  have h1 : collatzStep x = 3 * x + 1 := by
    unfold collatzStep
    rw [ite_eq_right h]
  have h2 : Even (3 * x + 1) := by
    rw [Nat.even_iff] at h ⊢
    omega
  rw [h1]
  unfold shortcutStep collatzStep
  rw [ite_eq_right h, ite_eq_left h2]

/-- A value that is two modulo three on the ordinary orbit is on the shortcut orbit. -/
theorem shortcut_hit_of_ordinary_hit {x : ℕ} (hx : x % 3 = 2) :
    ∀ (i n : ℕ), collatzStep^[i] n = x → ∃ s, shortcutStep^[s] n = x := by
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    intro n hn
    by_cases hi : i = 0
    · subst hi
      exact ⟨0, hn⟩
    by_cases he : Even n
    · obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
      rw [iterate_succ_apply] at hn
      obtain ⟨s, hs⟩ := ih j (by omega) (collatzStep n) hn
      exact ⟨s + 1, by rw [iterate_succ_apply, sc_even he]; exact hs⟩
    · have h1 : collatzStep n = 3 * n + 1 := by
        unfold collatzStep
        rw [ite_eq_right he]
      by_cases hi1 : i = 1
      · subst hi1
        rw [iterate_one, h1] at hn
        omega
      · obtain ⟨j, rfl⟩ : ∃ j, i = j + 2 := ⟨i - 2, by omega⟩
        rw [iterate_succ_apply, iterate_succ_apply] at hn
        obtain ⟨s, hs⟩ := ih j (by omega) (collatzStep (collatzStep n)) hn
        exact ⟨s + 1, by rw [iterate_succ_apply, sc_odd he]; exact hs⟩

/-- **Bridge.** For a target that is two modulo three, ordinary reachability
and a shortcut hit are the same. -/
theorem reachesTarget_iff_shortcut_hit {x n : ℕ} (hx : x % 3 = 2) :
    reachesTarget x n ↔ ∃ s, shortcutStep^[s] n = x := by
  constructor
  · rintro ⟨i, hi⟩
    exact shortcut_hit_of_ordinary_hit hx i n hi
  · rintro ⟨s, hs⟩
    obtain ⟨i, hi⟩ := exists_collatzIterate_eq_shortcutIterate s n
    exact ⟨i, by rw [hi, hs]⟩

/-- The bridge for the full alternate arm `4 * z` at `z % 3 = 2`. -/
theorem reachesTarget_fourfold_iff_shortcut_hit {z n : ℕ} (hz : z % 3 = 2) :
    reachesTarget (4 * z) n ↔ ∃ s, shortcutStep^[s] n = 4 * z :=
  reachesTarget_iff_shortcut_hit (by omega)

/-- The odd starts below `z` whose ordinary orbit hits `4 * z`. -/
noncomputable def armSourcesBelow (z : ℕ) : Finset ℕ := by
  classical
  exact (Finset.range z).filter (fun a => Odd a ∧ reachesTarget (4 * z) a)

theorem mem_armSourcesBelow {z a : ℕ} :
    a ∈ armSourcesBelow z ↔ a < z ∧ Odd a ∧ reachesTarget (4 * z) a := by
  classical
  simp only [armSourcesBelow, Finset.mem_filter, Finset.mem_range]

theorem armSourcesBelow_subset_allClockSources {z : ℕ} (hz3 : z % 3 = 2) :
    armSourcesBelow z ⊆ allClockSources z (4 * z) := by
  intro a ha
  obtain ⟨hlt, hodd, hreach⟩ := mem_armSourcesBelow.mp ha
  exact mem_allClockSources.mpr ⟨⟨hodd.pos, hlt.le⟩,
    (reachesTarget_fourfold_iff_shortcut_hit hz3).mp hreach⟩

/-- **The count `V(z)` without a tiny visitor.** With the exceptional-set
bound as an explicit hypothesis: if `z ≥ 2^33`, `z % 3 = 2`, and no positive
start `y ≤ 2 z^(1/16)` reaches `4 * z`, then the odd starts below `z` reaching
`4 * z` number at most `3 z^(3/4) + C z^(1-D)`. -/
theorem armSourcesBelow_card_bound {C D : ℝ}
    (hbad : ∀ X : ℕ, 1 ≤ X → (badSources X).card ≤ C * (X : ℝ) ^ (1 - D))
    {z : ℕ} (hz : 2 ^ 33 ≤ z) (hz3 : z % 3 = 2)
    (hno : ∀ y : ℕ, 0 < y → (y : ℝ) ≤ 2 * (z : ℝ) ^ (1 / 16 : ℝ) →
      ¬reachesTarget (4 * z) y) :
    ((armSourcesBelow z).card : ℝ) ≤
      3 * (z : ℝ) ^ (3 / 4 : ℝ) + C * (z : ℝ) ^ (1 - D) := by
  have hzr : ((z : ℕ) : ℝ) / 2 ≤ ((4 * z : ℕ) : ℝ) := by
    push_cast
    have hnonneg : (0 : ℝ) ≤ z := Nat.cast_nonneg z
    linarith
  have hno' : ∀ y : ℕ, 0 < y → (y : ℝ) ≤ 2 * (z : ℝ) ^ (1 / 16 : ℝ) →
      ∀ s, shortcutStep^[s] y ≠ 4 * z := by
    intro y hy hle s hs
    exact hno y hy hle ((reachesTarget_fourfold_iff_shortcut_hit hz3).mpr ⟨s, hs⟩)
  have hcard : ((armSourcesBelow z).card : ℝ) ≤ ((allClockSources z (4 * z)).card : ℝ) := by
    exact_mod_cast Finset.card_le_card (armSourcesBelow_subset_allClockSources hz3)
  exact hcard.trans (allClock_count_bound hbad hz hzr hno')

/-- **Many sub-height sources force a tiny visitor of the arm.** -/
theorem exists_tiny_arm_visitor_of_many_sources {C D : ℝ}
    (hbad : ∀ X : ℕ, 1 ≤ X → (badSources X).card ≤ C * (X : ℝ) ^ (1 - D))
    {z : ℕ} (hz : 2 ^ 33 ≤ z) (hz3 : z % 3 = 2)
    (hmany : 3 * (z : ℝ) ^ (3 / 4 : ℝ) + C * (z : ℝ) ^ (1 - D) <
      ((armSourcesBelow z).card : ℝ)) :
    ∃ y : ℕ, 0 < y ∧ (y : ℝ) ≤ 2 * (z : ℝ) ^ (1 / 16 : ℝ) ∧ reachesTarget (4 * z) y := by
  by_contra hcon
  have hno : ∀ y : ℕ, 0 < y → (y : ℝ) ≤ 2 * (z : ℝ) ^ (1 / 16 : ℝ) →
      ¬reachesTarget (4 * z) y := by
    intro y hy hle hreach
    exact hcon ⟨y, hy, hle, hreach⟩
  exact (not_lt_of_ge (armSourcesBelow_card_bound hbad hz hz3 hno)) hmany

end AllClockAncestors
end CollatzConjecture
