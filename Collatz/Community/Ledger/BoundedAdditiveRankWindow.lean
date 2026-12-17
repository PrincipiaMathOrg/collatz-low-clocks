/-!
Bounded additive rank replay/window arithmetic (n-39834002c9,
think-cdc56a59a231).

Standalone, no imports. For `V x = x + φ x`, `|φ| ≤ A`:
* replay: `c ≤ B - 2A - 1 → V c < V B`;
* window: `V c < V B → c < B + 2A`, so new helpers versus plain size
  lie in `[B, B+2A)`, width `2A` independent of `B`;
* gap-144 replay when `A < 72`; window sharpness;
* periodic-multiplier contrast arithmetic core.

Plain significance: verification/formalization of the bounded-rank
obstruction, building on n-a500a5137d. Not a new mechanism; finite-menu
exclusion / StepOnS link are catalogue facts, explicit hypotheses here.
No callback discharged alone.
-/

namespace BoundedAdditiveRankWindow

/-- Bounded additive rank `V x = x + φ x` with `|φ| ≤ A` (integers). -/
def V (φ : Int → Int) (x : Int) : Int := x + φ x

theorem replay_of_le {φ : Int → Int} {A B c : Int}
    (hφ : ∀ x, -A ≤ φ x ∧ φ x ≤ A)
    (hc : c ≤ B - 2 * A - 1) : V φ c < V φ B := by
  have h1 := (hφ c).2
  have h2 := (hφ B).1
  unfold V
  omega

theorem window_of_lt {φ : Int → Int} {A B c : Int}
    (hφ : ∀ x, -A ≤ φ x ∧ φ x ≤ A)
    (h : V φ c < V φ B) : c < B + 2 * A := by
  have h1 := (hφ c).1
  have h2 := (hφ B).2
  unfold V at h
  omega

/-- New affordable helpers versus plain size lie in `[B, B+2A)`. -/
theorem new_helper_window {φ : Int → Int} {A B c : Int}
    (hφ : ∀ x, -A ≤ φ x ∧ φ x ≤ A)
    (h : V φ c < V φ B) (hB : B ≤ c) : B ≤ c ∧ c < B + 2 * A :=
  ⟨hB, window_of_lt hφ h⟩

/-- Family gap 144: if `A < 72`, every `c ≤ B - 144` replays. -/
theorem replay_gap144 {φ : Int → Int} {A B c : Int}
    (hφ : ∀ x, -A ≤ φ x ∧ φ x ≤ A) (hA : A < 72)
    (hc : c ≤ B - 144) : V φ c < V φ B := by
  apply replay_of_le hφ
  omega

/-- Sharpness direction: the window bound cannot be improved from `|φ| ≤ A`
alone; the extremal constant shifts attain offsets arbitrarily close to `2A`.
Here: for every `A ≥ 1`, some bounded `φ` makes `c = B + 2A - 1`
affordable. -/
theorem window_sharp {A B : Int} (hA : 1 ≤ A) :
    ∃ φ : Int → Int, (∀ x, -A ≤ φ x ∧ φ x ≤ A) ∧
      V φ (B + 2 * A - 1) < V φ B := by
  refine ⟨fun x => if x = B then A else -A, ?_, ?_⟩
  · intro x
    by_cases hx : x = B <;> simp [hx] <;> omega
  · unfold V
    have h1 : (B + 2 * A - 1) ≠ B := by omega
    simp [h1]
    omega

/-- Periodic multiplier contrast, arithmetic core: if `gmax > gmin ≥ 1`
(integers, scaled), then for all sufficiently large `B` — concretely
`B > 144 * gmax` suffices when `gmax - gmin ≥ 1` —
`gmax * (B - 144) ≥ gmin * B`, so a residue multiplier rank with those
extreme values at `c = B - 144` and `B` does not replay that purchase. -/
theorem multiplier_replay_fails {gmin gmax B : Int}
    (hg0 : 0 ≤ gmin) (hg : gmin + 1 ≤ gmax) (hB : 144 * gmax < B) :
    gmin * B ≤ gmax * (B - 144) := by
  have h1 : gmin * B ≤ (gmax - 1) * B := by
    apply Int.mul_le_mul_of_nonneg_right (by omega)
    omega
  have h2 : (gmax - 1) * B = gmax * (B - 144) - (B - 144 * gmax) := by
    rw [Int.sub_mul, Int.mul_sub]
    have hcomm : gmax * 144 = 144 * gmax := Int.mul_comm _ _
    omega
  omega

/-- Packaging: bounded additive rank replays deep purchases and gains only
a finite window; combined with a catalogue finite-menu obstruction
(explicit hypothesis), it cannot cover parents missing every helper in
that window. -/
theorem cannot_cover_of_finite_menu {φ : Int → Int} {A B : Int}
    (hφ : ∀ x, -A ≤ φ x ∧ φ x ≤ A)
    (hmenu : ∀ c, c < B + 2 * A → ¬ (V φ c < V φ B))
    (c : Int) : ¬ (V φ c < V φ B) := by
  intro h
  exact hmenu c (window_of_lt hφ h) h

theorem affordable_classification {φ : Int → Int} {A B c : Int}
    (hφ : ∀ x, -A ≤ φ x ∧ φ x ≤ A)
    (h : V φ c < V φ B) :
    c ≤ B - 2 * A - 1 ∨ (B - 2 * A ≤ c ∧ c < B + 2 * A) := by
  have hw := window_of_lt hφ h
  omega

end BoundedAdditiveRankWindow
