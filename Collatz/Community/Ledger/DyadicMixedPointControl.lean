import Collatz.Community.Ledger.DyadicMixedPoint

/-! # Positive control for the one-merge model of `DyadicMixedPoint`

`DyadicMixedPoint.MergeLine` is satisfiable at `E = 10`.  The class
`z ≡ 9592 + 3 ^ 50 (mod 2 * 3 ^ 50)`, i.e. the odd members of `9592 (mod 3 ^ 50)`, carries a
one-merge line: one forward step, then the 88-letter backward word of
`MixedCheckpointE10.legal_hit` (it ends with ten `I`), from `T z` to the target
`m = 37602428693293425850563310591 + 75204857386586851700121796608 t`, which satisfies
`m ≡ 67 (mod 243)`, `2 ^ 10 ∣ m + 1` and `4 m + 2 < 5308443 z`.

So `DyadicMixedPoint.no_line_at_point` is a property of the point `(-1, 504259/32)` and not
of the model: the same definitions accept a line at another class.  `DropLine` is satisfiable
too (even `z`).  This file proves nothing about the conjecture. -/

namespace CollatzConjecture.DyadicMixedPointControl

open CollatzConjecture.TriplingMixedIntegerCheckpoint (Letter Back)
open CollatzConjecture.DyadicMixedPoint (MergeLine DropLine oddSteps step_odd)

/-- Follow a backward word on the affine family `x₁ + x₂ t` (`t = 0, 1, 2, …`) and compare
the end with the family `m₁ + m₂ t`.  `D` doubles; `I` needs `3 ∣ 2 x₁ - 1` and `3 ∣ 2 x₂`. -/
def rayWalk : List Letter → ℕ → ℕ → ℕ → ℕ → Bool
  | [], x₁, x₂, m₁, m₂ => decide (x₁ = m₁ ∧ x₂ = m₂)
  | .D :: w, x₁, x₂, m₁, m₂ => rayWalk w (2 * x₁) (2 * x₂) m₁ m₂
  | .I :: w, x₁, x₂, m₁, m₂ =>
    decide (3 * ((2 * x₁ - 1) / 3) + 1 = 2 * x₁ ∧ 3 * (2 * x₂ / 3) = 2 * x₂) &&
      rayWalk w ((2 * x₁ - 1) / 3) (2 * x₂ / 3) m₁ m₂

theorem rayWalk_sound : ∀ (w : List Letter) (x₁ x₂ m₁ m₂ : ℕ),
    rayWalk w x₁ x₂ m₁ m₂ = true → ∀ t : ℕ, Back (x₁ + x₂ * t) w (m₁ + m₂ * t) := by
  intro w
  induction w with
  | nil =>
    intro x₁ x₂ m₁ m₂ h t
    have h' : x₁ = m₁ ∧ x₂ = m₂ := of_decide_eq_true h
    obtain ⟨rfl, rfl⟩ := h'
    first
      | exact Back.nil _
      | exact Back.nil
  | cons c w ih =>
    intro x₁ x₂ m₁ m₂ h t
    cases c with
    | D =>
      have h' : rayWalk w (2 * x₁) (2 * x₂) m₁ m₂ = true := h
      have tail := ih (2 * x₁) (2 * x₂) m₁ m₂ h' t
      have e : 2 * x₁ + 2 * x₂ * t = 2 * (x₁ + x₂ * t) := by ring
      rw [e] at tail
      exact Back.double tail
    | I =>
      have h' : (decide (3 * ((2 * x₁ - 1) / 3) + 1 = 2 * x₁ ∧ 3 * (2 * x₂ / 3) = 2 * x₂) &&
          rayWalk w ((2 * x₁ - 1) / 3) (2 * x₂ / 3) m₁ m₂) = true := h
      rw [Bool.and_eq_true] at h'
      obtain ⟨hd, hw⟩ := h'
      obtain ⟨ha, hb⟩ := of_decide_eq_true hd
      have tail := ih ((2 * x₁ - 1) / 3) (2 * x₂ / 3) m₁ m₂ hw t
      obtain ⟨a, hadef⟩ : ∃ a, a = (2 * x₁ - 1) / 3 := ⟨_, rfl⟩
      obtain ⟨b, hbdef⟩ : ∃ b, b = 2 * x₂ / 3 := ⟨_, rfl⟩
      rw [← hadef] at ha tail
      rw [← hbdef] at hb tail
      have e : 3 * (a + b * t) + 1 = 2 * (x₁ + x₂ * t) := by
        have e1 : 3 * (a + b * t) + 1 = (3 * a + 1) + (3 * b) * t := by ring
        rw [e1, ha, hb]
        ring
      exact Back.inverse e tail

/-- The backward word of `MixedCheckpointE10.legal_hit`: 88 letters, the last ten are `I`. -/
def controlWord : List Letter :=
  [.D, .D, .I, .I, .D, .D, .D, .I, .I, .I, .D, .D, .D, .I, .D, .I, .I, .D, .D, .I, .I, .D, .D,
    .I, .I, .D, .D, .I, .I, .I, .I, .D, .D, .D, .I, .D, .I, .D, .D, .D, .I, .D, .I, .I, .I, .I,
    .D, .I, .D, .I, .D, .I, .I, .D, .I, .I, .I, .D, .D, .I, .D, .I, .I, .D, .I, .D, .D, .D, .D,
    .D, .D, .I, .D, .D, .D, .I, .D, .D, .I, .I, .I, .I, .I, .I, .I, .I, .I, .I]

set_option maxRecDepth 100000 in
theorem control_walk :
    rayWalk controlWord 1076846981537778883169762 2153693963075557766310747
      37602428693293425850563310591 75204857386586851700121796608 = true := by
  decide +kernel

/-- **Positive control.**  The odd members of the class `9592 (mod 3 ^ 50)` carry a
one-merge line with `E = 10` in the model of `DyadicMixedPoint`. -/
theorem merge_line_exists : MergeLine 10 1 50 (9592 + 3 ^ 50) := by
  refine ⟨1, le_refl 1, controlWord, fun t => ?_⟩
  show ∃ m, Back (shortcutStep^[1] (9592 + 3 ^ 50 + 2 ^ 1 * 3 ^ 50 * t)) controlWord m ∧
    m % 243 = 67 ∧ 2 ^ 10 ∣ m + 1 ∧
      4 * m + 2 < 5308443 * (9592 + 3 ^ 50 + 2 ^ 1 * 3 ^ 50 * t)
  have hz : 9592 + 3 ^ 50 + 2 ^ 1 * 3 ^ 50 * t =
      717897987691852588779841 + 1435795975383705177540498 * t := by ring
  have hodd : (717897987691852588779841 + 1435795975383705177540498 * t) % 2 = 1 := by omega
  have hT : shortcutStep (717897987691852588779841 + 1435795975383705177540498 * t) =
      1076846981537778883169762 + 2153693963075557766310747 * t := by
    rw [step_odd hodd]
    omega
  have hstep : shortcutStep^[1] (9592 + 3 ^ 50 + 2 ^ 1 * 3 ^ 50 * t) =
      1076846981537778883169762 + 2153693963075557766310747 * t := by
    rw [hz]
    first
      | exact hT
      | (rw [Function.iterate_one]; exact hT)
  have hback := rayWalk_sound controlWord _ _ _ _ control_walk t
  have h1024 : (2 : ℕ) ^ 10 = 1024 := by norm_num
  refine ⟨37602428693293425850563310591 + 75204857386586851700121796608 * t, ?_, ?_, ?_, ?_⟩
  · rw [hstep]
    exact hback
  · omega
  · rw [h1024]
    exact Nat.dvd_of_mod_eq_zero (by omega)
  · rw [hz]
    omega

/-- Even numbers drop in one step: `DropLine` is satisfiable. -/
theorem drop_line_exists : DropLine 1 0 := by
  refine ⟨1, le_refl 1, ?_⟩
  first
    | decide
    | simp [oddSteps]

#print axioms merge_line_exists
#print axioms drop_line_exists

end CollatzConjecture.DyadicMixedPointControl
