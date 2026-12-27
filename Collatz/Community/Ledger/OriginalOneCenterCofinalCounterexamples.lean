import Collatz.Community.Ledger.OriginalOneCenterExcursions

/-! # Cofinal counterexamples immediately below the sharp excursion depths -/
namespace CollatzConjecture.OriginalOneCenterExcursions
open Function
local notation "T" => shortcutStep

/-- At the preceding depth, both the cheaper source and the target
can be taken arbitrarily large on a single parity progression. -/
def CofinalCounterexamples (M H : ℕ) : Prop :=
  ∀ L, ∃ C Y j, L < C ∧ C < Y ∧ Y ≡ 1 [MOD 3^H] ∧ T^[j] C = Y ∧
    ∀ i ≤ j, T^[i] C ≤ M*Y

private theorem counter_ray (M H C Y j : ℕ)
    (data : C < Y ∧ Y ≡ 1 [MOD 3^H] ∧ T^[j] C = Y ∧
      2^j ≤ shortcutSlope j C ∧ 3^H ∣ shortcutSlope j C ∧
      ∀ i : Fin (j+1), T^[i.val] C ≤ M*Y ∧
        shortcutSlope i.val C*2^(j-i.val) ≤ M*shortcutSlope j C) :
    CofinalCounterexamples M H := by
  obtain ⟨cheap, phase, ends, rate, divides, bounded⟩ := data
  intro L
  let t := L+1
  have large := Nat.le_mul_of_pos_left t (by positivity : 0 < 2^j)
  have res : shortcutSlope j C*t ≡ 0 [MOD 3^H] :=
    Nat.modEq_zero_iff_dvd.mpr (divides.trans (dvd_mul_right _ _))
  have next : Y+shortcutSlope j C*t ≡ 1 [MOD 3^H] := by
    simpa only [Nat.add_zero] using phase.add res
  refine ⟨C+2^j*t, Y+shortcutSlope j C*t, j, by dsimp only [t] at *; omega,
    Nat.add_lt_add_of_lt_of_le cheap (Nat.mul_le_mul_right t rate), next, ?_, ?_⟩
  · rw [shortcutIterate_add_pow, ends]
  · intro i lim
    have q : 2^j*t = 2^i*(2^(j-i)*t) := by
      rw [← Nat.mul_assoc, ← pow_add, Nat.add_sub_of_le lim]
    rw [q, shortcutIterate_add_pow, ← Nat.mul_assoc (shortcutSlope i C) _ t,
      Nat.mul_add M Y (shortcutSlope j C*t), ← Nat.mul_assoc M (shortcutSlope j C) t]
    obtain ⟨base, step⟩ := bounded ⟨i, by omega⟩
    exact Nat.add_le_add base (Nat.mul_le_mul_right _ step)

theorem cofinal_preceding :
    CofinalCounterexamples 2 1 ∧ CofinalCounterexamples 4 3 ∧ CofinalCounterexamples 16 8 :=
  ⟨counter_ray 2 1 3 4 3 (by decide +kernel),
    counter_ray 4 3 303 433 9 (by decide +kernel),
    counter_ray 16 8 1042543 1128493 30 (by decide +kernel)⟩

#print axioms cofinal_preceding
end CollatzConjecture.OriginalOneCenterExcursions
