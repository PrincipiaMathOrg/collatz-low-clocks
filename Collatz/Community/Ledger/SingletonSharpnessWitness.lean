import Mathlib

/-!
# Singleton sharpness: one genuine/bad survivor

The abstract existential of part lean-4157206d93cf, with the witness
`Genuine = BadRep = (· = 82)`, `assigned = id`, `radius = 0`, `R = True` and
`ReachesOne = (· ≠ 82)` (tcejvan19 n-d2b0fce1a2; data note n-fd7750de50).
No Collatz definitions are involved. It shows that the 19/20 census, the
genuine/bad bijection and the interval bound allow a single survivor; it
discharges neither row-314 callback.
-/

namespace Collatz.Community.Ledger.SingletonSharpnessWitness

open Classical in
/-- The census bound fails to exclude a single genuine survivor. -/
theorem census_singleton (X : ℕ) (hX : 0 < X) :
    (Finset.filter (· = 82) (Finset.Icc 1 X)).card ^ 20 ≤
      (11 * 2 ^ 19) ^ 20 * (4 * X) ^ 19 := by
  have hcard : (Finset.filter (· = 82) (Finset.Icc 1 X)).card ≤ 1 := by
    rw [Finset.card_le_one]
    intro a ha b hb
    rw [Finset.mem_filter] at ha hb
    rw [ha.2, hb.2]
  have hpow : (Finset.filter (· = 82) (Finset.Icc 1 X)).card ^ 20 ≤ 1 := by
    calc _ ≤ 1 ^ 20 := Nat.pow_le_pow_left hcard 20
      _ = 1 := by norm_num
  have hpos : 0 < (11 * 2 ^ 19) ^ 20 * (4 * X) ^ 19 := by positivity
  omega

open Classical in
/-- The abstract sharpness existential, with the singleton witness at `82`. -/
theorem sharpness :
    ∃ (Genuine BadRep ReachesOne : ℕ → Prop) (assigned radius : ℕ → ℕ)
      (R : ℕ → ℕ → ℕ → Prop),
      (∃! b, Genuine b) ∧ (∃! a, BadRep a) ∧
      Nonempty ({b // Genuine b} ≃ {a // BadRep a}) ∧
      (∀ b, Genuine b → BadRep (assigned b) ∧ assigned b ≤ 4 * b - 1) ∧
      (∀ X > 0, (Finset.filter Genuine (Finset.Icc 1 X)).card ^ 20 ≤
        (11 * 2 ^ 19) ^ 20 * (4 * X) ^ 19) ∧
      (∀ a > 0, R (radius a) a 1) ∧
      (∃ a, BadRep a ∧ ¬ ReachesOne a) ∧
      (∀ n > 0, ¬ BadRep n → ReachesOne n) := by
  refine ⟨(· = 82), (· = 82), (· ≠ 82), id, fun _ => 0, fun _ _ _ => True,
    ⟨82, rfl, fun _ h => h⟩, ⟨82, rfl, fun _ h => h⟩, ⟨Equiv.refl _⟩, ?_,
    fun X hX => by convert census_singleton X hX, fun _ _ => trivial,
    ⟨82, rfl, fun h => h rfl⟩, fun _ _ h => h⟩
  intro b hb
  subst hb
  exact ⟨rfl, by norm_num⟩

end Collatz.Community.Ledger.SingletonSharpnessWitness
