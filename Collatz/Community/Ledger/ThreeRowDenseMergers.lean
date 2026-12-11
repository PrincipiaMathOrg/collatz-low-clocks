import Collatz.Ledger.ProtectedShortcutClocks
import Collatz.Community.Ledger.DenseAffineMerger

namespace CollatzConjecture.ThreeRowDenseMergers

open Function

private theorem unit_iterate {b : ℕ} (hu : ¬3 ∣ b) (d : ℕ) :
    ¬3 ∣ (shortcutStep^[d]) b := by
  induction d with
  | zero => exact hu
  | succ d ih =>
    rw [iterate_succ_apply']
    exact fun h => ih ((shortcutStep_dvd_three_iff _).mp h).2

private theorem ordered_merger (A a b i j : ℕ) (hA : Odd A) (hij : i ≤ j)
    (hb : ¬3 ∣ b) :
    ∃ e r t : ℕ, ∀ n : ℕ,
      let m := 2 ^ e * n + r
      (shortcutStep^[t]) (3 ^ i * A * m + a) = (shortcutStep^[t]) (3 ^ j * A * m + b) := by
  obtain ⟨g, rfl⟩ := Nat.exists_eq_add_of_le hij
  have hod : Odd (3 ^ i * A) := ((by decide : Odd (3 : ℕ)).pow).mul hA
  obtain ⟨e, r, t, h⟩ := DenseAffineMerger.denseAffineMerger (3 ^ i * A) a b g hod (Or.inr hb)
  refine ⟨e, r, t, fun n => ?_⟩
  have scale : 3 ^ g * (3 ^ i * A) = 3 ^ (i + g) * A := by rw [pow_add]; ring
  simpa only [scale] using (h n).2.2

/-- Every dyadic refinement of a positive ray with odd reduced stride and
ternary-unit offset contains a deeper ray of equal-clock ordinary mergers. -/
theorem dense (d A b : ℕ) (hA : Odd A) (hb : 0 < b) (hu : ¬3 ∣ b) :
    ∃ e r t : ℕ, ∀ n : ℕ,
      let B := 2 ^ d * A * (2 ^ e * n + r) + b
      (shortcutStep^[t]) B = (shortcutStep^[t]) (9 * B - 1) := by
  let i := shortcutOddCount d b
  let j := shortcutOddCount d (9 * b - 1)
  let a := (shortcutStep^[d]) b
  let c := (shortcutStep^[d]) (9 * b - 1)
  have ha : ¬3 ∣ a := unit_iterate hu d
  have hc : ¬3 ∣ c := by
    apply unit_iterate _ d
    rw [Nat.dvd_iff_mod_eq_zero]
    omega
  have lower (m : ℕ) : (shortcutStep^[d]) (2 ^ d * A * m + b) = 3 ^ i * A * m + a := by
    rw [Nat.mul_assoc, Nat.add_comm, shortcutIterate_add_pow, shortcutSlope_eq_three_pow]
    dsimp [i, a]
    ring
  have upper (m : ℕ) : (shortcutStep^[d]) (9 * (2 ^ d * A * m + b) - 1) =
      3 ^ (j + 2) * A * m + c := by
    have eqn : 9 * (2 ^ d * A * m + b) - 1 = (9 * b - 1) + 2 ^ d * (9 * A * m) := by
      rw [show 9 * (2 ^ d * A * m + b) = 2 ^ d * (9 * A * m) + 9 * b by ring]
      omega
    rw [eqn, shortcutIterate_add_pow, shortcutSlope_eq_three_pow, pow_add]
    dsimp [j, c]
    ring
  have hpair : ∃ e r t : ℕ, ∀ n : ℕ,
      let m := 2 ^ e * n + r
      (shortcutStep^[t]) (3 ^ i * A * m + a) =
        (shortcutStep^[t]) (3 ^ (j + 2) * A * m + c) := by
    by_cases h : i ≤ j + 2
    · exact ordered_merger A a c i (j + 2) hA h hc
    · obtain ⟨e, r, t, hr⟩ := ordered_merger A c a (j + 2) i hA (by omega) ha
      exact ⟨e, r, t, fun n => (hr n).symm⟩
  obtain ⟨e, r, t, h⟩ := hpair
  refine ⟨e, r, t + d, fun n => ?_⟩
  dsimp
  rw [iterate_add_apply, iterate_add_apply, lower, upper]
  exact h n

end CollatzConjecture.ThreeRowDenseMergers
