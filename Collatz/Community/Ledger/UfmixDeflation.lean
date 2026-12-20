import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

namespace UfmixDeflation

/-- Abstract UF-mix interface: deflation energy `D83` is `o(Ns)`
exactly when the UF-mix predicate holds (concrete equivalence is an
unproved input), and constant-factor decay iterates. -/
theorem certificate {UFmix : Prop} {D83 Ns : ℕ → ℚ}
    (hiff : UFmix ↔ ∀ eps : ℚ, 0 < eps →
      ∃ N0 : ℕ, ∀ s ≥ N0, D83 s ≤ eps * Ns s)
    (h : UFmix) :
    ∀ eps : ℚ, 0 < eps →
      ∃ N0 : ℕ, ∀ s ≥ N0, D83 s ≤ eps * Ns s :=
  hiff.mp h

theorem decay_iter {E : ℕ → ℚ} {rho : ℚ} (hrho : 0 ≤ rho)
    (hstep : ∀ n, E (n + 1) ≤ rho * E n) (hE : ∀ n, 0 ≤ E n) :
    ∀ n, E n ≤ rho ^ n * E 0 := by
  intro n
  induction n with
  | zero => simp
  | succ k ih =>
    calc E (k + 1) ≤ rho * E k := hstep k
      _ ≤ rho * (rho ^ k * E 0) :=
          mul_le_mul_of_nonneg_left ih hrho
      _ = rho ^ (k + 1) * E 0 := by ring

theorem sanity : (1 : ℚ) / 2 < 1 := by norm_num

end UfmixDeflation
