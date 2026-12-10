import Collatz.Ledger.MixedResiduesMore
import Mathlib.Data.Nat.Factorization.Basic

namespace CollatzConjecture.FloorSlopeAlignment

open Function

private theorem peel_twos (d A M u : ℕ) (hA : A % 2 = 1) (h : A * u = 2 ^ d * M) :
    A * (shortcutStep^[d]) u = M := by
  induction d generalizing u with
  | zero => simpa using h
  | succ d ih =>
    have hright : 2 ^ (d + 1) * M = 2 * (2 ^ d * M) := by rw [pow_succ]; ring
    rw [hright] at h
    have he : u % 2 = 0 := by
      have hm := congrArg (· % 2) h
      simpa only [Nat.mul_mod, hA, Nat.one_mul, Nat.mod_mod, Nat.zero_mod,
        Nat.zero_mul, Nat.mod_self] using hm
    have step : shortcutStep u = u / 2 := by simp [shortcutStep, Nat.even_iff, he]
    rw [iterate_succ_apply, step]
    apply ih
    have hu : u = 2 * (u / 2) := by omega
    calc
      A * (u / 2) = (A * u) / 2 := by
        nth_rewrite 2 [hu]
        rw [show A * (2 * (u / 2)) = 2 * (A * (u / 2)) by ring]
        omega
      _ = _ := by rw [h]; omega

/-- For a positive offset, one uniform shortcut clock changes a rational slope
with odd numerator `3^g` into slope one on its entire compatible ray. -/
theorem align (g p : ℕ) (hp : 0 < p) :
    ∃ k b : ℕ, g ≤ k ∧ 0 < b ∧ ∀ u v : ℕ,
      3 ^ g * u = 2 ^ k * v + p → (shortcutStep^[k]) u = v + b := by
  induction g generalizing p with
  | zero =>
    refine ⟨0, p, by omega, hp, ?_⟩
    intro u v h
    simpa using h
  | succ g ih =>
    obtain ⟨d, m, hm, hfac⟩ := Nat.exists_eq_two_pow_mul_odd hp.ne'
    have hm1 : m % 2 = 1 := Nat.odd_iff.mp hm
    have hthree : (3 : ℕ) ^ g % 2 = 1 := by simp [Nat.pow_mod]
    let p' := (m + 3 ^ g) / 2
    have htwop : 2 * p' = m + 3 ^ g := by dsimp [p']; omega
    have hsump : 0 < m + 3 ^ g := by positivity
    have hp' : 0 < p' := Nat.pos_of_ne_zero (fun hz => by
      rw [hz, Nat.mul_zero] at htwop
      exact (Nat.ne_of_gt hsump) htwop.symm)
    obtain ⟨k, b, hk, hb, hrest⟩ := ih p' hp'
    refine ⟨d + 1 + k, b, by omega, hb, ?_⟩
    intro u v h
    have hfactored : 3 ^ (g + 1) * u = 2 ^ d * (2 ^ (k + 1) * v + m) := by
      rw [h, hfac, show d + 1 + k = d + (k + 1) by omega, pow_add]
      ring
    let y := (shortcutStep^[d]) u
    have hy : 3 ^ (g + 1) * y = 2 ^ (k + 1) * v + m :=
      peel_twos d _ _ u (by simp [Nat.pow_mod]) hfactored
    have hyodd : ¬ Even y := by
      rw [Nat.even_iff]
      intro hye
      have heq := congrArg (· % 2) hy
      have hpower : (2 : ℕ) ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ, Nat.mul_comm]
      rw [hpower] at heq
      simp only [Nat.mul_mod, Nat.pow_mod, hye, Nat.mul_zero, Nat.zero_mod,
        Nat.add_mod, Nat.mod_mod, Nat.mod_self, Nat.zero_mul, Nat.zero_add, hm1,
        Nat.one_mod] at heq
      omega
    have hs : 2 * shortcutStep y = 3 * y + 1 := by
      rw [shortcutStep, ite_eq_right hyodd]
      rw [Nat.even_iff] at hyodd
      omega
    have hnext : 3 ^ g * shortcutStep y = 2 ^ k * v + p' := by
      have hh : 2 * (3 ^ g * shortcutStep y) = 2 * (2 ^ k * v + p') := by
        calc
          _ = 3 ^ g * (2 * shortcutStep y) := by ring
          _ = 3 ^ (g + 1) * y + 3 ^ g := by rw [hs, pow_succ]; ring
          _ = _ := by rw [hy, pow_succ, Nat.mul_add, htwop]; ring
      omega
    rw [Nat.add_comm (d + 1) k, iterate_add_apply, iterate_succ_apply']
    exact hrest (shortcutStep y) v hnext

end CollatzConjecture.FloorSlopeAlignment
