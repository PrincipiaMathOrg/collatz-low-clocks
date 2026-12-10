import Collatz.Ledger.MixedResiduesMore
import Mathlib.Data.Nat.Factorization.Basic

namespace CollatzConjecture.FloorSignedAlignment

open Function

private theorem three_pow_mod_two (g : ℕ) : (3 : ℤ)^g % 2 = 1 := by
  induction g with
  | zero => norm_num
  | succ g ih => rw [pow_succ, Int.mul_emod, ih]; norm_num

private theorem peel (d : ℕ) (A M : ℤ) (u : ℕ) (hA : A % 2 = 1)
    (h : A * (u : ℤ) = 2^d * M) :
    A * ((shortcutStep^[d] u : ℕ) : ℤ) = M := by
  induction d generalizing u with
  | zero => simpa using h
  | succ d ih =>
    rw [show (2 : ℤ)^(d+1) * M = 2 * (2^d * M) by rw [pow_succ]; ring] at h
    have he : u % 2 = 0 := by
      have hm := congrArg (fun x : ℤ => x % 2) h
      rw [Int.mul_emod, hA, one_mul, Int.emod_emod] at hm
      omega
    rw [iterate_succ_apply, show shortcutStep u = u / 2 by
      simp [shortcutStep, Nat.even_iff, he]]
    apply ih
    have hu : (u : ℤ) = 2 * ((u / 2 : ℕ) : ℤ) := by omega
    rw [hu, show A * (2 * ((u / 2 : ℕ) : ℤ)) =
      2 * (A * ((u / 2 : ℕ) : ℤ)) by ring] at h
    omega

private theorem signed_factor (p : ℤ) (hp : p ≠ 0) :
    ∃ (d : ℕ) (m : ℤ), m % 2 = 1 ∧ p = 2^d * m := by
  obtain ⟨d, m, hm, h⟩ := Nat.exists_eq_two_pow_mul_odd (Int.natAbs_ne_zero.mpr hp)
  have hm' : m % 2 = 1 := Nat.odd_iff.mp hm
  have h' : (p.natAbs : ℤ) = 2^d * (m : ℤ) := by exact_mod_cast h
  rcases Int.natAbs_eq p with e | e
  · exact ⟨d, m, by omega, e.trans h'⟩
  · exact ⟨d, -(m : ℤ), by omega, by rw [e, h', mul_neg]⟩

/-- A ternary-unit signed offset determines a finite shortcut prefix that
reduces the ternary slope to one. -/
theorem align (g : ℕ) (p : ℤ) (hp : 0 < g → ¬ (3 : ℤ) ∣ p) :
    ∃ k : ℕ, ∃ b : ℤ, g ≤ k ∧ ∀ u v : ℕ,
      (3 : ℤ)^g * (u : ℤ) = 2^k * (v : ℤ) + p →
      ((shortcutStep^[k] u : ℕ) : ℤ) = (v : ℤ) + b := by
  induction g generalizing p with
  | zero =>
    refine ⟨0, p, le_rfl, ?_⟩
    intro u v h
    simpa using h
  | succ g ih =>
    have hp3 := hp (Nat.succ_pos _)
    have hp0 : p ≠ 0 := by
      intro h
      exact hp3 (h ▸ dvd_zero 3)
    obtain ⟨d, m, hm, hfac⟩ := signed_factor p hp0
    let p' := (m + (3 : ℤ)^g) / 2
    have ht : 2 * p' = m + 3^g := by
      have := three_pow_mod_two g
      dsimp [p']
      omega
    have hp' (hg : 0 < g) : ¬ (3 : ℤ) ∣ p' := by
      intro hd
      have hg3 : (3 : ℤ) ∣ 3^g := dvd_pow_self _ hg.ne'
      have hm3 : (3 : ℤ) ∣ m := by
        rw [Int.dvd_iff_emod_eq_zero] at hg3 hd ⊢
        omega
      exact hp3 (hfac ▸ dvd_mul_of_dvd_right hm3 _)
    obtain ⟨k, b, hk, hrest⟩ := ih p' hp'
    refine ⟨d + 1 + k, b, by omega, ?_⟩
    intro u v h
    have hfac' : (3 : ℤ)^(g+1) * (u : ℤ) = 2^d * (2^(k+1)*(v : ℤ) + m) := by
      rw [h, hfac, show d + 1 + k = d + (k + 1) by omega, pow_add]
      ring
    let y := shortcutStep^[d] u
    have hy : (3 : ℤ)^(g+1) * (y : ℤ) = 2^(k+1)*(v : ℤ) + m :=
      peel d _ _ u (three_pow_mod_two _) hfac'
    have hym : y % 2 = 1 := by
      have he := congrArg (fun x : ℤ => x % 2) hy
      rw [Int.mul_emod, three_pow_mod_two, one_mul, Int.emod_emod,
        show (2 : ℤ)^(k+1) * (v : ℤ) = 2 * (2^k * (v : ℤ)) by rw [pow_succ]; ring] at he
      omega
    have hs : 2 * (shortcutStep y : ℤ) = 3 * (y : ℤ) + 1 := by
      simp only [shortcutStep, Nat.even_iff, hym, one_ne_zero, ite_false]
      omega
    have hnext : (3 : ℤ)^g * (shortcutStep y : ℤ) = 2^k * (v : ℤ) + p' := by
      have hh : 2 * (3^g * (shortcutStep y : ℤ)) = 2 * (2^k * (v : ℤ) + p') := by
        calc
          _ = 3^g * (2 * (shortcutStep y : ℤ)) := by ring
          _ = 3^(g+1) * (y : ℤ) + 3^g := by rw [hs, pow_succ]; ring
          _ = _ := by rw [hy, pow_succ, mul_add, ht]; ring
      omega
    rw [Nat.add_comm (d+1) k, iterate_add_apply, iterate_succ_apply']
    exact hrest (shortcutStep y) v hnext

end CollatzConjecture.FloorSignedAlignment

#print axioms CollatzConjecture.FloorSignedAlignment.align
