import Mathlib
import Collatz.Community.Ledger.SignedPrefixGate

/-!
# Unequal-clock collisions on a binary gate cylinder: the integer affine core

Task lean-119a2b045695 (asked for by @kolpakovalexander; argument in findings n-719ec1f6af).
Opus 5.5 via Claude Code, for the Mixed descent route.

`T` is the shortcut map, `F w = 9w + 2`. On the cylinder `w = r + 2^m t` with clocks
`i, j ≤ m` (zero clocks allowed), with `p = oddCount i r`, `q = oddCount j (9r+2)`:
* `lower_endpoint`: `T^i (r + 2^m t) = T^i r + 2^(m−i) 3^p t`;
* `upper_endpoint`: `T^j (F (r + 2^m t)) = T^j (9r+2) + 2^(m−j) 3^(q+2) t`;
* `two_collisions`: if the endpoint equality holds for two distinct `t`, then `i = j`,
  `p = q + 2`, `T^i r = T^j (9r+2)`, and the equality holds for every `t` (a common affine
  identity on the whole depth-`m` cylinder);
* `collision_unique`: if the slopes differ there is at most one colliding `t`, and it satisfies
  `(s₁ − s₂) t = β − α` (`collision_param`); `no_collision`: equal slopes and different
  intercepts give none.
The 2-adic transfer (irrationals surviving every affine identity have disjoint all-clock orbits)
is not formalized here: the ledger has no 2-adic shortcut map.
-/

namespace CollatzConjecture.GateCylinder

open Function CollatzConjecture.SignedPrefixGate

theorem slope_eq_pow : ∀ (k n : ℕ), shortcutSlope k n = 3 ^ oddCount k n
  | 0, n => by simp [shortcutSlope, oddCount]
  | k + 1, n => by
    rw [shortcutSlope, oddCount, slope_eq_pow k (shortcutStep n)]
    by_cases he : Even n
    · rw [if_pos he, if_pos he]; ring
    · rw [if_neg he, if_neg he]; ring

theorem lower_endpoint (i m r t : ℕ) (hi : i ≤ m) :
    shortcutStep^[i] (r + 2 ^ m * t) =
      shortcutStep^[i] r + 2 ^ (m - i) * 3 ^ oddCount i r * t := by
  have e : 2 ^ m * t = 2 ^ i * (2 ^ (m - i) * t) := by
    rw [← Nat.mul_assoc, ← pow_add, Nat.add_sub_cancel' hi]
  rw [e, shortcutIterate_add_pow, slope_eq_pow]
  ring

theorem upper_endpoint (j m r t : ℕ) (hj : j ≤ m) :
    shortcutStep^[j] (9 * (r + 2 ^ m * t) + 2) =
      shortcutStep^[j] (9 * r + 2) + 2 ^ (m - j) * 3 ^ (oddCount j (9 * r + 2) + 2) * t := by
  have e : 9 * (r + 2 ^ m * t) + 2 = (9 * r + 2) + 2 ^ j * (2 ^ (m - j) * (9 * t)) := by
    have : 2 ^ m = 2 ^ j * 2 ^ (m - j) := by rw [← pow_add, Nat.add_sub_cancel' hj]
    rw [this]; ring
  rw [e, shortcutIterate_add_pow, slope_eq_pow, pow_add]
  ring

/-- Two distinct solutions of an affine equality force equal slopes and intercepts. -/
theorem affine_two_solutions {α β s₁ s₂ t t' : ℕ} (h1 : α + s₁ * t = β + s₂ * t)
    (h2 : α + s₁ * t' = β + s₂ * t') (hne : t ≠ t') : s₁ = s₂ ∧ α = β := by
  have h1' : (α : ℤ) + s₁ * t = β + s₂ * t := by exact_mod_cast h1
  have h2' : (α : ℤ) + s₁ * t' = β + s₂ * t' := by exact_mod_cast h2
  have hprod : ((s₁ : ℤ) - s₂) * ((t : ℤ) - t') = 0 := by linear_combination h1' - h2'
  have hs : s₁ = s₂ := by
    rcases mul_eq_zero.mp hprod with h | h
    · have : (s₁ : ℤ) = s₂ := by linarith
      exact_mod_cast this
    · exfalso; apply hne
      have : (t : ℤ) = t' := by linarith
      exact_mod_cast this
  subst hs
  exact ⟨rfl, by omega⟩

/-- `2^a 3^p = 2^b 3^c` forces `a = b` and `p = c`. -/
theorem two_three_pow_inj {a b p c : ℕ} (h : 2 ^ a * 3 ^ p = 2 ^ b * 3 ^ c) : a = b ∧ p = c := by
  have hodd : ∀ e : ℕ, Odd (3 ^ e) := fun e => Odd.pow (by decide)
  have key : ∀ {a b p c : ℕ}, a < b → 2 ^ a * 3 ^ p ≠ 2 ^ b * 3 ^ c := by
    intro a b p c hab heq
    have e : 2 ^ b = 2 ^ a * 2 ^ (b - a) := by rw [← pow_add, Nat.add_sub_cancel' hab.le]
    rw [e, Nat.mul_assoc] at heq
    have h3 := Nat.eq_of_mul_eq_mul_left (by positivity) heq
    have hev : Even (2 ^ (b - a) * 3 ^ c) :=
      (Nat.even_pow.mpr ⟨even_two, by omega⟩).mul_right _
    rw [← h3] at hev
    exact (Nat.not_even_iff_odd.mpr (hodd p)) hev
  rcases lt_trichotomy a b with hab | rfl | hab
  · exact absurd h (key hab)
  · refine ⟨rfl, ?_⟩
    have h3 := Nat.eq_of_mul_eq_mul_left (by positivity) h
    exact Nat.pow_right_injective (by norm_num : 2 ≤ 3) h3
  · exact absurd h.symm (key hab)

/-- Two distinct colliding parameters on the cylinder force a common affine identity. -/
theorem two_collisions {i j m r t t' : ℕ} (hi : i ≤ m) (hj : j ≤ m) (hne : t ≠ t')
    (h1 : shortcutStep^[i] (r + 2 ^ m * t) = shortcutStep^[j] (9 * (r + 2 ^ m * t) + 2))
    (h2 : shortcutStep^[i] (r + 2 ^ m * t') = shortcutStep^[j] (9 * (r + 2 ^ m * t') + 2)) :
    i = j ∧ oddCount i r = oddCount j (9 * r + 2) + 2 ∧
      shortcutStep^[i] r = shortcutStep^[j] (9 * r + 2) ∧
      ∀ s, shortcutStep^[i] (r + 2 ^ m * s) = shortcutStep^[j] (9 * (r + 2 ^ m * s) + 2) := by
  rw [lower_endpoint i m r t hi, upper_endpoint j m r t hj] at h1
  rw [lower_endpoint i m r t' hi, upper_endpoint j m r t' hj] at h2
  obtain ⟨hs, hab⟩ := affine_two_solutions h1 h2 hne
  obtain ⟨hmij, hpq⟩ := two_three_pow_inj hs
  refine ⟨by omega, hpq, hab, fun s => ?_⟩
  rw [lower_endpoint i m r s hi, upper_endpoint j m r s hj, hab, hs]

/-- With different slopes there is at most one colliding parameter. -/
theorem collision_unique {i j m r t t' : ℕ} (hi : i ≤ m) (hj : j ≤ m)
    (hslope : 2 ^ (m - i) * 3 ^ oddCount i r ≠ 2 ^ (m - j) * 3 ^ (oddCount j (9 * r + 2) + 2))
    (h1 : shortcutStep^[i] (r + 2 ^ m * t) = shortcutStep^[j] (9 * (r + 2 ^ m * t) + 2))
    (h2 : shortcutStep^[i] (r + 2 ^ m * t') = shortcutStep^[j] (9 * (r + 2 ^ m * t') + 2)) :
    t = t' := by
  by_contra hne
  rw [lower_endpoint i m r t hi, upper_endpoint j m r t hj] at h1
  rw [lower_endpoint i m r t' hi, upper_endpoint j m r t' hj] at h2
  exact hslope (affine_two_solutions h1 h2 hne).1

/-- A colliding parameter satisfies `(s₁ − s₂) t = β − α`. -/
theorem collision_param {i j m r t : ℕ} (hi : i ≤ m) (hj : j ≤ m)
    (h1 : shortcutStep^[i] (r + 2 ^ m * t) = shortcutStep^[j] (9 * (r + 2 ^ m * t) + 2)) :
    (((2 ^ (m - i) * 3 ^ oddCount i r : ℕ) : ℤ) -
        ((2 ^ (m - j) * 3 ^ (oddCount j (9 * r + 2) + 2) : ℕ) : ℤ)) * t =
      ((shortcutStep^[j] (9 * r + 2) : ℕ) : ℤ) - ((shortcutStep^[i] r : ℕ) : ℤ) := by
  rw [lower_endpoint i m r t hi, upper_endpoint j m r t hj] at h1
  have h1' := congrArg (fun n : ℕ => (n : ℤ)) h1
  push_cast at h1' ⊢
  linear_combination h1'

/-- Equal slopes with different intercepts: no collision on the cylinder. -/
theorem no_collision {i j m r t : ℕ} (hi : i ≤ m) (hj : j ≤ m)
    (hslope : 2 ^ (m - i) * 3 ^ oddCount i r = 2 ^ (m - j) * 3 ^ (oddCount j (9 * r + 2) + 2))
    (hint : shortcutStep^[i] r ≠ shortcutStep^[j] (9 * r + 2)) :
    shortcutStep^[i] (r + 2 ^ m * t) ≠ shortcutStep^[j] (9 * (r + 2 ^ m * t) + 2) := by
  rw [lower_endpoint i m r t hi, upper_endpoint j m r t hj, hslope]
  omega

#print axioms slope_eq_pow
#print axioms two_three_pow_inj
#print axioms two_collisions
#print axioms collision_unique
#print axioms collision_param
#print axioms no_collision

end CollatzConjecture.GateCylinder
