import Mathlib
import Collatz.Community.Ledger.ViolatorCollision

/-!
# Pair-reduced short-word collision bound (n-3175b0535c + n-a9bd8a5d1a §5D)

Combines the exact pair reduction of `n-3175b0535c` (at most two inputs `n` in `[2^k, 2^(k+1))`
map to the same reduced pair `(r, 9r+2)`, and both copies share the exact same `B`-restart value)
with `ViolatorCollision.violators_collision`.

Main results:
1. `exponent_gap_le_one` and `preimage_octave_card_le_two`: for any `k, y : ℕ` and any finite set
   `A` of exponents `a` such that each `a ∈ A` yields a natural number `n_a ∈ [2^k, 2^(k+1))`
   with `3^a * (n_a + 1) = 2^a * y`, we have `A.card ≤ 2`.
2. `sum_sq_fiber_cap`: projecting a finite set `P` of `(row, block)` pairs along a map
   `π : ι → κ` whose fibers in `P` have size at most `c` multiplies the collision sum
   `∑_b N(b)^2` by at most `c^2` when the residue depends only on `(π i, j)`.
3. `violators_collision_pair_reduced`: specializing to `c = 2` and composing with
   `ViolatorCollision.violators_collision` gives
   `(|V| * d)^2 ≤ 6400 * |heavy ℓ| * ∑_b N_red(b)^2`,
   where `N_red(b)` counts distinct `(reduced pair, block)` pairs in `P_red`.
4. `collision_lower_of_heavy_rows`: exact fifth-power lower bound from
   `ViolatorCollision.violators_collision` and `ShortWordCollision.heavy_card`:
   `108^ℓ * (|V| * d)^10 ≤ 1600^5 * 3125^ℓ * (∑_b N(b)^2)^5`.
-/

namespace CollatzConjecture.PairReducedCollision

open Finset CollatzConjecture.SignedPrefixGate

/-- Two exponents differing by at least `2` cannot both place `2^a * y / 3^a - 1` in the same
octave `[2^k, 2^(k+1))`. -/
theorem exponent_gap_le_one {k y a₁ a₂ n₁ n₂ : ℕ}
    (h₁_lo : 2 ^ k ≤ n₁) (h₁_hi : n₁ < 2 ^ (k + 1))
    (h₂_lo : 2 ^ k ≤ n₂) (h₂_hi : n₂ < 2 ^ (k + 1))
    (e₁ : 3 ^ a₁ * (n₁ + 1) = 2 ^ a₁ * y)
    (e₂ : 3 ^ a₂ * (n₂ + 1) = 2 ^ a₂ * y) :
    a₂ ≤ a₁ + 1 := by
  by_contra h
  set d := a₂ - a₁
  have hd : 2 ≤ d := by omega
  have ha₂ : a₁ + d = a₂ := by omega
  have hrel : 3 ^ d * (n₂ + 1) = 2 ^ d * (n₁ + 1) := by
    have hmul : 3 ^ a₁ * (3 ^ d * (n₂ + 1)) = 3 ^ a₁ * (2 ^ d * (n₁ + 1)) := by
      calc 3 ^ a₁ * (3 ^ d * (n₂ + 1))
          = 3 ^ (a₁ + d) * (n₂ + 1) := by rw [pow_add]; ring
        _ = 2 ^ (a₁ + d) * y := by rw [ha₂, e₂]
        _ = 2 ^ d * (2 ^ a₁ * y) := by rw [pow_add]; ring
        _ = 2 ^ d * (3 ^ a₁ * (n₁ + 1)) := by rw [e₁]
        _ = 3 ^ a₁ * (2 ^ d * (n₁ + 1)) := by ring
    exact Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 3 ^ a₁) hmul
  have hpow : 9 * 2 ^ d ≤ 4 * 3 ^ d := by
    have hle : 2 ^ (d - 2) ≤ 3 ^ (d - 2) := Nat.pow_le_pow_left (by norm_num) _
    have e2' : 2 ^ d = 2 ^ (d - 2) * 4 := by
      rw [show d = (d - 2) + 2 by omega, pow_add]; norm_num
    have e3' : 3 ^ d = 3 ^ (d - 2) * 9 := by
      rw [show d = (d - 2) + 2 by omega, pow_add]; norm_num
    rw [e2', e3']
    nlinarith
  have h94 : 9 * (n₂ + 1) ≤ 4 * (n₁ + 1) := by
    refine Nat.le_of_mul_le_mul_left ?_ (by positivity : 0 < 2 ^ d)
    calc 2 ^ d * (9 * (n₂ + 1))
        = (9 * 2 ^ d) * (n₂ + 1) := by ring
      _ ≤ (4 * 3 ^ d) * (n₂ + 1) := Nat.mul_le_mul_right _ hpow
      _ = 4 * (3 ^ d * (n₂ + 1)) := by ring
      _ = 4 * (2 ^ d * (n₁ + 1)) := by rw [hrel]
      _ = 2 ^ d * (4 * (n₁ + 1)) := by ring
  have hk : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ]; ring
  omega

/-- At most two exponents `a` place `2^a * y / 3^a - 1` in `[2^k, 2^(k+1))`. -/
theorem preimage_octave_card_le_two {k y : ℕ} (A : Finset ℕ)
    (hA : ∀ a ∈ A, ∃ n, 2 ^ k ≤ n ∧ n < 2 ^ (k + 1) ∧ 3 ^ a * (n + 1) = 2 ^ a * y) :
    A.card ≤ 2 := by
  by_cases hne : A.Nonempty
  · set m := A.min' hne
    have hsub : A ⊆ {m, m + 1} := by
      intro a ha
      have hm_le : m ≤ a := Finset.min'_le A a ha
      obtain ⟨n₁, h₁l, h₁h, e₁⟩ := hA m (Finset.min'_mem A hne)
      obtain ⟨n₂, h₂l, h₂h, e₂⟩ := hA a ha
      have hle : a ≤ m + 1 := exponent_gap_le_one h₁l h₁h h₂l h₂h e₁ e₂
      simp only [Finset.mem_insert, Finset.mem_singleton]
      omega
    calc A.card ≤ ({m, m + 1} : Finset ℕ).card := Finset.card_le_card hsub
      _ ≤ 2 := Finset.card_le_two
  · simp [Finset.not_nonempty_iff_eq_empty.mp hne]

/-- If a projection `π : ι → κ` has fibers of size at most `c` over `P` and the residue map
depends only on `(π i, j)`, then the collision sum drops by at most `c^2`. -/
theorem sum_sq_fiber_cap {ι κ : Type*} [DecidableEq ι] [DecidableEq κ] {ℓ c : ℕ}
    (P : Finset (ι × ℕ)) (π : ι → κ) (y : ι → ℕ → ℕ) (yRed : κ → ℕ → ℕ)
    (hres : ∀ p ∈ P, y p.1 p.2 % 2 ^ ℓ = yRed (π p.1) p.2 % 2 ^ ℓ)
    (hcap : ∀ q ∈ P.image (fun p => (π p.1, p.2)),
      (P.filter (fun p => (π p.1, p.2) = q)).card ≤ c) :
    ∑ b ∈ range (2 ^ ℓ), (P.filter (fun p => y p.1 p.2 % 2 ^ ℓ = b)).card ^ 2 ≤
      c ^ 2 * ∑ b ∈ range (2 ^ ℓ),
        ((P.image (fun p => (π p.1, p.2))).filter (fun q => yRed q.1 q.2 % 2 ^ ℓ = b)).card ^ 2 := by
  set PR := P.image (fun p => (π p.1, p.2))
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun b _ => ?_
  have hcard :
      (P.filter (fun p => y p.1 p.2 % 2 ^ ℓ = b)).card ≤
        c * (PR.filter (fun q => yRed q.1 q.2 % 2 ^ ℓ = b)).card := by
    have hmap : ∀ p ∈ P.filter (fun p => y p.1 p.2 % 2 ^ ℓ = b),
        (π p.1, p.2) ∈ PR.filter (fun q => yRed q.1 q.2 % 2 ^ ℓ = b) := by
      intro p hp
      obtain ⟨hpP, hpb⟩ := Finset.mem_filter.mp hp
      refine Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ hpP, ?_⟩
      rw [← hres p hpP, hpb]
    rw [Finset.card_eq_sum_card_fiberwise hmap]
    calc ∑ q ∈ PR.filter (fun q => yRed q.1 q.2 % 2 ^ ℓ = b),
          ((P.filter (fun p => y p.1 p.2 % 2 ^ ℓ = b)).filter (fun p => (π p.1, p.2) = q)).card
        ≤ ∑ q ∈ PR.filter (fun q => yRed q.1 q.2 % 2 ^ ℓ = b),
          (P.filter (fun p => (π p.1, p.2) = q)).card :=
          Finset.sum_le_sum fun q _ =>
            Finset.card_le_card (Finset.filter_subset_filter _ (Finset.filter_subset _ _))
      _ ≤ ∑ _q ∈ PR.filter (fun q => yRed q.1 q.2 % 2 ^ ℓ = b), c :=
          Finset.sum_le_sum fun q hq => hcap q (Finset.mem_filter.mp hq).1
      _ = c * (PR.filter (fun q => yRed q.1 q.2 % 2 ^ ℓ = b)).card := by
          rw [Finset.sum_const, smul_eq_mul, mul_comm]
  calc (P.filter (fun p => y p.1 p.2 % 2 ^ ℓ = b)).card ^ 2
      ≤ (c * (PR.filter (fun q => yRed q.1 q.2 % 2 ^ ℓ = b)).card) ^ 2 :=
        Nat.pow_le_pow_left hcard 2
    _ = c ^ 2 * (PR.filter (fun q => yRed q.1 q.2 % 2 ^ ℓ = b)).card ^ 2 := by ring

/-- Pair-reduced version of `ViolatorCollision.violators_collision` (factor `4` from `c = 2`,
giving constant `6400 = 1600 * 4`). -/
theorem violators_collision_pair_reduced {ι κ : Type*} [DecidableEq ι] [DecidableEq κ]
    {ℓ d ρ : ℕ} (hℓ : 0 < ℓ)
    (V : Finset ι) (P : Finset (ι × ℕ)) (π : ι → κ) (r : ι → ℕ) (rRed : κ → ℕ)
    (hP : V ×ˢ range d ⊆ P)
    (hr_eq : ∀ p ∈ P, r p.1 = rRed (π p.1))
    (hcap : ∀ q ∈ P.image (fun p => (π p.1, p.2)),
      (P.filter (fun p => (π p.1, p.2) = q)).card ≤ 2)
    (hr : ∀ i ∈ V, r i ≤ 2 ^ ρ)
    (h16 : ∀ i ∈ V, ∀ t < d * ℓ, 16 ≤ shortcutStep^[t] (r i))
    (h1 : ∀ i ∈ V, 1 ≤ shortcutStep^[d * ℓ] (r i))
    (hL : 619 * ρ ≤ 9 * (d * ℓ)) :
    (V.card * d) ^ 2 ≤ 6400 * ((ShortWordCollision.heavy ℓ).card *
      ∑ b ∈ range (2 ^ ℓ),
        ((P.image (fun p => (π p.1, p.2))).filter
          (fun q => shortcutStep^[ℓ * q.2] (rRed q.1) % 2 ^ ℓ = b)).card ^ 2) := by
  have h1' := ViolatorCollision.violators_collision hℓ V P r hP hr h16 h1 hL
  have h2' := sum_sq_fiber_cap (ℓ := ℓ) (c := 2) P π
    (fun i j => shortcutStep^[ℓ * j] (r i))
    (fun k j => shortcutStep^[ℓ * j] (rRed k))
    (fun p hp => by rw [hr_eq p hp]) hcap
  calc (V.card * d) ^ 2
      ≤ 1600 * ((ShortWordCollision.heavy ℓ).card *
          ∑ b ∈ range (2 ^ ℓ),
            (P.filter (fun p => shortcutStep^[ℓ * p.2] (r p.1) % 2 ^ ℓ = b)).card ^ 2) := h1'
    _ ≤ 1600 * ((ShortWordCollision.heavy ℓ).card *
          (2 ^ 2 * ∑ b ∈ range (2 ^ ℓ),
            ((P.image (fun p => (π p.1, p.2))).filter
              (fun q => shortcutStep^[ℓ * q.2] (rRed q.1) % 2 ^ ℓ = b)).card ^ 2)) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h2')
    _ = 6400 * ((ShortWordCollision.heavy ℓ).card *
          ∑ b ∈ range (2 ^ ℓ),
            ((P.image (fun p => (π p.1, p.2))).filter
              (fun q => shortcutStep^[ℓ * q.2] (rRed q.1) % 2 ^ ℓ = b)).card ^ 2) := by ring

/-- Exact fifth-power collision lower bound from `ViolatorCollision.violators_collision` and
`ShortWordCollision.heavy_card` (`108^ℓ * |heavy ℓ|^5 ≤ 3125^ℓ`). -/
theorem collision_lower_of_heavy_rows {ι : Type*} [DecidableEq ι] {ℓ d ρ : ℕ} (hℓ : 0 < ℓ)
    (V : Finset ι) (P : Finset (ι × ℕ)) (r : ι → ℕ)
    (hP : V ×ˢ range d ⊆ P)
    (hr : ∀ i ∈ V, r i ≤ 2 ^ ρ)
    (h16 : ∀ i ∈ V, ∀ t < d * ℓ, 16 ≤ shortcutStep^[t] (r i))
    (h1 : ∀ i ∈ V, 1 ≤ shortcutStep^[d * ℓ] (r i))
    (hL : 619 * ρ ≤ 9 * (d * ℓ)) :
    108 ^ ℓ * (V.card * d) ^ 10 ≤
      1600 ^ 5 * 3125 ^ ℓ *
        (∑ b ∈ range (2 ^ ℓ),
          (P.filter (fun p => shortcutStep^[ℓ * p.2] (r p.1) % 2 ^ ℓ = b)).card ^ 2) ^ 5 := by
  set S := ∑ b ∈ range (2 ^ ℓ),
    (P.filter (fun p => shortcutStep^[ℓ * p.2] (r p.1) % 2 ^ ℓ = b)).card ^ 2
  have hv := ViolatorCollision.violators_collision hℓ V P r hP hr h16 h1 hL
  have hh := ShortWordCollision.heavy_card ℓ
  have h5 := Nat.pow_le_pow_left hv 5
  calc 108 ^ ℓ * (V.card * d) ^ 10
      = 108 ^ ℓ * ((V.card * d) ^ 2) ^ 5 := by ring
    _ ≤ 108 ^ ℓ * (1600 * ((ShortWordCollision.heavy ℓ).card * S)) ^ 5 :=
        Nat.mul_le_mul_left _ h5
    _ = 1600 ^ 5 * (108 ^ ℓ * (ShortWordCollision.heavy ℓ).card ^ 5) * S ^ 5 := by ring
    _ ≤ 1600 ^ 5 * 3125 ^ ℓ * S ^ 5 :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hh)

end CollatzConjecture.PairReducedCollision
