import Mathlib

namespace CollatzConjecture.DfsKInvariant

/-- Integer invariant behind the `prune_v` DFS prune: either the dead
state `k = -1` with `D = 0`, or `0 ≤ k` with `D < 2 ^ k`.
Eps-dead nodes are excluded on the paper side; no floating point or
epsilon appears in this statement. -/
def Inv (D k : ℤ) : Prop :=
  (k = -1 ∧ D = 0) ∨ (0 ≤ k ∧ D < (2 : ℤ) ^ k.toNat)

/-- Transition `a = 1`: `D' = 3 * D`, `k' = if k = -1 then -1 else k + 2`
preserves the invariant. -/
theorem inv_one {D k : ℤ} (h : Inv D k) :
    Inv (3 * D) (if k = -1 then -1 else k + 2) := by
  rcases h with ⟨hk, hD⟩ | ⟨hk, hD⟩
  · left
    simp [hk, hD]
  · right
    have hk' : k ≠ -1 := by omega
    have hpos : (0 : ℤ) < (2 : ℤ) ^ k.toNat := by positivity
    refine ⟨by simp [hk']; omega, ?_⟩
    rw [if_neg hk']
    have h4 : (2 : ℤ) ^ (k + 2).toNat = 4 * (2 : ℤ) ^ k.toNat := by
      have : (k + 2).toNat = k.toNat + 2 := by omega
      rw [this, pow_add]
      ring
    rw [h4]
    linarith

/-- Transition `a = 0`, `k > t`: `D' = D - 2 ^ t`, `k' = k`
preserves the invariant. -/
theorem inv_zero_gt {D k : ℤ} {t : ℕ} (h : Inv D k) (hkt : (t : ℤ) < k) :
    Inv (D - (2 : ℤ) ^ t) k := by
  rcases h with ⟨hk, hD⟩ | ⟨hk, hD⟩
  · omega
  · right
    have hpos : (0 : ℤ) < (2 : ℤ) ^ t := by positivity
    exact ⟨hk, by linarith⟩

/-- Transition `a = 0`, `k = t`: `D' = D - 2 ^ t ≤ 0`, and in fact
`D' = 0 ∨ D' ≤ -1` (here the second alternative always holds, since
`D < 2 ^ t` strictly). -/
theorem zero_eq {D k : ℤ} {t : ℕ} (h : Inv D k) (hkt : k = t) :
    D - (2 : ℤ) ^ t ≤ 0 ∧ (D - (2 : ℤ) ^ t = 0 ∨ D - (2 : ℤ) ^ t ≤ -1) := by
  rcases h with ⟨hk, hD⟩ | ⟨hk, hD⟩
  · have hpos : (0 : ℤ) < (2 : ℤ) ^ t := by positivity
    omega
  · have h2 : (2 : ℤ) ^ k.toNat = (2 : ℤ) ^ t := by rw [hkt]; simp
    omega

/-- Transition `a = 0`, `k < t` or `k = -1`: `D - 2 ^ t < 0`, so the
branch is dead. -/
theorem zero_lt {D k : ℤ} {t : ℕ} (h : Inv D k) (hkt : k < t ∨ k = -1) :
    D - (2 : ℤ) ^ t < 0 := by
  rcases h with ⟨hk, hD⟩ | ⟨hk, hD⟩
  · have hpos : (0 : ℤ) < (2 : ℤ) ^ t := by positivity
    omega
  · rcases hkt with hlt | hk1
    · have hktn : k.toNat < t := by omega
      have hmono : (2 : ℤ) ^ k.toNat < (2 : ℤ) ^ t :=
        pow_lt_pow_right₀ (by norm_num) hktn
      omega
    · omega

end CollatzConjecture.DfsKInvariant
