import Mathlib

/-! Shield both-contact synchronization characterization
(note n-e8b8473f5b): if `x, xu` are units mod 3 and
`D = xu - 9 * 3^d * x = 0` in `ℚ`, then `xu = x` and `d = -2`;
conversely sync gives `D = 0`.  Also the unit-mod-3 invariant under
the shortcut map and the absorption lift identity. -/
namespace CollatzConjecture.SyncCharacterization

/-- Shortcut map preserves units mod 3. -/
theorem unit_mod_three_step {x : ℕ} (hx : ¬ 3 ∣ x) :
    ¬ 3 ∣ (if x % 2 = 0 then x / 2 else (3 * x + 1) / 2) := by
  by_cases h : x % 2 = 0 <;> simp [h] <;> omega

/-- Sync characterization: `xu = 9 * 3^d * x` in `ℚ` with `x, xu`
units mod 3 iff `xu = x ∧ d = -2`. -/
theorem sync_iff {x xu : ℤ} {d : ℤ}
    (hx : ¬ (3 : ℤ) ∣ x) (hxu : ¬ (3 : ℤ) ∣ xu) :
    ((xu : ℚ) = 9 * (3 : ℚ) ^ d * x) ↔ (xu = x ∧ d = -2) := by
  constructor
  · intro h
    have h' : (xu : ℚ) = (3 : ℚ) ^ (d + 2) * x := by
      rw [zpow_add₀ (by norm_num : (3 : ℚ) ≠ 0)]
      norm_num at h ⊢
      linarith [h]
    rcases lt_trichotomy (d + 2) 0 with he | he | he
    · -- d + 2 < 0: x = 3^(-(d+2)) * xu, so 3 ∣ x
      exfalso
      apply hx
      have hn : (0 : ℤ) < -(d + 2) := by omega
      have h3 : (3 : ℚ) ^ (-(d + 2)) * xu = x := by
        rw [h', ← mul_assoc, ← zpow_add₀ (by norm_num : (3 : ℚ) ≠ 0)]
        simp
      obtain ⟨n, hn'⟩ : ∃ n : ℕ, -(d + 2) = n + 1 := ⟨(-(d + 2)).toNat - 1, by omega⟩
      rw [hn'] at h3
      have hcast : ((3 ^ (n + 1) * xu : ℤ) : ℚ) = x := by
        push_cast
        have hcast2 : ((n : ℤ) + 1) = ((n + 1 : ℕ) : ℤ) := by push_cast; ring
        rw [hcast2, zpow_natCast] at h3
        exact h3
      have : x = 3 ^ (n + 1) * xu := by exact_mod_cast hcast.symm
      rw [this]
      exact ⟨3 ^ n * xu, by ring⟩
    · constructor
      · have : d = -2 := by omega
        subst this
        norm_num at h
        exact_mod_cast h
      · omega
    · exfalso
      apply hxu
      obtain ⟨n, hn'⟩ : ∃ n : ℕ, d + 2 = n + 1 := ⟨(d + 2).toNat - 1, by omega⟩
      rw [hn'] at h'
      have hcast : ((xu : ℤ) : ℚ) = ((3 ^ (n + 1) * x : ℤ) : ℚ) := by
        push_cast
        have hcast2 : ((n : ℤ) + 1) = ((n + 1 : ℕ) : ℤ) := by push_cast; ring
        rw [hcast2, zpow_natCast] at h'
        exact h'
      have : xu = 3 ^ (n + 1) * x := by exact_mod_cast hcast
      rw [this]
      exact ⟨3 ^ n * x, by ring⟩
  · rintro ⟨rfl, rfl⟩
    norm_num

/-- Absorption lift identity: at sync `orr = op - 2`, donor lifts
coincide: `6561 * 3^orr = 729 * 3^op` in `ℚ`. -/
theorem absorption_lift (op : ℤ) (b x : ℚ) :
    x + b * 6561 * (3 : ℚ) ^ (op - 2) = x + b * 729 * (3 : ℚ) ^ op := by
  rw [zpow_sub₀ (by norm_num : (3 : ℚ) ≠ 0)]
  norm_num
  ring

/-- Sync is a fixed point of the normalized G transition at `p = 1`:
`(3*0 - 1)/2 + 1/(18 * 3^(-2)) = 0`. -/
theorem sync_fixed_point :
    (3 * (0 : ℚ) - 1) / 2 + 1 / (18 * (3 : ℚ) ^ (-2 : ℤ)) = 0 := by
  norm_num

end CollatzConjecture.SyncCharacterization
