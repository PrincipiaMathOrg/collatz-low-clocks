import Mathlib

/-!
Potential classification chain algebra (abstract/finite only).

Source: note n-cac31d6494.  For an arbitrary real `c s a`, the D/H and A/J
nonincrease inequalities force equalities; the A-chain invariant
`L u t = (3u+1)/(3*2^t)` is invariant under the A-step `(u,t) -> (4u+1,t+2)`,
equality of `L` forces the exact relation `3u'+1 = (3u+1)*2^(t'-t)` and
(for odd `u,u'`) evenness of `t'-t`; and a globally bounded `c` is impossible.
The audited root criterion is deliberately not formalized.  R1/V is not proved.
-/

namespace PotentialChainAlgebra

variable {c : ℕ → ℕ → ℝ}

/-- D/H nonincrease forces the D/H equality. -/
theorem dh_eq
    (hD : ∀ s a, c (s + 1) (2 * a) ≤ 2 * c s a)
    (hH : ∀ s a, 1 ≤ s → Even a → 2 * c (s - 1) (a / 2) ≤ c s a)
    (s a : ℕ) : c (s + 1) (2 * a) = 2 * c s a := by
  have h1 := hD s a
  have h2 := hH (s + 1) (2 * a) (by omega) ⟨a, by ring⟩
  simp only [Nat.add_sub_cancel, Nat.mul_div_cancel_left _ (by norm_num : 0 < 2)] at h2
  linarith

/-- A/J nonincrease forces the A/J equality at odd `a`. -/
theorem aj_eq
    (hA : ∀ s a, Odd a → c (s + 2) (4 * a + 1) ≤ 4 * c s a - 1)
    (hJ : ∀ s a, 2 ≤ s → a % 8 = 5 → 4 * c (s - 2) ((a - 1) / 4) ≤ c s a + 1)
    (s a : ℕ) (ha : Odd a) : c (s + 2) (4 * a + 1) = 4 * c s a - 1 := by
  obtain ⟨k, hk⟩ := ha
  have h1 := hA s a ⟨k, hk⟩
  have hmod : (4 * a + 1) % 8 = 5 := by omega
  have h2 := hJ (s + 2) (4 * a + 1) (by omega) hmod
  have hdiv : (4 * a + 1 - 1) / 4 = a := by omega
  rw [hdiv] at h2
  simp only [Nat.add_sub_cancel] at h2
  linarith

/-- `E = c s a / 2^s` is invariant under the D/H doubling move. -/
theorem e_invariant
    (hD : ∀ s a, c (s + 1) (2 * a) ≤ 2 * c s a)
    (hH : ∀ s a, 1 ≤ s → Even a → 2 * c (s - 1) (a / 2) ≤ c s a)
    (s a : ℕ) :
    c (s + 1) (2 * a) / (2 : ℝ) ^ (s + 1) = c s a / (2 : ℝ) ^ s := by
  rw [dh_eq hD hH s a, pow_succ]
  field_simp

/-- Iterating the D/H equality. -/
theorem dh_iterate
    (hD : ∀ s a, c (s + 1) (2 * a) ≤ 2 * c s a)
    (hH : ∀ s a, 1 ≤ s → Even a → 2 * c (s - 1) (a / 2) ≤ c s a)
    (s a k : ℕ) : c (s + k) (2 ^ k * a) = (2 : ℝ) ^ k * c s a := by
  induction k with
  | zero => simp
  | succ k ih =>
      have hstep : s + (k + 1) = (s + k) + 1 := by ring
      have harg : 2 ^ (k + 1) * a = 2 * (2 ^ k * a) := by ring
      rw [hstep, harg, dh_eq hD hH (s + k) (2 ^ k * a), ih, pow_succ]
      ring

/-- The A-chain invariant `L u t = (3u+1)/(3*2^t)`. -/
noncomputable def L (u t : ℕ) : ℝ := (3 * u + 1) / (3 * (2 : ℝ) ^ t)

/-- `L` is invariant under the A-step `(u,t) -> (4u+1, t+2)`. -/
theorem l_invariant (u t : ℕ) : L (4 * u + 1) (t + 2) = L u t := by
  unfold L
  push_cast
  field_simp
  ring

/-- Equality of `L` at levels `t ≤ t'` forces the exact integer relation. -/
theorem l_eq_relation {u t u' t' : ℕ} (ht : t ≤ t') (h : L u t = L u' t') :
    3 * u' + 1 = (3 * u + 1) * 2 ^ (t' - t) := by
  unfold L at h
  have hpos1 : (3 : ℝ) * (2 : ℝ) ^ t ≠ 0 := by positivity
  have hpos2 : (3 : ℝ) * (2 : ℝ) ^ t' ≠ 0 := by positivity
  rw [div_eq_div_iff hpos1 hpos2] at h
  have hpow : (2 : ℝ) ^ t' = (2 : ℝ) ^ t * (2 : ℝ) ^ (t' - t) := by
    rw [← pow_add, Nat.add_sub_cancel' ht]
  rw [hpow] at h
  have hreal : ((3 * u' + 1 : ℕ) : ℝ) = ((3 * u + 1) * 2 ^ (t' - t) : ℕ) := by
    push_cast
    push_cast at h
    have h2t : (2 : ℝ) ^ t ≠ 0 := by positivity
    apply mul_left_cancel₀ h2t
    linarith [h]
  exact_mod_cast hreal

/-- For odd `u, u'`, equality of `L` forces `t' - t` even (mod-3 parity). -/
theorem l_eq_even {u t u' t' : ℕ} (hu : Odd u) (hu' : Odd u')
    (ht : t ≤ t') (h : L u t = L u' t') : Even (t' - t) := by
  have hrel := l_eq_relation ht h
  have hmod : (2 : ZMod 3) ^ (t' - t) = 1 := by
    have hcast : ((3 * u' + 1 : ℕ) : ZMod 3) =
        ((3 * u + 1) * 2 ^ (t' - t) : ℕ) := by exact_mod_cast congrArg (Nat.cast (R := ZMod 3)) hrel
    push_cast at hcast
    have h3 : (3 : ZMod 3) = 0 := by decide
    simp [h3] at hcast
    exact hcast.symm
  have hneg : (-1 : ZMod 3) ^ (t' - t) = 1 := by
    have : (2 : ZMod 3) = -1 := by decide
    rwa [this] at hmod
  by_contra hodd
  rw [Nat.not_even_iff_odd] at hodd
  obtain ⟨k, hk⟩ := hodd
  rw [hk, pow_succ, pow_mul] at hneg
  simp at hneg
  exact absurd hneg (by decide)

/-- A globally bounded `c` satisfying D/H and A is impossible:
    D/H iteration forces `c = 0`, contradicting the A equality. -/
theorem not_globally_bounded
    (hD : ∀ s a, c (s + 1) (2 * a) ≤ 2 * c s a)
    (hH : ∀ s a, 1 ≤ s → Even a → 2 * c (s - 1) (a / 2) ≤ c s a)
    (hA : ∀ s a, Odd a → c (s + 2) (4 * a + 1) ≤ 4 * c s a - 1)
    (hJ : ∀ s a, 2 ≤ s → a % 8 = 5 → 4 * c (s - 2) ((a - 1) / 4) ≤ c s a + 1)
    (B : ℝ) (hB : ∀ s a, |c s a| ≤ B) : False := by
  have hall : ∀ s a, c s a = 0 := by
    intro s a
    by_contra hne
    obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (B / |c s a|) (by norm_num : (1 : ℝ) < 2)
    have hiter := dh_iterate hD hH s a k
    have hbound := hB (s + k) (2 ^ k * a)
    rw [hiter, abs_mul, abs_pow] at hbound
    simp only [abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] at hbound
    have hpos : 0 < |c s a| := abs_pos.mpr hne
    have : B < (2 : ℝ) ^ k * |c s a| := by
      rw [div_lt_iff₀ hpos] at hk
      linarith [hk]
    linarith
  have hc0 : c 0 1 = 0 := hall 0 1
  have haj := aj_eq hA hJ 0 1 ⟨0, rfl⟩
  have hbound := hB 2 5
  rw [hc0] at haj
  norm_num at haj
  have h25 : c 2 5 = 0 := hall 2 5
  rw [haj] at h25
  norm_num at h25

/-- Sharp growth along the doubling ray: `c s (2^s) = 2^s * c 0 1`. -/
theorem growth_ray
    (hD : ∀ s a, c (s + 1) (2 * a) ≤ 2 * c s a)
    (hH : ∀ s a, 1 ≤ s → Even a → 2 * c (s - 1) (a / 2) ≤ c s a)
    (s : ℕ) : c s (2 ^ s) = (2 : ℝ) ^ s * c 0 1 := by
  have h := dh_iterate hD hH 0 1 s
  simpa using h

end PotentialChainAlgebra

#print axioms PotentialChainAlgebra.dh_eq
#print axioms PotentialChainAlgebra.aj_eq
#print axioms PotentialChainAlgebra.l_invariant
#print axioms PotentialChainAlgebra.l_eq_even
#print axioms PotentialChainAlgebra.not_globally_bounded
