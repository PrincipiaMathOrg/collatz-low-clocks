import Collatz.Ledger.SignedShortcutClock

/-! # First contact through two distinct odd parents -/

namespace CollatzConjecture

open Function

private theorem shortcutFork_iterate_append (i j x : ℕ) :
    shortcutStep^[i + j] x = shortcutStep^[j] (shortcutStep^[i] x) := by
  rw [Nat.add_comm, iterate_add_apply]

/-- The prescribed halving chain reaches its terminal state. -/
theorem shortcutFork_halvings (k z : ℕ) : shortcutStep^[k] (2 ^ k * z) = z := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hw : 2 ^ (k + 1) * z = 2 * (2 ^ k * z) := by rw [pow_succ]; ring
    have hstep : shortcutStep (2 ^ (k + 1) * z) = 2 ^ k * z := by
      rw [hw, shortcutStep, ite_eq_left (show Even (2 * (2 ^ k * z)) from
        ⟨2 ^ k * z, by ring⟩)]
      omega
    rw [iterate_succ_apply, hstep, ih]

/-- The shortcut states after an odd parent and before the odd return are its
    terminal state times the remaining power of two. -/
theorem shortcutOddParent_suffix_height {e p z j : ℕ} (hp : Odd p)
    (he : 3 * p + 1 = 2 ^ (e + 1) * z) (hj : j ≤ e) :
    shortcutStep^[j + 1] p = 2 ^ (e - j) * z := by
  have hstep : shortcutStep p = 2 ^ e * z := by
    rw [shortcutStep, ite_eq_right (Nat.not_even_iff_odd.mpr hp), he, pow_succ]
    rw [show (2 : ℕ) ^ e * 2 * z = 2 * (2 ^ e * z) by ring]
    omega
  rw [iterate_succ_apply, hstep]
  rw [show (2 : ℕ) ^ e * z = 2 ^ j * (2 ^ (e - j) * z) by
    rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le hj]]
  exact shortcutFork_halvings _ _

private theorem shortcutFork_unbounded_of_hit {x z k : ℕ}
    (h : shortcutStep^[k] x = z) (hz : HasUnboundedOrbit z) : HasUnboundedOrbit x := by
  intro B
  obtain ⟨i, hi⟩ := exists_collatzIterate_eq_shortcutIterate k x
  obtain ⟨j, hj⟩ := hz B
  exact ⟨j + i, by rwa [iterate_add_apply, hi, h]⟩

/-- Distinct odd parents merge on the common halving leg at the top of the
    shorter arm, even when their initial origins and clocks are unrelated. -/
theorem shortcutFork_firstContact_of_independent_prefixes {x y p q z a b e f : ℕ}
    (hp : Odd p) (hq : Odd q) (hne : p ≠ q) (hz : HasUnboundedOrbit z)
    (ha : shortcutStep^[a] x = p) (hb : shortcutStep^[b] y = q)
    (he : 3 * p + 1 = 2 ^ (e + 1) * z) (hf : 3 * q + 1 = 2 ^ (f + 1) * z) (hef : e ≤ f) :
    shortcutStep^[a + 1] x = 2 ^ e * z ∧
      shortcutStep^[b + (f - e) + 1] y = 2 ^ e * z ∧
      ∀ i < a + 1, ∀ j < b + (f - e) + 1, shortcutStep^[i] x ≠ shortcutStep^[j] y := by
  have hx : HasUnboundedOrbit x := by
    apply shortcutFork_unbounded_of_hit (k := a + (e + 1)) _ hz
    rw [shortcutFork_iterate_append, ha]
    simpa using shortcutOddParent_suffix_height hp he (j := e) le_rfl
  have hmain : shortcutStep^[a + 1] x = 2 ^ e * z := by
    rw [shortcutFork_iterate_append, ha]
    simpa using shortcutOddParent_suffix_height hp he (j := 0) (Nat.zero_le e)
  have hside : shortcutStep^[b + (f - e) + 1] y = 2 ^ e * z := by
    rw [Nat.add_assoc, shortcutFork_iterate_append, hb]
    have h := shortcutOddParent_suffix_height hq hf (j := f - e) (by omega)
    rwa [show f - (f - e) = e by omega] at h
  have hprev : shortcutStep^[a] x ≠ shortcutStep^[b + (f - e)] y := by
    rw [ha, shortcutFork_iterate_append, hb]
    by_cases h : e = f
    · simpa [h] using hne
    · have hj : f - e - 1 ≤ f := by omega
      have hheight := shortcutOddParent_suffix_height hq hf (j := f - e - 1) hj
      rw [show f - e - 1 + 1 = f - e by omega, show f - (f - e - 1) = e + 1 by omega] at hheight
      rw [hheight]
      intro hsame
      have hv : Even (2 ^ (e + 1) * z) := by
        refine ⟨2 ^ e * z, ?_⟩
        rw [pow_succ]
        ring
      exact (Nat.not_even_iff_odd.mpr hp) (hsame ▸ hv : Even p)
  refine ⟨hmain, hside, ?_⟩
  intro i hi j hj hsame
  have hlag := (shortcutWitnessLags_eq (a := x) (n := y) hx hsame.symm
    (hside.trans hmain.symm)).1
  have hd : a - i = b + (f - e) - j := by omega
  apply hprev
  calc
    _ = shortcutStep^[a - i] (shortcutStep^[i] x) := by
      rw [← shortcutFork_iterate_append, show i + (a - i) = a by omega]
    _ = shortcutStep^[b + (f - e) - j] (shortcutStep^[j] y) := by rw [hsame, hd]
    _ = _ := by
      rw [← shortcutFork_iterate_append, show j + (b + (f - e) - j) = b + (f - e) by omega]

#print axioms shortcutFork_halvings
#print axioms shortcutOddParent_suffix_height
#print axioms shortcutFork_firstContact_of_independent_prefixes

end CollatzConjecture
