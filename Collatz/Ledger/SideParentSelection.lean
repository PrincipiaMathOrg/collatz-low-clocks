import Collatz.Ledger.OddUnitParents
import Collatz.Ledger.OffRaySeeds
import Collatz.Ledger.BoundedOrbitDensity

/-!
# Selecting a bounded odd unit parent outside an unbounded orbit

Two distinct parents with no intervening odd state cannot both precede the
same odd target on an unbounded orbit. The competing parents supplied by
`OddUnitParents` therefore always include a parent outside that orbit.
-/

namespace CollatzConjecture

open Function

/-- An odd point outside the ray that enters it through even intermediate
states satisfies the off-ray parent condition. -/
theorem offRayOddParent_of_even_intermediate_hit {a u v t : ℕ}
    (hodd : Odd u) (hout : ¬ reachesTarget u a) (hv : reachesTarget v a) (ht : 0 < t)
    (hfinish : collatzStep^[t] u = v)
    (heven : ∀ j, 0 < j → j < t → Even (collatzStep^[j] u)) : OffRayOddParent a u := by
  exact ⟨hodd, hout, t, ht, by simpa only [hfinish] using hv, heven⟩

/-- The first odd target at a positive clock is unique when the preceding
positive-clock states are all even. -/
theorem odd_target_eq_of_even_intermediate_hits {u v w t s : ℕ}
    (hv : Odd v) (hw : Odd w) (ht : 0 < t) (hs : 0 < s)
    (hfinish : collatzStep^[t] u = v) (hfinish' : collatzStep^[s] u = w)
    (heven : ∀ j, 0 < j → j < t → Even (collatzStep^[j] u))
    (heven' : ∀ j, 0 < j → j < s → Even (collatzStep^[j] u)) : v = w := by
  rcases lt_trichotomy t s with hlt | heq | hgt
  · exact ((Nat.not_even_iff_odd.mpr hv) (hfinish ▸ heven' t ht hlt)).elim
  · subst s
    exact hfinish.symm.trans hfinish'
  · exact ((Nat.not_even_iff_odd.mpr hw) (hfinish' ▸ heven s hs hgt)).elim

private theorem odd_parent_on_ray_eq {a u w v t s : ℕ}
    (ha : HasUnboundedOrbit a) (hua : reachesTarget u a) (hwa : reachesTarget w a)
    (hva : reachesTarget v a)
    (hu : Odd u) (hw : Odd w) (ht : 0 < t) (hs : 0 < s)
    (hfinish : collatzStep^[t] u = v) (hfinish' : collatzStep^[s] w = v)
    (heven : ∀ j, 0 < j → j < t → Even (collatzStep^[j] u))
    (heven' : ∀ j, 0 < j → j < s → Even (collatzStep^[j] w)) : u = w := by
  have hinj : Injective (fun i : ℕ => collatzStep^[i] a) := by
    intro i j heq
    rcases lt_trichotomy i j with hlt | he | hgt
    · obtain ⟨B, hB⟩ := orbit_bounded_of_repeat hlt heq
      obtain ⟨m, hm⟩ := ha B
      exact ((not_lt_of_ge (hB m)) hm).elim
    · exact he
    · obtain ⟨B, hB⟩ := orbit_bounded_of_repeat hgt heq.symm
      obtain ⟨m, hm⟩ := ha B
      exact ((not_lt_of_ge (hB m)) hm).elim
  have hintermediate {u₁ u₂ i j p : ℕ} (hi : collatzStep^[i] a = u₁)
      (hj : collatzStep^[j] a = u₂) (hij : i < j) (hjp : j < p + i) (hodd : Odd u₂)
      (hp : ∀ k, 0 < k → k < p → Even (collatzStep^[k] u₁)) : False := by
    have hh : collatzStep^[j - i] u₁ = u₂ := by
      rw [← hi, ← iterate_add_apply, Nat.sub_add_cancel hij.le, hj]
    exact (Nat.not_even_iff_odd.mpr hodd) (hh ▸ hp (j - i) (by omega) (by omega))
  obtain ⟨i, hi⟩ := hua
  obtain ⟨j, hj⟩ := hwa
  obtain ⟨q, hq⟩ := hva
  have hti : collatzStep^[t + i] a = v := by
    simpa only [iterate_add_apply, hi] using hfinish
  have hsj : collatzStep^[s + j] a = v := by
    simpa only [iterate_add_apply, hj] using hfinish'
  have hclock : t + i = s + j :=
    (hinj (hti.trans hq.symm)).trans (hinj (hsj.trans hq.symm)).symm
  rcases lt_trichotomy i j with hlt | heq | hgt
  · exact (hintermediate hi hj hlt (by omega) hw heven).elim
  · subst j
    exact hi.symm.trans hj
  · exact (hintermediate hj hi hgt (by omega) hu heven').elim

/-- Every odd unit reached on an unbounded orbit has an odd unit parent
outside that orbit and of size at most `64 * v / 3`. Its specified entrance
path ends at `v` and has only even intermediate states. -/
theorem exists_offRay_odd_unit_parent {a v : ℕ} (ha : HasUnboundedOrbit a)
    (hv : reachesTarget v a) (hodd : Odd v) (hunit : ¬ 3 ∣ v) :
    ∃ u : ℕ, u ≤ 64 * v / 3 ∧ ¬ 3 ∣ u ∧ ¬ reachesTarget u a ∧ Odd u ∧
      ∃ t : ℕ, 0 < t ∧ collatzStep^[t] u = v ∧
        ∀ j, 0 < j → j < t → Even (collatzStep^[j] u) := by
  obtain ⟨k, l, u, w, _, hkl, hl, huw, huo, hwo, huu, hwu, hue, hwe⟩ :=
    exists_two_odd_unit_parents hodd hunit
  obtain ⟨hub, huv, hueven⟩ := odd_affine_parent_bounds_and_clocks huo (hkl.le.trans hl) hue
  obtain ⟨hwb, hwv, hweven⟩ := odd_affine_parent_bounds_and_clocks hwo hl hwe
  have huclock : ∀ j, 0 < j → j < k + 1 → Even (collatzStep^[j] u) :=
    fun j hj hjk => hueven j hj (by omega)
  have hwclock : ∀ j, 0 < j → j < l + 1 → Even (collatzStep^[j] w) :=
    fun j hj hjl => hweven j hj (by omega)
  by_cases hua : reachesTarget u a
  · have hwa : ¬ reachesTarget w a := by
      intro hwa
      exact (Nat.ne_of_lt huw)
        (odd_parent_on_ray_eq ha hua hwa hv huo hwo (by omega) (by omega) huv hwv huclock hwclock)
    exact ⟨w, hwb, hwu, hwa, hwo, l + 1, by omega, hwv, hwclock⟩
  · exact ⟨u, hub, huu, hua, huo, k + 1, by omega, huv, huclock⟩

end CollatzConjecture
