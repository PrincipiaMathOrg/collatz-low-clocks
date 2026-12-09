import Collatz.Ledger.SideParentSelection

/-! # New mass from low odd states on a side path -/

namespace CollatzConjecture

open Filter Function

private theorem reachesTarget_trans_side {a b c : ℕ} (hab : reachesTarget b a)
    (hbc : reachesTarget c b) : reachesTarget c a := by
  obtain ⟨i, hi⟩ := hab
  obtain ⟨j, hj⟩ := hbc
  exact ⟨j + i, by rwa [iterate_add_apply, hi]⟩

private theorem side_targets_comparable {a b n : ℕ}
    (ha : reachesTarget a n) (hb : reachesTarget b n) :
    reachesTarget a b ∨ reachesTarget b a := by
  obtain ⟨i, hi⟩ := ha
  obtain ⟨j, hj⟩ := hb
  rcases le_total i j with hij | hji
  · exact Or.inr ⟨j - i, by rw [← hi, ← iterate_add_apply, Nat.sub_add_cancel hij, hj]⟩
  · exact Or.inl ⟨i - j, by rw [← hj, ← iterate_add_apply, Nat.sub_add_cancel hji, hi]⟩

private theorem low_landed_bypass_mass_of_selected_parents {c : ℝ} (hc : 0 < c)
    (hfloor : ∀ R : ℕ, 0 < R → ∀ᶠ N in atTop, ∀ u : ℕ,
      0 < u → u ≤ R → Odd u → ¬3 ∣ u →
        c / (R : ℝ) ≤ positiveStartsFraction (fun n => firstOddLanding R n = some u) N)
    {a x y R : ℕ} {V : Finset ℕ} {p : ℕ → ℕ}
    (hxy : reachesTarget y x) (hay : reachesTarget y a) (hax : ¬reachesTarget x a)
    (hV : ∀ v ∈ V, v ≤ R ∧ Odd v ∧ reachesTarget v a ∧ ¬reachesTarget v x)
    (hparent : ∀ v ∈ V, OffRayOddParent a (p v) ∧ ¬3 ∣ p v ∧ p v ≤ 64 * v / 3 ∧
      reachesTarget v (p v))
    (hinj : Set.InjOn p ↑V) :
    ∀ᶠ N : ℕ in atTop,
      (c * (3 / 64)) * (∑ v ∈ V, 1 / (v : ℝ)) ≤ positiveStartsFraction
        (fun n => (∃ l, firstOddLanding R n = some l) ∧
          reachesTarget y n ∧ ¬reachesTarget x n) N := by
  classical
  have hf : ∀ᶠ N : ℕ in atTop, ∀ v ∈ V,
      c / (p v : ℝ) ≤ predecessorFraction (p v) N := by
    apply (eventually_all_finset V).2
    intro v hv
    obtain ⟨hpp, hunit, _, _⟩ := hparent v hv
    have hp : 0 < p v := hpp.1.pos
    filter_upwards [hfloor (p v) hp] with N hN
    exact (hN (p v) hp le_rfl hpp.1 hunit).trans
      (positiveStartsFraction_mono (fun _ h => (firstOddLanding_some_spec h).2.2) N)
  filter_upwards [hf] with N hN
  rw [Finset.mul_sum]
  calc
    _ ≤ ∑ v ∈ V, predecessorFraction (p v) N := by
      apply Finset.sum_le_sum
      intro v hv
      obtain ⟨hpp, _, hsize, _⟩ := hparent v hv
      have hp : 0 < (p v : ℝ) := by exact_mod_cast hpp.1.pos
      have hvpos : 0 < (v : ℝ) := by exact_mod_cast (hV v hv).2.1.pos
      have hsizeNat := (Nat.le_div_iff_mul_le (by decide : 0 < 3)).mp hsize
      have hsizeReal : (p v : ℝ) * 3 ≤ 64 * (v : ℝ) := by exact_mod_cast hsizeNat
      have hratio : ((3 : ℝ) / 64) * (1 / (v : ℝ)) ≤ 1 / (p v : ℝ) := by
        rw [div_mul_div_comm, mul_one]
        apply (div_le_div_iff₀ (by positivity) hp).2
        linarith
      calc
        _ = c * ((3 / 64) * (1 / (v : ℝ))) := by rw [mul_assoc]
        _ ≤ c / (p v : ℝ) := by simpa only [mul_one_div] using
          mul_le_mul_of_nonneg_left hratio hc.le
        _ ≤ _ := hN v hv
    _ ≤ _ := by
      apply sum_positiveStartsFractions_le_of_disjoint V (fun v n => reachesTarget (p v) n)
      · intro n v hmem hn
        obtain ⟨hvR, hvOdd, hva, hvout⟩ := hV v hmem
        have hnv := reachesTarget_trans_side hn (hparent v hmem).2.2.2
        have hny : reachesTarget y n := by
          rcases side_targets_comparable hay hva with hy | hy
          · exact reachesTarget_trans_side hnv hy
          · exact (hvout (reachesTarget_trans_side hxy hy)).elim
        have hnx : ¬reachesTarget x n := by
          intro hx
          rcases side_targets_comparable hnv hx with hxv | hvx
          · exact hvout hxv
          · exact hax (reachesTarget_trans_side hva hvx)
        obtain ⟨i, hi⟩ := hnv
        have hlanding : ∃ j, collatzStep^[j] n ≤ R ∧ Odd (collatzStep^[j] n) :=
          ⟨i, by rw [hi]; exact ⟨hvR, hvOdd⟩⟩
        exact ⟨⟨collatzStep^[Nat.find hlanding] n, by simp [firstOddLanding, hlanding]⟩,
          hny, hnx⟩
      · intro n v w hv hw hn hn'
        exact hinj hv hw
          (offRayOddParent_eq_of_commonPredecessor (hparent v hv).1 (hparent w hw).1 hn hn')

/-- Low odd states on an actual side path give a reciprocal-height lower bound on the
new predecessor mass between two nested targets. Each state contributes through a
different branch into the side path. -/
theorem low_landed_bypass_mass_ge_reciprocal_side_spine
    (hfloor : UniformLowLandingLowerBound) :
    ∃ c : ℝ, 0 < c ∧ ∀ (a x y R : ℕ) (V : Finset ℕ),
      HasUnboundedOrbit a → reachesTarget y x → reachesTarget y a → ¬reachesTarget x a →
      (∀ v ∈ V, v ≤ R ∧ Odd v ∧ ¬3 ∣ v ∧ reachesTarget v a ∧ ¬reachesTarget v x) →
      ∀ᶠ N : ℕ in atTop,
        c * (∑ v ∈ V, 1 / (v : ℝ)) ≤ positiveStartsFraction
          (fun n => (∃ l, firstOddLanding R n = some l) ∧
            reachesTarget y n ∧ ¬reachesTarget x n) N := by
  classical
  obtain ⟨c, hc, hf⟩ := hfloor
  refine ⟨c * (3 / 64), by positivity, ?_⟩
  intro a x y R V ha hxy hay hax hV
  have hex : ∀ v : ℕ, ∃ u : ℕ, v ∈ V →
      u ≤ 64 * v / 3 ∧ ¬3 ∣ u ∧ ¬reachesTarget u a ∧ Odd u ∧
        ∃ t : ℕ, 0 < t ∧ collatzStep^[t] u = v ∧
          ∀ j, 0 < j → j < t → Even (collatzStep^[j] u) := by
    intro v
    by_cases hv : v ∈ V
    · obtain ⟨_, hodd, hunit, hva, _⟩ := hV v hv
      obtain ⟨u, hu⟩ := exists_offRay_odd_unit_parent ha hva hodd hunit
      exact ⟨u, fun _ => hu⟩
    · exact ⟨0, fun h => (hv h).elim⟩
  choose p hp using hex
  apply low_landed_bypass_mass_of_selected_parents hc hf (p := p) hxy hay hax
  · intro v hv
    obtain ⟨hR, ho, _, hva, hout⟩ := hV v hv
    exact ⟨hR, ho, hva, hout⟩
  · intro v hv
    obtain ⟨hsize, hunit, hout, ho, t, ht, hv', heven⟩ := hp v hv
    exact ⟨offRayOddParent_of_even_intermediate_hit ho hout (hV v hv).2.2.2.1 ht hv' heven,
      hunit, hsize, t, hv'⟩
  · intro v hv w hw heq
    obtain ⟨_, _, _, _, t, ht, hv', hve⟩ := hp v hv
    obtain ⟨_, _, _, _, s, hs, hw', hwe⟩ := hp w hw
    rw [← heq] at hw' hwe
    exact odd_target_eq_of_even_intermediate_hits (hV v hv).2.1 (hV w hw).2.1
      ht hs hv' hw' hve hwe

#print axioms low_landed_bypass_mass_ge_reciprocal_side_spine

end CollatzConjecture
