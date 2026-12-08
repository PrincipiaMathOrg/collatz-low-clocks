import Collatz.Ledger.MazurConsequences
import Collatz.Ledger.ExitCheck

/-! # Density bounds from a finite set of representatives -/

namespace CollatzConjecture

open Function

/-- Eventual boundedness is invariant under passing to an ordinary iterate. -/
theorem hasBoundedOrbit_iterate_iff (n i : ℕ) :
    HasBoundedOrbit (collatzStep^[i] n) ↔ HasBoundedOrbit n := by
  constructor
  · intro hb
    by_contra hnb
    have hu := (hasUnboundedOrbit_iff_not_hasBoundedOrbit n).2 hnb
    exact ((hasUnboundedOrbit_iff_not_hasBoundedOrbit _).1 (hasUnboundedOrbit_iterate hu i)) hb
  · rintro ⟨B, hB⟩
    refine ⟨B, fun j => ?_⟩
    rw [← iterate_add_apply]
    exact hB (j + i)

/-- Two starts with the same shortcut endpoint are bounded simultaneously. -/
theorem hasBoundedOrbit_iff_of_commonShortcutEndpoint {t u n r : ℕ}
    (h : shortcutStep^[t] n = shortcutStep^[u] r) : HasBoundedOrbit n ↔ HasBoundedOrbit r := by
  obtain ⟨i, hi⟩ := exists_collatzIterate_eq_shortcutIterate t n
  obtain ⟨j, hj⟩ := exists_collatzIterate_eq_shortcutIterate u r
  rw [← hasBoundedOrbit_iterate_iff n i, ← hasBoundedOrbit_iterate_iff r j, hi, hj, h]

/-- Fraction of positive starts whose shortcut endpoints at time `t` are absent from the
sample of representatives at time `u`. -/
noncomputable def shortcutUncoveredFraction (t u N : ℕ) (S : Finset ℕ) : ℝ :=
  positiveStartsFraction (fun n => shortcutStep^[t] n ∉ S.image (shortcutStep^[u])) N

/-- The uncovered fraction plus the weights of distinct represented endpoints is one. -/
theorem shortcutUncoveredFraction_add_endpointFractions {t u N : ℕ} (hN : 0 < N)
    (S : Finset ℕ) : shortcutUncoveredFraction t u N S +
      (∑ a ∈ S.image (shortcutStep^[u]), positiveStartsFraction (fun n => shortcutStep^[t] n = a) N) = 1 := by
  rw [← positiveStartsFraction_eq_sum_of_fibres (shortcutStep^[t]) (S.image (shortcutStep^[u])) N]
  exact positiveStartsFraction_not_add (fun n => shortcutStep^[t] n ∈ S.image (shortcutStep^[u])) hN

/-- When the representatives are bounded, only uncovered sources can be unbounded. -/
theorem unboundedOrbitFraction_le_shortcutUncoveredFraction {t u N : ℕ} {S : Finset ℕ}
    (hS : ∀ r ∈ S, HasBoundedOrbit r) :
    unboundedOrbitFraction N ≤ shortcutUncoveredFraction t u N S := by
  apply positiveStartsFraction_mono
  intro n hn hmem
  obtain ⟨r, hr, heq⟩ := Finset.mem_image.mp hmem
  exact ((hasUnboundedOrbit_iff_not_hasBoundedOrbit n).1 hn)
    ((hasBoundedOrbit_iff_of_commonShortcutEndpoint heq.symm).2 (hS r hr))

/-- One can keep all the represented endpoints using at most one source per endpoint. -/
theorem exists_shortcutRepresentatives (t : ℕ) (S : Finset ℕ) :
    ∃ R : Finset ℕ, R ⊆ S ∧ R.image (shortcutStep^[t]) = S.image (shortcutStep^[t]) ∧
      R.card ≤ (S.image (shortcutStep^[t])).card := by
  classical
  let f := shortcutStep^[t]
  let pick (y : ℕ) : ℕ := if hy : y ∈ S.image f then
    Classical.choose (Finset.mem_image.mp hy) else 0
  have hpick (y : ℕ) (hy : y ∈ S.image f) : pick y ∈ S ∧ f (pick y) = y := by
    simp only [pick, dite_eq_left hy]
    exact Classical.choose_spec (Finset.mem_image.mp hy)
  let R := (S.image f).image pick
  have hsub : R ⊆ S := by
    intro r hr
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hr
    exact (hpick y hy).1
  refine ⟨R, hsub, Finset.Subset.antisymm (Finset.image_subset_image hsub) ?_, Finset.card_image_le⟩
  intro y hy
  exact Finset.mem_image.mpr ⟨pick y, Finset.mem_image_of_mem pick hy, (hpick y hy).2⟩

/-- Starts that reach one unbounded target at one of finitely many times must account for a
heavy unbounded endpoint, even after discarding endpoints outside `V`. -/
theorem exists_heavy_unboundedEndpoint_of_shortcutHitTimes {a t N : ℕ} {I V : Finset ℕ} {w : ℝ}
    (hu : HasUnboundedOrbit a) (hI : ∀ k ∈ I, k ≤ t) (hw : 0 ≤ w)
    (hmass : (I.card : ℝ) * w < positiveStartsFraction (fun n =>
      (∃ k ∈ I, shortcutStep^[k] n = a) ∧ shortcutStep^[t] n ∈ V) N) :
    ∃ v ∈ V, HasUnboundedOrbit v ∧
      w < positiveStartsFraction (fun n => shortcutStep^[t] n = v) N := by
  classical
  let E := (I.image (fun k => shortcutStep^[t - k] a)) ∩ V
  have hsubset := positiveStartsFraction_mono (Q := fun n => shortcutStep^[t] n ∈ E)
    (P := fun n => (∃ k ∈ I, shortcutStep^[k] n = a) ∧ shortcutStep^[t] n ∈ V) (by
      rintro n ⟨⟨k, hk, heq⟩, hv⟩
      refine Finset.mem_inter.mpr ⟨Finset.mem_image.mpr ⟨k, hk, ?_⟩, hv⟩
      rw [← heq, ← iterate_add_apply, Nat.sub_add_cancel (hI k hk)]) N
  rw [positiveStartsFraction_eq_sum_of_fibres] at hsubset
  by_contra hnone
  have hsmall (v : ℕ) (hv : v ∈ E) :
      positiveStartsFraction (fun n => shortcutStep^[t] n = v) N ≤ w := by
    obtain ⟨hv, hvV⟩ := Finset.mem_inter.mp hv
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hv
    obtain ⟨j, hj⟩ := exists_collatzIterate_eq_shortcutIterate (t - k) a
    rw [← hj] at hvV ⊢
    exact le_of_not_gt (fun hlarge => hnone ⟨_, hvV, hasUnboundedOrbit_iterate hu j, hlarge⟩)
  have hcardNat : E.card ≤ I.card :=
    (Finset.card_le_card (show E ⊆ I.image (fun k => shortcutStep^[t - k] a) from
      Finset.inter_subset_left)).trans Finset.card_image_le
  have hcard : (E.card : ℝ) ≤ I.card := by exact_mod_cast hcardNat
  have hsum : (∑ v ∈ E, positiveStartsFraction (fun n => shortcutStep^[t] n = v) N) ≤
      (I.card : ℝ) * w := calc
    _ ≤ ∑ _v ∈ E, w := Finset.sum_le_sum hsmall
    _ = (E.card : ℝ) * w := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right hcard hw
  exact (not_lt_of_ge (hsubset.trans hsum)) hmass

/-- Cofinal shortcut endpoint covers of arbitrarily large mass by bounded representatives
exclude divergence using the proved predecessor-density theorem. -/
theorem noDivergentOrbit_of_cofinalShortcutRepresentatives
    (hcover : ∀ ε : ℝ, 0 < ε → ∀ N₀ : ℕ, ∃ (N t u : ℕ) (S : Finset ℕ),
      N₀ ≤ N ∧ (∀ r ∈ S, HasBoundedOrbit r) ∧ shortcutUncoveredFraction t u N S < ε) :
    NoDivergentOrbit := by
  by_contra hdiv
  obtain ⟨δ, hδ, N₀, hmass⟩ :=
    (not_noDivergentOrbit_iff_eventually_positive_unboundedOrbitFraction
      positiveUnitPredecessorMass_fromMazur).1 hdiv
  obtain ⟨N, t, u, S, hN, hS, hsmall⟩ := hcover δ hδ N₀
  exact (not_lt_of_ge ((hmass N hN).trans
    (unboundedOrbitFraction_le_shortcutUncoveredFraction hS))) hsmall

/-- At cutoff zero the finite return-or-repeat check certifies boundedness for positive starts. -/
theorem hasBoundedOrbit_of_repeatCheck {r C : ℕ} (hr : 0 < r)
    (h : returnOrRepeatCheck 0 C r = true) : HasBoundedOrbit r := by
  rcases (returnOrRepeatCheck_spec 0 C r).1 h with ⟨j, _, _, hzero⟩ | ⟨i, j, hlt, _, heq⟩
  · exact (not_lt_of_ge hzero (iterate_collatzStep_pos hr j)).elim
  · exact orbit_bounded_of_repeat hlt heq

/-- Finite repeat certificates for representatives of cofinally almost full weight suffice. -/
theorem noDivergentOrbit_of_cofinalCheckedShortcutRepresentatives
    (hcover : ∀ ε : ℝ, 0 < ε → ∀ N₀ : ℕ, ∃ (N t u C : ℕ) (S : Finset ℕ),
      N₀ ≤ N ∧ (∀ r ∈ S, 0 < r ∧ returnOrRepeatCheck 0 C r = true) ∧
        shortcutUncoveredFraction t u N S < ε) : NoDivergentOrbit := by
  apply noDivergentOrbit_of_cofinalShortcutRepresentatives
  intro ε hε N₀
  obtain ⟨N, t, u, C, S, hN, hchecked, hsmall⟩ := hcover ε hε N₀
  refine ⟨N, t, u, S, hN, ?_, hsmall⟩
  intro r hr
  exact hasBoundedOrbit_of_repeatCheck (hchecked r hr).1 (hchecked r hr).2

end CollatzConjecture
