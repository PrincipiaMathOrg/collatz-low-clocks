import Collatz.Ledger.TriplingCofactorPartition
import Collatz.Ledger.TriplingShallowAdaptive
import Collatz.Ledger.TriplingUpperHalvingProfiles

namespace CollatzConjecture

open Function

/-- The upper phase whose displacement from one has at least two factors of two. -/
def triplingFiniteUpperPhase (d u : ℕ) : ℕ :=
  if (3 ^ d * u) % 4 = 1 then d + 2 else d + 3

/-- The halving depth at which the checked profile gives strict descent. -/
def triplingFiniteUpperThreshold (D : ℕ) : ℕ :=
  triplingUpperHalvingClock D + max (2 * 3 ^ (D + 1) + 6) 696

structure TriplingFiniteUpperParameters (b d u g v : ℕ) : Prop where
  depth_le : d ≤ 39
  base : b = 2 ^ d * u
  odd_u : Odd u
  halving_ge : 2 ≤ g
  odd_v : Odd v
  upper : 3 ^ (triplingFiniteUpperPhase d u) * u = 1 + 2 ^ g * v

/-- The selected upper profile has fewer initial halvings than its threshold. -/
def TriplingFiniteUpperRemaining (b : ℕ) : Prop :=
  ∃ d u g v : ℕ, TriplingFiniteUpperParameters b d u g v ∧
    g < triplingFiniteUpperThreshold (triplingFiniteUpperPhase d u)

private theorem finiteUpper_phase_cases (d u : ℕ) :
    triplingFiniteUpperPhase d u = d + 2 ∨ triplingFiniteUpperPhase d u = d + 3 := by
  unfold triplingFiniteUpperPhase
  split_ifs <;> simp

private theorem finiteUpper_pow_two (d u : ℕ) : (3 : ℕ) ^ (d + 2) * u = 9 * (3 ^ d * u) := by
  rw [pow_add, show (3 : ℕ) ^ 2 = 9 by decide]
  ring

private theorem finiteUpper_pow_three (d u : ℕ) : (3 : ℕ) ^ (d + 3) * u = 27 * (3 ^ d * u) := by
  rw [pow_add, show (3 : ℕ) ^ 3 = 27 by decide]
  ring

private theorem finiteUpper_phase_mod {d u : ℕ} (hu : Odd u) :
    (3 ^ (triplingFiniteUpperPhase d u) * u) % 4 = 1 := by
  have ho : Odd ((3 : ℕ) ^ d * u) := ((by decide : Odd (3 : ℕ)).pow).mul hu
  have hodd := Nat.odd_iff.mp ho
  unfold triplingFiniteUpperPhase
  split_ifs with h
  · rw [finiteUpper_pow_two]
    omega
  · rw [finiteUpper_pow_three]
    omega

private theorem finiteUpper_phase_forced {d D u : ℕ} (hD : D = d + 2 ∨ D = d + 3)
    (hm : (3 ^ D * u) % 4 = 1) : triplingFiniteUpperPhase d u = D := by
  rcases hD with rfl | rfl
  · rw [finiteUpper_pow_two] at hm
    exact ite_eq_left (by omega)
  · rw [finiteUpper_pow_three] at hm
    exact ite_eq_right (by omega)

private theorem finiteUpper_mod_of_shape {a g v : ℕ} (hg : 2 ≤ g) (h : a = 1 + 2 ^ g * v) :
    a % 4 = 1 := by
  have hdiv : (4 : ℕ) ∣ 2 ^ g * v := (Nat.pow_dvd_pow 2 hg).trans (dvd_mul_right _ _)
  rw [h, Nat.add_mod, Nat.mod_eq_zero_of_dvd hdiv]

/-- Every base outside the earlier coverage has an actual shallow profile and its exact halving depth. -/
theorem triplingFiniteUpper_parameters {b : ℕ} (hb : 0 < b)
    (hcovered : ¬ TriplingShallowAdaptiveCovered b) :
    ∃ d u g v : ℕ, TriplingFiniteUpperParameters b d u g v := by
  obtain ⟨d, u, hbase, hu⟩ := adaptive_exists_odd_part b hb
  have hshallow : ¬ TriplingDeep b := fun h => hcovered (Or.inl (Or.inl (Or.inl h)))
  have hd : d < 40 := triplingCofactor_depth_lt_of_not_deep hbase hshallow
  let D := triplingFiniteUpperPhase d u
  have hD : 2 ≤ D := by
    rcases finiteUpper_phase_cases d u with h | h <;> dsimp only [D] <;> omega
  have hsize : 9 ≤ (3 : ℕ) ^ D * u := calc
    9 = (3 : ℕ) ^ 2 := by decide
    _ ≤ 3 ^ D := Nat.pow_le_pow_right (by decide) hD
    _ = 3 ^ D * 1 := (Nat.mul_one _).symm
    _ ≤ _ := Nat.mul_le_mul_left _ hu.pos
  have hpos : 0 < (3 : ℕ) ^ D * u - 1 := by omega
  obtain ⟨g, v, hfactor, hv⟩ := adaptive_exists_odd_part _ hpos
  have hshape : 3 ^ D * u = 1 + 2 ^ g * v := by omega
  have hmod : (3 ^ D * u) % 4 = 1 := finiteUpper_phase_mod hu
  have hdiv : (2 : ℕ) ^ 2 ∣ 3 ^ D * u - 1 := by
    have hsplit := Nat.mod_add_div (3 ^ D * u) 4
    rw [hmod] at hsplit
    exact ⟨3 ^ D * u / 4, by change _ = 4 * _; omega⟩
  have hg : 2 ≤ g := by
    by_contra! hlt
    exact (adaptive_not_dvd_of_short hlt hv) (hfactor ▸ hdiv)
  exact ⟨d, u, g, v, ⟨by omega, hbase, hu, hg, hv, hshape⟩⟩

/-- Both factorizations in the selected profile are unique. -/
theorem triplingFiniteUpper_parameters_unique {b d u g v d' u' g' v' : ℕ}
    (h : TriplingFiniteUpperParameters b d u g v)
    (h' : TriplingFiniteUpperParameters b d' u' g' v') :
    d = d' ∧ u = u' ∧ g = g' ∧ v = v' := by
  obtain ⟨hd, hu⟩ := Erdos1135.Tao.two_pow_mul_odd_cancel h.odd_u h'.odd_u
    (h.base.symm.trans h'.base)
  subst d'
  subst u'
  obtain ⟨hg, hv⟩ := Erdos1135.Tao.two_pow_mul_odd_cancel h.odd_v h'.odd_v
    (Nat.add_left_cancel (h.upper.symm.trans h'.upper))
  exact ⟨rfl, rfl, hg, hv⟩

private theorem finiteUpper_label {P : ℕ → Prop} (hp : ∀ x, P x ↔ P (shortcutStep x))
    {n a x : ℕ} (h : shortcutStep^[n] a = x) : P a ↔ P x := by
  subst x
  induction n with
  | zero => rfl
  | succ n ih => rw [iterate_succ_apply']; exact ih.trans (hp _)

/-- The selected profile reduces the target comparison to the labels of its two odd cofactors. -/
theorem triplingFiniteUpper_comparison {P : ℕ → Prop} (hp : ∀ x, P x ↔ P (shortcutStep x))
    {b d u g v : ℕ} (h : TriplingFiniteUpperParameters b d u g v) :
    (P b ↔ P (9 * b - 1)) ↔ (P u ↔ P v) := by
  have hl : P b ↔ P u := by
    rw [h.base]
    exact finiteUpper_label hp (shortcutFork_halvings d u)
  have hr : P (9 * b - 1) ↔ P v := by
    rw [h.base]
    exact triplingUpperHalving_upperLabel hp h.odd_u.pos h.halving_ge
      (finiteUpper_phase_cases d u) h.upper
  exact iff_congr hl hr

private theorem finiteUpper_covered_of_ge {b d u g v : ℕ}
    (h : TriplingFiniteUpperParameters b d u g v)
    (hg : triplingFiniteUpperThreshold (triplingFiniteUpperPhase d u) ≤ g) :
    TriplingUpperHalvingReturnCovered b :=
  ⟨d, triplingFiniteUpperPhase d u, u, v, g, h.depth_le, finiteUpper_phase_cases d u,
    h.base, h.odd_v, h.upper, hg⟩

/-- Every input outside the previous coverage either uses a checked long return or has a short upper run. -/
theorem triplingFiniteUpper_exhaustive {b : ℕ} (hb : 0 < b)
    (hcovered : ¬ TriplingShallowAdaptiveCovered b) :
    TriplingUpperHalvingReturnCovered b ∨ TriplingFiniteUpperRemaining b := by
  obtain ⟨d, u, g, v, h⟩ := triplingFiniteUpper_parameters hb hcovered
  by_cases hg : triplingFiniteUpperThreshold (triplingFiniteUpperPhase d u) ≤ g
  · exact Or.inl (finiteUpper_covered_of_ge h hg)
  · exact Or.inr ⟨d, u, g, v, h, lt_of_not_ge hg⟩

/-- A short selected profile cannot also satisfy the long-return predicate. -/
theorem triplingFiniteUpperRemaining_not_covered {b : ℕ} (h : TriplingFiniteUpperRemaining b) :
    ¬ TriplingUpperHalvingReturnCovered b := by
  obtain ⟨d, u, g, v, h, hshort⟩ := h
  rintro ⟨d', D', u', v', g', hd', hD', hb', hv', hshape', hlong⟩
  have hmax : max (2 * 3 ^ (D' + 1) + 6) 696 ≤ g' := by omega
  have hg' : 2 ≤ g' := (by decide : 2 ≤ 696).trans ((le_max_right _ _).trans hmax)
  have hmod4 := finiteUpper_mod_of_shape hg' hshape'
  have hmod2 : (3 ^ D' * u') % 2 = 1 := by
    rw [← Nat.mod_mod_of_dvd _ (show 2 ∣ 4 by decide), hmod4]
  have hpow2 : (3 : ℕ) ^ D' % 2 = 1 := Nat.odd_iff.mp ((by decide : Odd (3 : ℕ)).pow)
  have hu' : Odd u' := by
    rw [Nat.mul_mod, hpow2, one_mul, Nat.mod_mod] at hmod2
    exact Nat.odd_iff.mpr hmod2
  have he := finiteUpper_phase_forced hD' hmod4
  have hparams' : TriplingFiniteUpperParameters b d' u' g' v' :=
    ⟨hd', hb', hu', hg', hv', he.symm ▸ hshape'⟩
  obtain ⟨hd, hu, hg, _⟩ := triplingFiniteUpper_parameters_unique h hparams'
  subst d'
  subst u'
  subst g'
  rw [← he] at hlong
  exact (not_le_of_gt hshort) hlong

/-- Strict descent on the remaining short upper profiles would prove convergence. -/
theorem collatz_of_finiteUpperTriplingComplement
    (hs : ∀ b : ℕ, 0 < b → b % 9 = 1 → ¬ TriplingShallowAdaptiveCovered b →
      TriplingFiniteUpperRemaining b →
      TriplingAgreementBelowWith shallowAdaptiveTriplingWeight ReachesOne b →
      (ReachesOne b ↔ ReachesOne (9 * b - 1)))
    (n : ℕ) (hn : 0 < n) : ReachesOne n := by
  have hp (x : ℕ) : ReachesOne x ↔ ReachesOne (shortcutStep x) := by
    rw [reachesOne_iff_shortcut x, reachesOne_iff_shortcut (shortcutStep x)]
    exact (shortcutReachesOne_step_iff x).symm
  apply collatz_of_shallowAdaptiveTriplingComplement ?_ n hn
  intro b hb hb9 hcovered hbelow
  rcases triplingFiniteUpper_exhaustive hb hcovered with hlong | hshort
  · exact triplingAgreement_of_upperHalvingReturnCovered hp shallowAdaptiveTriplingWeight_compatible
      hb9 hlong hbelow
  · exact hs b hb hb9 hcovered hshort hbelow

#print axioms triplingFiniteUpper_parameters
#print axioms triplingFiniteUpper_parameters_unique
#print axioms triplingFiniteUpper_comparison
#print axioms triplingFiniteUpper_exhaustive
#print axioms triplingFiniteUpperRemaining_not_covered
#print axioms collatz_of_finiteUpperTriplingComplement

end CollatzConjecture
