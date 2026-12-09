import Collatz.Ledger.LastExit

/-! # Synchronization of true last visits after two orbits join -/

namespace CollatzConjecture

open Function

/-- Two true last-visit labels at one cutoff agree exactly when the orbits
    have a common state at or below that cutoff. -/
theorem lastVisit_eq_iff_common_state_below {f : ℕ → ℕ} {a b X u v : ℕ}
    (hu : f^[u] a ≤ X) (hU : ∀ k, u < k → X < f^[k] a)
    (hv : f^[v] b ≤ X) (hV : ∀ k, v < k → X < f^[k] b) :
    f^[u] a = f^[v] b ↔ ∃ i j, f^[i] a = f^[j] b ∧ f^[i] a ≤ X := by
  constructor
  · intro h
    exact ⟨u, v, h, hu⟩
  · rintro ⟨i, j, hjoin, hi⟩
    have hj : f^[j] b ≤ X := by rwa [← hjoin]
    have hiu : i ≤ u := by
      by_contra! h
      exact (not_lt_of_ge hi) (hU i h)
    have hjv : j ≤ v := by
      by_contra! h
      exact (not_lt_of_ge hj) (hV j h)
    have htail (k : ℕ) : f^[k + i] a = f^[k + j] b := by
      rw [iterate_add_apply, iterate_add_apply, hjoin]
    have hclock : u - i = v - j := by
      rcases lt_trichotomy (u - i) (v - j) with hlt | heq | hgt
      · have h := htail (v - j)
        rw [Nat.sub_add_cancel hjv] at h
        have habove := hU (v - j + i) (by omega)
        rw [h] at habove
        exact (not_lt_of_ge hv habove).elim
      · exact heq
      · have h := htail (u - i)
        rw [Nat.sub_add_cancel hiu] at h
        have habove := hV (u - i + j) (by omega)
        rw [← h] at habove
        exact (not_lt_of_ge hu habove).elim
    have h := htail (u - i)
    rw [Nat.sub_add_cancel hiu, hclock, Nat.sub_add_cancel hjv] at h
    exact h

/-- The least common state is a single cutoff for synchronization of the
    last-visit labels at every height containing both starting states. -/
theorem exists_lastVisit_synchronization_cutoff {f : ℕ → ℕ} {a b : ℕ}
    (ha : ∀ B, ∃ i, B < f^[i] a) (hb : ∀ B, ∃ i, B < f^[i] b)
    (hjoin : ∃ i j, f^[i] a = f^[j] b) :
    ∃ m, (∃ i j, f^[i] a = m ∧ f^[j] b = m) ∧
      ∀ X, a ≤ X → b ≤ X → ∃ u v,
        (f^[u] a ≤ X ∧ ∀ i, u < i → X < f^[i] a) ∧
        (f^[v] b ≤ X ∧ ∀ i, v < i → X < f^[i] b) ∧
        (f^[u] a = f^[v] b ↔ m ≤ X) := by
  classical
  have hex : ∃ y, ∃ i j, f^[i] a = y ∧ f^[j] b = y := by
    obtain ⟨i, j, h⟩ := hjoin
    exact ⟨f^[i] a, i, j, rfl, h.symm⟩
  refine ⟨Nat.find hex, Nat.find_spec hex, ?_⟩
  intro X haX hbX
  obtain ⟨u, hu, hU⟩ := exists_last_visit_of_unbounded haX ha
  obtain ⟨v, hv, hV⟩ := exists_last_visit_of_unbounded hbX hb
  refine ⟨u, v, ⟨hu, hU⟩, ⟨hv, hV⟩, ?_⟩
  rw [lastVisit_eq_iff_common_state_below hu hU hv hV]
  constructor
  · rintro ⟨i, j, hij, hi⟩
    exact (Nat.find_min' hex ⟨i, j, rfl, hij.symm⟩).trans hi
  · intro hm
    obtain ⟨i, j, hi, hj⟩ := Nat.find_spec hex
    exact ⟨i, j, hi.trans hj.symm, by rwa [hi]⟩

/-- Replacing one starting state by the minimum of its orbit preserves the
    existence of a common state below every cutoff. If the discarded prefix
    already meets the other orbit, the shared tail contains that minimum. -/
theorem exists_common_state_below_iff_after_orbit_minimum {f : ℕ → ℕ}
    {a b m t X : ℕ} (hm : f^[t] b = m) (hmin : ∀ i, m ≤ f^[i] b) :
    (∃ i j, f^[i] a = f^[j] b ∧ f^[i] a ≤ X) ↔
      ∃ i j, f^[i] a = f^[j] m ∧ f^[i] a ≤ X := by
  constructor
  · rintro ⟨i, j, hjoin, hi⟩
    by_cases hjt : j ≤ t
    · have hhit : f^[t - j + i] a = m := by
        rw [iterate_add_apply, hjoin, ← iterate_add_apply, Nat.sub_add_cancel hjt, hm]
      refine ⟨t - j + i, 0, by simpa using hhit, ?_⟩
      rw [hhit]
      exact (hmin j).trans (by rwa [← hjoin])
    · have htj : t ≤ j := by omega
      refine ⟨i, j - t, ?_, hi⟩
      rwa [← hm, ← iterate_add_apply, Nat.sub_add_cancel htj]
  · rintro ⟨i, j, hjoin, hi⟩
    exact ⟨i, j + t, by rwa [iterate_add_apply, hm], hi⟩

/-- Replacing a start by a later state off the reference ray preserves its
    common states with that ray. Any earlier common state would put the later
    state on the ray by determinism. -/
theorem commonState_below_iff_after_offRay_visit {f : ℕ → ℕ}
    {a b z t X : ℕ} (ht : f^[t] b = z) (hoff : ∀ i, f^[i] a ≠ z) :
    (∃ i j, f^[i] a = f^[j] b ∧ f^[i] a ≤ X) ↔
      ∃ i j, f^[i] a = f^[j] z ∧ f^[i] a ≤ X := by
  constructor
  · rintro ⟨i, j, hjoin, hi⟩
    have htj : t ≤ j := by
      by_contra! h
      apply hoff (t - j + i)
      rwa [iterate_add_apply, hjoin, ← iterate_add_apply, Nat.sub_add_cancel h.le]
    refine ⟨i, j - t, ?_, hi⟩
    rwa [← ht, ← iterate_add_apply, Nat.sub_add_cancel htj]
  · rintro ⟨i, j, hjoin, hi⟩
    exact ⟨i, j + t, by rwa [iterate_add_apply, ht], hi⟩

/-- A visit shared below a cutoff that the first start has yet to synchronize
    at preserves its synchronization tests at every cutoff for both starts. -/
theorem commonState_below_iff_of_shared_visit_before_synchronization
    {f : ℕ → ℕ} {a b c z t s X Y : ℕ}
    (ht : f^[t] b = z) (hs : f^[s] c = z) (hz : z ≤ X)
    (hbefore : ¬∃ i j, f^[i] a = f^[j] b ∧ f^[i] a ≤ X) :
    (∃ i j, f^[i] a = f^[j] b ∧ f^[i] a ≤ Y) ↔
      ∃ i j, f^[i] a = f^[j] c ∧ f^[i] a ≤ Y := by
  have hoff (i : ℕ) (hi : f^[i] a = z) : False :=
    hbefore ⟨i, t, hi.trans ht.symm, hi.symm ▸ hz⟩
  exact (commonState_below_iff_after_offRay_visit ht hoff).trans
    (commonState_below_iff_after_offRay_visit hs hoff).symm

/-- The cumulative synchronization class at a cutoff is the predecessor
    set of the reference orbit's last visit below that cutoff. -/
theorem commonState_below_iff_reaches_lastVisit {f : ℕ → ℕ} {a b X u : ℕ}
    (hu : f^[u] a ≤ X) (hU : ∀ k, u < k → X < f^[k] a) :
    (∃ i j, f^[i] a = f^[j] b ∧ f^[i] a ≤ X) ↔ ∃ t, f^[t] b = f^[u] a := by
  constructor
  · rintro ⟨i, j, hij, hi⟩
    have hiu : i ≤ u := by
      by_contra! h
      exact (not_lt_of_ge hi) (hU i h)
    refine ⟨u - i + j, ?_⟩
    rw [iterate_add_apply, ← hij, ← iterate_add_apply, Nat.sub_add_cancel hiu]
  · rintro ⟨t, ht⟩
    exact ⟨u, t, ht.symm, hu⟩

/-- A candidate that reaches a later reference state while avoiding the
    lower last visit throughout its finite prefix synchronizes in the specified
    height interval. The later state need only lie within the upper cutoff. -/
theorem commonState_between_of_finite_visit_certificate {f : ℕ → ℕ}
    {a b X Y u v t : ℕ} (hu : f^[u] a ≤ X) (hU : ∀ k, u < k → X < f^[k] a)
    (huv : u < v) (hv : f^[v] a ≤ Y) (ht : f^[t] b = f^[v] a)
    (havoid : ∀ j ≤ t, f^[j] b ≠ f^[u] a) :
    (∃ i j, f^[i] a = f^[j] b ∧ f^[i] a ≤ Y) ∧
      ¬(∃ i j, f^[i] a = f^[j] b ∧ f^[i] a ≤ X) := by
  refine ⟨⟨v, t, ht.symm, hv⟩, ?_⟩
  rw [commonState_below_iff_reaches_lastVisit hu hU]
  rintro ⟨j, hj⟩
  by_cases hjt : j ≤ t
  · exact havoid j hjt hj
  · have htail : f^[j] b = f^[j - t + v] a := by
      calc
        f^[j] b = f^[j - t + t] b := by rw [Nat.sub_add_cancel (show t ≤ j by omega)]
        _ = f^[j - t + v] a := by simp only [iterate_add_apply, ht]
    have habove := hU (j - t + v) (by omega)
    rw [← htail, hj] at habove
    exact (not_lt_of_ge hu) habove

/-- When both reference states are true last visits, the finite prefix test
    exactly characterizes the new synchronization class between their cutoffs. -/
theorem commonState_between_iff_finite_visit_certificate {f : ℕ → ℕ}
    {a b X Y u v : ℕ} (hu : f^[u] a ≤ X) (hU : ∀ k, u < k → X < f^[k] a)
    (huv : u < v) (hv : f^[v] a ≤ Y) (hV : ∀ k, v < k → Y < f^[k] a) :
    ((∃ i j, f^[i] a = f^[j] b ∧ f^[i] a ≤ Y) ∧
      ¬(∃ i j, f^[i] a = f^[j] b ∧ f^[i] a ≤ X)) ↔
    ∃ t, f^[t] b = f^[v] a ∧ ∀ j ≤ t, f^[j] b ≠ f^[u] a := by
  constructor
  · rintro ⟨hup, hlow⟩
    obtain ⟨t, ht⟩ := (commonState_below_iff_reaches_lastVisit hv hV).mp hup
    refine ⟨t, ht, fun j _ hj => hlow ⟨u, j, hj.symm, hu⟩⟩
  · rintro ⟨t, ht, havoid⟩
    exact commonState_between_of_finite_visit_certificate hu hU huv hv ht havoid

/-- A second-moment bound forces at least half the total mass into cells
    below the specified threshold. The division-free premise is suitable
    for colliding two finite histograms with exact counts. -/
theorem collision_half_mass_on_small_cells {ι : Type*} (s : Finset ι) (a : ι → ℝ)
    (ha : ∀ i ∈ s, 0 ≤ a i) {T : ℝ} (hT : 0 < T)
    (hbudget : 2 * (∑ i ∈ s, (a i) ^ 2) ≤ T * ∑ i ∈ s, a i) :
    (∑ i ∈ s, a i) / 2 ≤ ∑ i ∈ s.filter (fun i => a i ≤ T), a i := by
  let sLarge := s.filter (fun i => ¬ a i ≤ T)
  have hLarge : T * (∑ i ∈ sLarge, a i) ≤ ∑ i ∈ s, (a i) ^ 2 := by
    rw [Finset.mul_sum]
    calc
      _ ≤ ∑ i ∈ sLarge, (a i) ^ 2 := by
        apply Finset.sum_le_sum
        intro i hi
        have ⟨his, hiT⟩ := Finset.mem_filter.mp hi
        rw [pow_two]
        exact mul_le_mul_of_nonneg_right (le_of_lt (lt_of_not_ge hiT)) (ha i his)
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ =>
        sq_nonneg _
  have hHalf : 2 * (∑ i ∈ sLarge, a i) ≤ ∑ i ∈ s, a i := by
    apply (mul_le_mul_iff_of_pos_left hT).mp
    calc
      _ = 2 * (T * ∑ i ∈ sLarge, a i) := by ring
      _ ≤ 2 * (∑ i ∈ s, (a i) ^ 2) := mul_le_mul_of_nonneg_left hLarge (by norm_num)
      _ ≤ _ := hbudget
  have hpart : (∑ i ∈ s.filter (fun i => a i ≤ T), a i) +
      (∑ i ∈ sLarge, a i) = ∑ i ∈ s, a i :=
    Finset.sum_filter_add_sum_filter_not s (fun i => a i ≤ T) a
  linarith only [hHalf, hpart]

/-- The rational power of the late-cohort score is testable by integer
    cross-multiplication when the cohort size, sample radius and pair count
    are integers. Here the exponent of the mass is `a / d`. -/
theorem collision_score_pow_ge_iff_cross_multiply {C R K c : ℝ} {a d : ℕ}
    (ha : a ≤ d) (hR : 0 < R) (hK : 0 < K) :
    c ^ d ≤ (C / R) ^ a * (C ^ 2 / K) ^ (d - a) ↔
      c ^ d * (R ^ a * K ^ (d - a)) ≤ C ^ (2 * d - a) := by
  rw [div_pow, div_pow, div_mul_div_comm, ← pow_mul, ← pow_add]
  rw [show a + 2 * (d - a) = 2 * d - a by omega]
  exact le_div_iff₀ (mul_pos (pow_pos hR _) (pow_pos hK _))

#print axioms lastVisit_eq_iff_common_state_below
#print axioms exists_lastVisit_synchronization_cutoff
#print axioms exists_common_state_below_iff_after_orbit_minimum
#print axioms commonState_below_iff_after_offRay_visit
#print axioms commonState_below_iff_of_shared_visit_before_synchronization
#print axioms commonState_below_iff_reaches_lastVisit
#print axioms commonState_between_of_finite_visit_certificate
#print axioms commonState_between_iff_finite_visit_certificate
#print axioms collision_half_mass_on_small_cells
#print axioms collision_score_pow_ge_iff_cross_multiply

end CollatzConjecture
