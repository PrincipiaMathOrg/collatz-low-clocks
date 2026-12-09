import Collatz.Ledger.ExitAttachment
import Collatz.Ledger.ShortcutCriticalFork
import Collatz.Ledger.ShortcutReturnBand

/-! # Low bypass labels from the odd parent of a nearby return -/

namespace CollatzConjecture

open Function

/-- The odd inverse branch is a positive unit at three in the two listed
terminal classes modulo nine. -/
theorem shortcut_odd_unit_parent_of_mod_nine {z : ℕ}
    (hz : z % 9 = 2 ∨ z % 9 = 8) :
    let u := (2 * z - 1) / 3
    0 < u ∧ Odd u ∧ ¬3 ∣ u ∧ shortcutStep u = z := by
  let u := (2 * z - 1) / 3
  change 0 < u ∧ Odd u ∧ ¬3 ∣ u ∧ shortcutStep u = z
  have hy : 3 * u + 1 = 2 * z := by
    dsimp [u]
    omega
  have hu : Odd u := Nat.odd_iff.mpr (by omega)
  have hunit : ¬3 ∣ u := by
    rintro ⟨k, hk⟩
    omega
  refine ⟨by omega, hu, hunit, ?_⟩
  rw [shortcutStep, ite_eq_right ((Nat.not_even_iff_odd).2 hu), hy]
  omega

/-- An odd unit parent below the lower cutoff bypasses the old exit when its
child is at a strictly later clock than the first step of the escaping ray. -/
theorem return_odd_unit_parent_mem_alternativeLowLabels
    {R x h t : ℕ} (hu : HasUnboundedOrbit x) (hx : x ≤ R) (hodd : Odd x)
    (habove : ∀ i : ℕ, 0 < i → R < shortcutStep^[i] x)
    (ht : 1 < t) (hth : t ≤ h)
    (hsize : 2 * shortcutStep^[t] x ≤ 3 * R)
    (hz : shortcutStep^[t] x % 9 = 2 ∨ shortcutStep^[t] x % 9 = 8) :
    (2 * shortcutStep^[t] x - 1) / 3 ∈ alternativeLowLabels R x (shortcutStep^[h] x) := by
  classical
  let z := shortcutStep^[t] x
  let a := (2 * z - 1) / 3
  obtain ⟨ha, haodd, haunit, hjoin⟩ := shortcut_odd_unit_parent_of_mod_nine hz
  change 0 < a at ha
  change Odd a at haodd
  change ¬3 ∣ a at haunit
  change shortcutStep a = z at hjoin
  have haR : a ≤ R := by dsimp [a, z]; omega
  have hanex : a ≠ x := by
    intro heq
    have hs : shortcutStep^[1] x = shortcutStep^[t] x := by
      simpa only [iterate_one, z, heq] using hjoin
    have hxclock := injective_shortcutIterates_of_hasUnboundedOrbit hu hs
    omega
  have hyreach : reachesTarget (shortcutStep^[h] x) a := by
    have hmeet : shortcutStep^[h - t + 1] a = shortcutStep^[h] x := by
      rw [iterate_succ_apply, hjoin]
      dsimp [z]
      rw [← iterate_add_apply, Nat.sub_add_cancel hth]
    obtain ⟨i, hi⟩ := exists_collatzIterate_eq_shortcutIterate (h - t + 1) a
    exact ⟨i, hi.trans hmeet⟩
  have hxmiss : ¬reachesTarget x a := by
    intro hreach
    obtain ⟨i, hi⟩ := (shortcutReachesTarget_iff_reachesTarget_of_odd hodd).2 hreach
    cases i with
    | zero => exact hanex (by simpa only [iterate_zero_apply] using hi)
    | succ i =>
      rw [iterate_succ_apply, hjoin] at hi
      dsimp [z] at hi
      rw [← iterate_add_apply] at hi
      exact (not_lt_of_ge hx) (hi ▸ habove (i + t) (by omega))
  exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨ha, haR⟩, haodd, haunit, hyreach, hxmiss⟩

/-- Qualifying return clocks give distinct low labels for the actual gain
between the lower exit and the later endpoint. -/
theorem card_return_odd_unit_contacts_le_alternativeLowLabels
    (S : Finset ℕ) {R x h : ℕ} (hu : HasUnboundedOrbit x) (hx : x ≤ R) (hodd : Odd x)
    (habove : ∀ i : ℕ, 0 < i → R < shortcutStep^[i] x)
    (hS : ∀ t ∈ S, 1 < t ∧ t ≤ h ∧ 2 * shortcutStep^[t] x ≤ 3 * R ∧
      (shortcutStep^[t] x % 9 = 2 ∨ shortcutStep^[t] x % 9 = 8)) :
    S.card ≤ (alternativeLowLabels R x (shortcutStep^[h] x)).card := by
  let label (t : ℕ) := (2 * shortcutStep^[t] x - 1) / 3
  have hm (t) (ht : t ∈ S) :
      label t ∈ alternativeLowLabels R x (shortcutStep^[h] x) := by
    obtain ⟨h₀,h₁,h₂,h₃⟩ := hS t ht
    exact return_odd_unit_parent_mem_alternativeLowLabels hu hx hodd habove h₀ h₁ h₂ h₃
  have hinj : Set.InjOn label S := by
    intro s hs t ht he
    have has := (shortcut_odd_unit_parent_of_mod_nine (hS s hs).2.2.2).2.2.2
    have hat := (shortcut_odd_unit_parent_of_mod_nine (hS t ht).2.2.2).2.2.2
    change shortcutStep (label s) = _ at has
    change shortcutStep (label t) = _ at hat
    rw [he] at has
    exact injective_shortcutIterates_of_hasUnboundedOrbit hu (has.symm.trans hat)
  rw [← Finset.card_image_of_injOn hinj]
  apply Finset.card_le_card
  intro a ha
  obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp ha
  exact hm t ht

/-- Occupancy of the return band bounds the normalized count independently
of how long the leg takes or how high it travels. -/
theorem return_contact_count_div_two_pow_le (S : Finset ℕ) (b : ℕ) {x h : ℕ}
    (hu : HasUnboundedOrbit x)
    (hS : ∀ t ∈ S, t ≤ h ∧ 2 * shortcutStep^[t] x ≤ 3 * 2 ^ b) :
    (S.card : ℝ) / (2 : ℝ)^b ≤ (3 * (99 / 50 : ℝ)^10) * (99 / 100 : ℝ)^b := by
  have hs : S ⊆ (Finset.range (h + 1)).filter (fun t => shortcutStep^[t] x < 2 ^ (b + 1)) := by
    intro t ht
    obtain ⟨hclock, hsize⟩ := hS t ht
    have hpow : 0 < (2 : ℕ)^b := by positivity
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩
    rw [pow_succ]
    omega
  have hc := shortcutOrbit_dyadicCount_le_of_oddCountTail
    (injective_shortcutIterates_of_hasUnboundedOrbit hu) shortcutOddCount_high_card_le (h + 1) b
  have hcard : (S.card : ℝ) ≤ (3 * (99 / 50 : ℝ)^10) * (99 / 50 : ℝ)^b :=
    (Nat.cast_le.mpr (Finset.card_le_card hs)).trans hc
  calc
    _ ≤ ((3 * (99 / 50 : ℝ)^10) * (99 / 50 : ℝ)^b) / (2 : ℝ)^b :=
      div_le_div_of_nonneg_right hcard (by positivity)
    _ = _ := by rw [mul_div_assoc, ← div_pow]; norm_num

/-- The per-label reciprocal floors certified by one-step return contacts
are summable on a dyadic ladder, regardless of the chosen clocks. -/
theorem summable_return_contact_counts_on_dyadic_ladder (S : ℕ → Finset ℕ) (x h : ℕ → ℕ)
    (hu : ∀ b, HasUnboundedOrbit (x b))
    (hS : ∀ b t, t ∈ S b → t ≤ h b ∧ 2 * shortcutStep^[t] (x b) ≤ 3 * 2 ^ b) :
    Summable (fun b : ℕ => ((S b).card : ℝ) / (2 : ℝ)^b) := by
  apply Summable.of_nonneg_of_le (fun _ => by positivity)
    (fun b => return_contact_count_div_two_pow_le (S b) b (hu b) (hS b))
  exact (summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 99 / 100)
    (by norm_num : (99 / 100 : ℝ) < 1)).mul_left _

/-- A parent outside an escaping shortcut ray reaches exactly the ray's
odd targets at and after its contact clock. -/
theorem reachesTarget_odd_of_off_ray_shortcut_parent_iff {n a t i : ℕ}
    (hu : HasUnboundedOrbit n) (hoff : ¬shortcutReachesTarget a n)
    (hjoin : shortcutStep a = shortcutStep^[t] n) (hi : Odd (shortcutStep^[i] n)) :
    reachesTarget (shortcutStep^[i] n) a ↔ t ≤ i := by
  rw [← shortcutReachesTarget_iff_reachesTarget_of_odd hi]
  constructor
  · rintro ⟨k, hk⟩
    cases k with
    | zero =>
      exact (hoff ⟨i, by simpa only [iterate_zero_apply] using hk.symm⟩).elim
    | succ k =>
      rw [iterate_succ_apply, hjoin, ← iterate_add_apply] at hk
      have he := injective_shortcutIterates_of_hasUnboundedOrbit hu hk
      omega
  · intro hit
    refine ⟨i - t + 1, ?_⟩
    rw [iterate_succ_apply, hjoin, ← iterate_add_apply, Nat.sub_add_cancel hit]

/-- An off-ray parent bypasses the lower true exit and reaches the upper
one exactly when the minimum from its contact falls between their cutoffs. -/
theorem off_ray_shortcut_parent_visible_between_last_exits
    {n a t i j k R U : ℕ} (hu : HasUnboundedOrbit n) (hoff : ¬shortcutReachesTarget a n)
    (hjoin : shortcutStep a = shortcutStep^[t] n)
    (hi : Odd (shortcutStep^[i] n)) (hj : Odd (shortcutStep^[j] n))
    (hR : shortcutStep^[i] n ≤ R) (hRlast : ∀ d > i, R < shortcutStep^[d] n)
    (hU : shortcutStep^[j] n ≤ U) (hUlast : ∀ d > j, U < shortcutStep^[d] n)
    (htk : t ≤ k) (hmin : ∀ d ≥ t, shortcutStep^[k] n ≤ shortcutStep^[d] n) :
    (reachesTarget (shortcutStep^[j] n) a ∧ ¬reachesTarget (shortcutStep^[i] n) a) ↔
      R < shortcutStep^[k] n ∧ shortcutStep^[k] n ≤ U := by
  have hlower : ¬t ≤ i ↔ R < shortcutStep^[k] n := by
    constructor
    · intro h
      exact hRlast k (by omega)
    · intro hm h
      exact (not_lt_of_ge ((hmin i h).trans hR)) hm
  have hupper : t ≤ j ↔ shortcutStep^[k] n ≤ U := by
    constructor
    · intro h
      exact (hmin j h).trans hU
    · intro hm
      by_contra! h
      exact (not_lt_of_ge hm) (hUlast k (by omega))
  rw [reachesTarget_odd_of_off_ray_shortcut_parent_iff hu hoff hjoin hj,
    reachesTarget_odd_of_off_ray_shortcut_parent_iff hu hoff hjoin hi, hlower, hupper, and_comm]

#print axioms shortcut_odd_unit_parent_of_mod_nine
#print axioms return_odd_unit_parent_mem_alternativeLowLabels
#print axioms card_return_odd_unit_contacts_le_alternativeLowLabels
#print axioms return_contact_count_div_two_pow_le
#print axioms summable_return_contact_counts_on_dyadic_ladder
#print axioms reachesTarget_odd_of_off_ray_shortcut_parent_iff
#print axioms off_ray_shortcut_parent_visible_between_last_exits

end CollatzConjecture
