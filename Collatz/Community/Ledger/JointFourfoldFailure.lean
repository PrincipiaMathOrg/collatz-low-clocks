import Collatz.Ledger.FourfoldSideScarcity
import Collatz.Ledger.ExitBypassLanding

/-! # The joint failed-landing budget of full alternate arms (HV03)

For an unbounded ordinary orbit `r`, a cutoff `M` and a finite set `S` of
exponent-one odd edges, `jointArmFailure r M S n` says that the start `n` has
no odd iterate at most `M` and enters one of the full alternate arms
`4 * collatzStep^[i+2] r`, `i ∈ S`.

The file proves the exact structure of that event:

* an arm with no visitor at most `M` lies entirely inside the failed-landing
  event (`firstOddLanding_none_of_arm_without_low_visitor`);
* hence the joint fraction is squeezed between the mass of the arms without a
  low visitor and the mass of all selected arms, with equality when no selected
  arm has a low visitor;
* the joint fraction replaces the global failed-landing fraction in the
  scarcity count of large arms;
* it is bounded by the predecessor mass gained by the orbit across the index
  window, and joint fractions of disjoint windows add up to at most one global
  failed-landing fraction;
* the mass of an arm (plus its two entry starts) is exactly the sum of the
  first-landing cells at the arm's own height `z` over the odd labels at most
  `z` that reach `z` and miss `p`; with the uniform first-landing floor as an
  explicit hypothesis this gives the lower bound `c / z` for every arm and a
  reciprocal-occupation lower bound for the joint fraction.
-/

namespace CollatzConjecture
namespace JointFourfoldFailure

open Filter Function

/-- The start `n` never lands on an odd value at most `M` and enters one of the
selected full alternate arms of the orbit of `r`. -/
def jointArmFailure (r M : ℕ) (S : Finset ℕ) (n : ℕ) : Prop :=
  firstOddLanding M n = none ∧ ∃ i ∈ S, reachesTarget (4 * collatzStep^[i+2] r) n

/-- A failed landing means that every odd iterate exceeds the cutoff. -/
theorem firstOddLanding_eq_none_iff {R x : ℕ} :
    firstOddLanding R x = none ↔ ∀ i, Odd (collatzStep^[i] x) → R < collatzStep^[i] x := by
  classical
  constructor
  · intro h i ho
    by_contra hle
    have hex : ∃ i, collatzStep^[i] x ≤ R ∧ Odd (collatzStep^[i] x) := ⟨i, not_lt.mp hle, ho⟩
    simp [firstOddLanding, hex] at h
  · intro h
    have hne : ¬∃ i, collatzStep^[i] x ≤ R ∧ Odd (collatzStep^[i] x) := by
      rintro ⟨i, hle, ho⟩
      exact (not_lt_of_ge hle) (h i ho)
    simp [firstOddLanding, hne]

/-- Failure at a cutoff persists at every smaller cutoff. -/
theorem firstOddLanding_none_mono {M M' x : ℕ} (h : M ≤ M')
    (hx : firstOddLanding M' x = none) : firstOddLanding M x = none := by
  rw [firstOddLanding_eq_none_iff] at hx ⊢
  exact fun i ho => lt_of_le_of_lt h (hx i ho)

private theorem step_of_odd {x : ℕ} (h : Odd x) : collatzStep x = 3*x+1 := by
  unfold collatzStep
  rw [ite_eq_right (Nat.not_even_iff_odd.mpr h)]

private theorem step_of_even {x : ℕ} (h : Even x) : collatzStep x = x/2 := by
  unfold collatzStep
  rw [ite_eq_left h]

private theorem step_double (x : ℕ) : collatzStep (2*x) = x := by
  rw [step_of_even (even_two_mul x)]
  omega

private theorem two_steps_fourfold (z : ℕ) : collatzStep^[2] (4*z) = z := by
  have h4 : collatzStep (4*z) = 2*z := by
    rw [show 4*z = 2*(2*z) by omega]
    exact step_double (2*z)
  show collatzStep (collatzStep (4*z)) = z
  rw [h4, step_double]

private theorem fourfold_tail_above {z M : ℕ} (h : ∀ t, M < collatzStep^[t] z) :
    ∀ t, M < collatzStep^[t] (4*z) := by
  have hz : M < z := by simpa using h 0
  intro t
  by_cases h0 : t = 0
  · subst h0
    simpa using (by omega : M < 4*z)
  by_cases h1 : t = 1
  · subst h1
    rw [iterate_one, show 4*z = 2*(2*z) by omega, step_double]
    omega
  obtain ⟨s, rfl⟩ : ∃ s, t = s + 2 := ⟨t-2, by omega⟩
  rw [iterate_add_apply, two_steps_fourfold]
  exact h s

private theorem reaches_later {r n i j : ℕ} (hn : reachesTarget (collatzStep^[i] r) n)
    (hij : i ≤ j) : reachesTarget (collatzStep^[j] r) n := by
  obtain ⟨k, hk⟩ := hn
  exact ⟨j-i+k, by rw [iterate_add_apply, hk, ← iterate_add_apply, Nat.sub_add_cancel hij]⟩

private theorem edge_eq {r i : ℕ} (hp : Odd (collatzStep^[i] r)) :
    3 * collatzStep^[i] r + 1 = 2 * collatzStep^[i+2] r := by
  have hnext : collatzStep^[i+1] r = 3 * collatzStep^[i] r + 1 := by
    rw [iterate_succ_apply', step_of_odd hp]
  have heven : Even (collatzStep^[i+1] r) := by
    rw [hnext]
    obtain ⟨k, hk⟩ := hp
    exact ⟨3*k+2, by omega⟩
  have hnext₂ : collatzStep^[i+2] r = collatzStep^[i+1] r / 2 := by
    rw [show i+2 = (i+1)+1 from rfl, iterate_succ_apply', step_of_even heven]
  obtain ⟨k, hk⟩ := heven
  omega

private theorem tail_nonperiodic {r : ℕ} (hescape : ∀ B, ∃ j, B < collatzStep^[j] r) (i : ℕ)
    (k : ℕ) (hk : k > 0) : collatzStep^[k] (collatzStep^[i] r) ≠ collatzStep^[i] r := by
  intro hret
  rw [← iterate_add_apply] at hret
  obtain ⟨B, hB⟩ := orbit_bounded_of_repeat (show i < k+i by omega) hret.symm
  obtain ⟨j, hj⟩ := hescape B
  exact (not_lt_of_ge (hB j)) hj

/-- A start in the full alternate arm reaches the high side of the edge and
misses its low side. -/
theorem arm_reaches_and_bypasses {r n i : ℕ}
    (hescape : ∀ B, ∃ j, B < collatzStep^[j] r)
    (hp : Odd (collatzStep^[i] r)) (hz : Odd (collatzStep^[i+2] r))
    (h : reachesTarget (4 * collatzStep^[i+2] r) n) :
    reachesTarget (collatzStep^[i+2] r) n ∧ ¬reachesTarget (collatzStep^[i] r) n :=
  (ordinary_bypass_iff_fourfold_branch_or_entry hp hz (edge_eq hp)
    (tail_nonperiodic hescape (i+2))).2 (Or.inl h)

/-- **Containment.** If the tail of the orbit beyond an edge stays above `M`
and no start at most `M` enters the full alternate arm, then every start in
that arm fails to land at `M`. -/
theorem firstOddLanding_none_of_arm_without_low_visitor {r M i n : ℕ}
    (hhigh : ∀ t, M < collatzStep^[t] (collatzStep^[i+2] r))
    (hno : ∀ a ≤ M, ¬reachesTarget (4 * collatzStep^[i+2] r) a)
    (hn : reachesTarget (4 * collatzStep^[i+2] r) n) : firstOddLanding M n = none := by
  rw [firstOddLanding_eq_none_iff]
  intro t _
  obtain ⟨j, hj⟩ := hn
  by_contra hle
  have hle' : collatzStep^[t] n ≤ M := not_lt.mp hle
  rcases le_or_gt t j with htj | hjt
  · exact hno _ hle' ⟨j - t, by rw [← iterate_add_apply, Nat.sub_add_cancel htj, hj]⟩
  · have hT := fourfold_tail_above hhigh (t - j)
    rw [← hj, ← iterate_add_apply, Nat.sub_add_cancel hjt.le] at hT
    exact hle hT

/-- The union bound for finite-sample fractions. -/
theorem positiveStartsFraction_exists_le_sum (S : Finset ℕ) (A : ℕ → ℕ → Prop) (N : ℕ) :
    positiveStartsFraction (fun n => ∃ i ∈ S, A i n) N ≤
      ∑ i ∈ S, positiveStartsFraction (A i) N := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [positiveStartsFraction]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, positiveStartsFraction_inter_add_inter_not
      (fun n => ∃ i ∈ insert a s, A i n) (A a) N]
    have h1 := positiveStartsFraction_mono
      (P := fun n => (∃ i ∈ insert a s, A i n) ∧ A a n) (Q := A a) (fun n h => h.2) N
    have h2 := positiveStartsFraction_mono
      (P := fun n => (∃ i ∈ insert a s, A i n) ∧ ¬A a n)
      (Q := fun n => ∃ i ∈ s, A i n) (fun n h => by
        obtain ⟨⟨i, hi, hA⟩, hna⟩ := h
        rcases Finset.mem_insert.mp hi with hia | his
        · rw [hia] at hA
          exact (hna hA).elim
        · exact ⟨i, his, hA⟩) N
    linarith only [h1, h2, ih]

/-- The joint fraction is at most the global failed-landing fraction. -/
theorem joint_le_failure (r M : ℕ) (S : Finset ℕ) (N : ℕ) :
    positiveStartsFraction (jointArmFailure r M S) N ≤
      positiveStartsFraction (fun n => firstOddLanding M n = none) N :=
  positiveStartsFraction_mono (fun _ h => h.1) N

/-- The joint fraction is at most the total mass of the selected arms. -/
theorem joint_le_sum_arms (r M : ℕ) (S : Finset ℕ) (N : ℕ) :
    positiveStartsFraction (jointArmFailure r M S) N ≤
      ∑ i ∈ S, predecessorFraction (4 * collatzStep^[i+2] r) N := by
  refine (positiveStartsFraction_mono (Q := fun n => ∃ i ∈ S,
    reachesTarget (4 * collatzStep^[i+2] r) n) (fun _ h => h.2) N).trans ?_
  exact positiveStartsFraction_exists_le_sum S
    (fun i n => reachesTarget (4 * collatzStep^[i+2] r) n) N

/-- The joint fraction decreases as the cutoff grows. -/
theorem joint_antitone_cutoff {M M' : ℕ} (h : M ≤ M') (r : ℕ) (S : Finset ℕ) (N : ℕ) :
    positiveStartsFraction (jointArmFailure r M' S) N ≤
      positiveStartsFraction (jointArmFailure r M S) N :=
  positiveStartsFraction_mono (fun _ hn => ⟨firstOddLanding_none_mono h hn.1, hn.2⟩) N

/-- **Lower bound.** The arms without a visitor at most `M` contribute their
entire mass to the joint fraction. -/
theorem sum_arms_without_low_visitor_le_joint {r M : ℕ}
    (hescape : ∀ B, ∃ j, B < collatzStep^[j] r) (S U : Finset ℕ) (hUS : U ⊆ S)
    (hodd : ∀ i ∈ U, Odd (collatzStep^[i] r) ∧ Odd (collatzStep^[i+2] r))
    (hhigh : ∀ i ∈ U, ∀ t, M < collatzStep^[t] (collatzStep^[i+2] r))
    (hno : ∀ i ∈ U, ∀ a ≤ M, ¬reachesTarget (4 * collatzStep^[i+2] r) a) (N : ℕ) :
    (∑ i ∈ U, predecessorFraction (4 * collatzStep^[i+2] r) N) ≤
      positiveStartsFraction (jointArmFailure r M S) N := by
  apply sum_positiveStartsFractions_le_of_disjoint U
    (fun i n => reachesTarget (4 * collatzStep^[i+2] r) n) (jointArmFailure r M S)
  · intro n i hi hA
    exact ⟨firstOddLanding_none_of_arm_without_low_visitor (hhigh i hi) (hno i hi) hA,
      i, hUS hi, hA⟩
  · intro n i j hi hj hnI hnJ
    exact ordinary_fourfold_arm_index_eq hescape (hodd i hi) (hodd j hj) hnI hnJ

/-- **Exactness.** If no selected arm has a visitor at most `M`, the joint
fraction is the total mass of the selected arms: landing failure is implied by
arm membership and carries no further information. -/
theorem joint_eq_sum_arms_of_no_low_visitors {r M : ℕ}
    (hescape : ∀ B, ∃ j, B < collatzStep^[j] r) (S : Finset ℕ)
    (hodd : ∀ i ∈ S, Odd (collatzStep^[i] r) ∧ Odd (collatzStep^[i+2] r))
    (hhigh : ∀ i ∈ S, ∀ t, M < collatzStep^[t] (collatzStep^[i+2] r))
    (hno : ∀ i ∈ S, ∀ a ≤ M, ¬reachesTarget (4 * collatzStep^[i+2] r) a) (N : ℕ) :
    positiveStartsFraction (jointArmFailure r M S) N =
      ∑ i ∈ S, predecessorFraction (4 * collatzStep^[i+2] r) N :=
  le_antisymm (joint_le_sum_arms r M S N)
    (sum_arms_without_low_visitor_le_joint hescape S S (Finset.Subset.refl S) hodd hhigh hno N)

/-- **The joint budget in the scarcity count.** Large full arms above a common
cutoff consume distinct low orbit minima or the joint failed-landing fraction
of those same arms. -/
theorem card_large_fourfold_arms_le_minima_add_joint {r M N : ℕ}
    (hescape : ∀ B, ∃ j, B < collatzStep^[j] r) (S : Finset ℕ)
    (hodd : ∀ i ∈ S, Odd (collatzStep^[i] r) ∧ Odd (collatzStep^[i+2] r))
    (hhigh : ∀ i ∈ S, ∀ t, M < collatzStep^[t] (collatzStep^[i+2] r))
    {ε : ℝ} (hε : 0 < ε)
    (hlarge : ∀ i ∈ S, ε ≤ predecessorFraction (4 * collatzStep^[i+2] r) N) :
    (S.card : ℝ) ≤ (ordinaryOrbitMinimaUpTo M).card +
      positiveStartsFraction (jointArmFailure r M S) N / ε := by
  classical
  have hsmall := card_fourfold_arms_le_minima_of_low_visitors hescape
    (S.filter (fun i => ∃ a ≤ M, reachesTarget (4 * collatzStep^[i+2] r) a))
    (fun i hi => hodd i (Finset.mem_filter.mp hi).1)
    (fun i hi => hhigh i (Finset.mem_filter.mp hi).1)
    (fun i hi => (Finset.mem_filter.mp hi).2)
  have hsum := sum_arms_without_low_visitor_le_joint hescape S
    (S.filter (fun i => ¬∃ a ≤ M, reachesTarget (4 * collatzStep^[i+2] r) a))
    (Finset.filter_subset _ S)
    (fun i hi => hodd i (Finset.mem_filter.mp hi).1)
    (fun i hi => hhigh i (Finset.mem_filter.mp hi).1)
    (fun i hi a ha hreach => (Finset.mem_filter.mp hi).2 ⟨a, ha, hreach⟩) N
  have hu : (((S.filter (fun i => ¬∃ a ≤ M,
      reachesTarget (4 * collatzStep^[i+2] r) a)).card : ℕ) : ℝ) ≤
      positiveStartsFraction (jointArmFailure r M S) N / ε := by
    apply (le_div_iff₀ hε).2
    calc
      _ = ∑ _i ∈ S.filter (fun i => ¬∃ a ≤ M,
          reachesTarget (4 * collatzStep^[i+2] r) a), ε := by simp
      _ ≤ ∑ i ∈ S.filter (fun i => ¬∃ a ≤ M,
          reachesTarget (4 * collatzStep^[i+2] r) a),
          predecessorFraction (4 * collatzStep^[i+2] r) N :=
        Finset.sum_le_sum (fun i hi => hlarge i (Finset.mem_filter.mp hi).1)
      _ ≤ _ := hsum
  have hpartition : (((S.filter (fun i => ∃ a ≤ M,
      reachesTarget (4 * collatzStep^[i+2] r) a)).card : ℕ) : ℝ) +
      (((S.filter (fun i => ¬∃ a ≤ M,
      reachesTarget (4 * collatzStep^[i+2] r) a)).card : ℕ) : ℝ) = S.card := by
    exact_mod_cast (Finset.card_filter_add_card_filter_not (s := S)
      (fun i => ∃ a ≤ M, reachesTarget (4 * collatzStep^[i+2] r) a))
  have hsmall' : (((S.filter (fun i => ∃ a ≤ M,
      reachesTarget (4 * collatzStep^[i+2] r) a)).card : ℕ) : ℝ) ≤
      (ordinaryOrbitMinimaUpTo M).card := by
    exact_mod_cast hsmall
  linarith only [hsmall', hu, hpartition]

/-- **Window gain.** The arms attached at indices in `[i₀, j₁ - 2]` have total
mass at most the predecessor mass gained by the orbit between its states at
`i₀` and `j₁`. -/
theorem sum_arms_le_window_gain {r : ℕ}
    (hescape : ∀ B, ∃ j, B < collatzStep^[j] r) (S : Finset ℕ)
    (hodd : ∀ i ∈ S, Odd (collatzStep^[i] r) ∧ Odd (collatzStep^[i+2] r))
    {i₀ j₁ : ℕ} (hlo : ∀ i ∈ S, i₀ ≤ i) (hhi : ∀ i ∈ S, i+2 ≤ j₁) (hij : i₀ ≤ j₁) (N : ℕ) :
    (∑ i ∈ S, predecessorFraction (4 * collatzStep^[i+2] r) N) ≤
      predecessorFraction (collatzStep^[j₁] r) N - predecessorFraction (collatzStep^[i₀] r) N := by
  rw [predecessorFraction_sub_eq_addedPredecessors
    (show reachesTarget (collatzStep^[j₁] r) (collatzStep^[i₀] r) from
      ⟨j₁ - i₀, by rw [← iterate_add_apply, Nat.sub_add_cancel hij]⟩) N]
  apply sum_positiveStartsFractions_le_of_disjoint S
    (fun i n => reachesTarget (4 * collatzStep^[i+2] r) n)
  · intro n i hi hA
    obtain ⟨hreach, hmiss⟩ := arm_reaches_and_bypasses hescape (hodd i hi).1 (hodd i hi).2 hA
    exact ⟨reaches_later hreach (hhi i hi), fun h => hmiss (reaches_later h (hlo i hi))⟩
  · intro n i j hi hj hnI hnJ
    exact ordinary_fourfold_arm_index_eq hescape (hodd i hi) (hodd j hj) hnI hnJ

/-- The joint fraction of a window is at most the predecessor mass gained by
the orbit across that window. -/
theorem joint_le_window_gain {r : ℕ}
    (hescape : ∀ B, ∃ j, B < collatzStep^[j] r) (M : ℕ) (S : Finset ℕ)
    (hodd : ∀ i ∈ S, Odd (collatzStep^[i] r) ∧ Odd (collatzStep^[i+2] r))
    {i₀ j₁ : ℕ} (hlo : ∀ i ∈ S, i₀ ≤ i) (hhi : ∀ i ∈ S, i+2 ≤ j₁) (hij : i₀ ≤ j₁) (N : ℕ) :
    positiveStartsFraction (jointArmFailure r M S) N ≤
      predecessorFraction (collatzStep^[j₁] r) N - predecessorFraction (collatzStep^[i₀] r) N :=
  (joint_le_sum_arms r M S N).trans (sum_arms_le_window_gain hescape S hodd hlo hhi hij N)

/-- **Disjoint windows share one failure budget.** The joint fractions of
pairwise disjoint index windows, each at its own cutoff at least `M`, add up to
at most the global failed-landing fraction at `M`. -/
theorem sum_joint_windows_le_failure {r M : ℕ}
    (hescape : ∀ B, ∃ j, B < collatzStep^[j] r) (K : Finset ℕ) (W : ℕ → Finset ℕ)
    (Mk : ℕ → ℕ)
    (hodd : ∀ k ∈ K, ∀ i ∈ W k, Odd (collatzStep^[i] r) ∧ Odd (collatzStep^[i+2] r))
    (hdisj : ∀ k ∈ K, ∀ l ∈ K, ∀ i, i ∈ W k → i ∈ W l → k = l)
    (hM : ∀ k ∈ K, M ≤ Mk k) (N : ℕ) :
    (∑ k ∈ K, positiveStartsFraction (jointArmFailure r (Mk k) (W k)) N) ≤
      positiveStartsFraction (fun n => firstOddLanding M n = none) N := by
  apply sum_positiveStartsFractions_le_of_disjoint K
    (fun k n => jointArmFailure r (Mk k) (W k) n)
  · intro n k hk h
    exact firstOddLanding_none_mono (hM k hk) h.1
  · intro n k l hk hl hnk hnl
    obtain ⟨_, i, hi, hAi⟩ := hnk
    obtain ⟨_, j, hj, hAj⟩ := hnl
    have hEq : i = j :=
      ordinary_fourfold_arm_index_eq hescape (hodd k hk i hi) (hodd l hl j hj) hAi hAj
    rw [← hEq] at hj
    exact hdisj k hk l hl i hi hj

/-! ## Arms as first-landing cells at their own height -/

/-- A successful first landing is the first odd iterate at most the cutoff. -/
theorem firstOddLanding_eq_some_iff {R x a : ℕ} :
    firstOddLanding R x = some a ↔ ∃ t, collatzStep^[t] x = a ∧ a ≤ R ∧ Odd a ∧
      ∀ s < t, ¬(collatzStep^[s] x ≤ R ∧ Odd (collatzStep^[s] x)) := by
  classical
  have forward : ∀ b, firstOddLanding R x = some b →
      ∃ t, collatzStep^[t] x = b ∧ b ≤ R ∧ Odd b ∧
        ∀ s < t, ¬(collatzStep^[s] x ≤ R ∧ Odd (collatzStep^[s] x)) := by
    intro b hb
    by_cases hex : ∃ i, collatzStep^[i] x ≤ R ∧ Odd (collatzStep^[i] x)
    · simp only [firstOddLanding, dite_eq_left hex, Option.some.injEq] at hb
      subst hb
      exact ⟨Nat.find hex, rfl, (Nat.find_spec hex).1, (Nat.find_spec hex).2,
        fun s hs => Nat.find_min hex hs⟩
    · simp [firstOddLanding, hex] at hb
  constructor
  · exact forward a
  · rintro ⟨t, ht, haR, hao, hmin⟩
    cases hb : firstOddLanding R x with
    | none =>
      rw [firstOddLanding_eq_none_iff] at hb
      have hlt := hb t (by rw [ht]; exact hao)
      rw [ht] at hlt
      exact absurd hlt (not_lt.mpr haR)
    | some b =>
      obtain ⟨t', ht', hbR, hbo, hmin'⟩ := forward b hb
      have htt : t' = t := by
        apply le_antisymm
        · by_contra hlt
          exact hmin' t (not_le.mp hlt) (by rw [ht]; exact ⟨haR, hao⟩)
        · by_contra hlt
          exact hmin t' (not_le.mp hlt) (by rw [ht']; exact ⟨hbR, hbo⟩)
      rw [← ht', htt, ht]

/-- **Own-height landing.** For odd `p ≤ z` with `z` odd, a start reaches `z`
and misses `p` exactly when its first odd landing at cutoff `z` is a label
that itself reaches `z` and misses `p`. No tail hypothesis is needed. -/
theorem bypass_iff_ownHeight_landing {p z n : ℕ} (hp : Odd p) (hz : Odd z) (hpz : p ≤ z) :
    (reachesTarget z n ∧ ¬reachesTarget p n) ↔
      ∃ a, firstOddLanding z n = some a ∧ reachesTarget z a ∧ ¬reachesTarget p a := by
  constructor
  · rintro ⟨⟨t₀, ht₀⟩, hmiss⟩
    cases h : firstOddLanding z n with
    | none =>
      rw [firstOddLanding_eq_none_iff] at h
      have hlt := h t₀ (by rw [ht₀]; exact hz)
      rw [ht₀] at hlt
      exact absurd hlt (lt_irrefl z)
    | some a =>
      obtain ⟨t, ht, _, _, hmin⟩ := firstOddLanding_eq_some_iff.mp h
      have htt : t ≤ t₀ := by
        by_contra hlt
        exact hmin t₀ (not_le.mp hlt) (by rw [ht₀]; exact ⟨le_refl z, hz⟩)
      refine ⟨a, rfl,
        ⟨t₀ - t, by rw [← ht, ← iterate_add_apply, Nat.sub_add_cancel htt, ht₀]⟩, ?_⟩
      rintro ⟨s, hs⟩
      exact hmiss ⟨s + t, by rw [iterate_add_apply, ht, hs]⟩
  · rintro ⟨a, ha, ⟨d, hd⟩, hap⟩
    obtain ⟨t, ht, _, _, hmin⟩ := firstOddLanding_eq_some_iff.mp ha
    refine ⟨⟨d + t, by rw [iterate_add_apply, ht, hd]⟩, ?_⟩
    rintro ⟨s, hs⟩
    rcases lt_or_ge s t with hst | hts
    · exact hmin s hst (by rw [hs]; exact ⟨hpz, hp⟩)
    · exact hap ⟨s - t, by rw [← ht, ← iterate_add_apply, Nat.sub_add_cancel hts, hs]⟩

private theorem mem_labels {M x y a : ℕ} :
    a ∈ bypassLandingLabels M x y ↔
      a ≤ M ∧ Odd a ∧ reachesTarget y a ∧ ¬reachesTarget x a := by
  classical
  simp [bypassLandingLabels]

private theorem label_iff {p z n : ℕ} (hp : Odd p) (hz : Odd z) (hpz : p ≤ z) :
    (reachesTarget z n ∧ ¬reachesTarget p n) ↔
      (firstOddLanding z n).getD 0 ∈ bypassLandingLabels z p z := by
  rw [bypass_iff_ownHeight_landing hp hz hpz]
  constructor
  · rintro ⟨a, ha, haz, hap⟩
    rw [ha]
    exact mem_labels.mpr
      ⟨(firstOddLanding_some_spec ha).1, (firstOddLanding_some_spec ha).2.1, haz, hap⟩
  · intro hmem
    cases h : firstOddLanding z n with
    | none =>
      rw [h] at hmem
      have h0 : (0 : ℕ) ∈ bypassLandingLabels z p z := hmem
      exact absurd (mem_labels.mp h0).2.1 (by decide)
    | some a =>
      rw [h] at hmem
      have ha : a ∈ bypassLandingLabels z p z := hmem
      exact ⟨a, rfl, (mem_labels.mp ha).2.2⟩

/-- The gain from `p` to `z` is the fraction of starts whose own-height landing
label lies in `bypassLandingLabels z p z`; there is no failure term. -/
theorem gain_eq_ownHeight_label_fraction {p z : ℕ} (hp : Odd p) (hz : Odd z) (hpz : p ≤ z)
    (hreach : reachesTarget z p) (N : ℕ) :
    predecessorFraction z N - predecessorFraction p N =
      positiveStartsFraction
        (fun n => (firstOddLanding z n).getD 0 ∈ bypassLandingLabels z p z) N := by
  rw [predecessorFraction_sub_eq_addedPredecessors hreach N]
  apply le_antisymm
  · exact positiveStartsFraction_mono (fun n => (label_iff hp hz hpz).mp) N
  · exact positiveStartsFraction_mono (fun n => (label_iff hp hz hpz).mpr) N

/-- Any set of own-height bypass labels contributes its cells to the gain. -/
theorem sum_ownHeight_cells_le_gain {p z : ℕ} (hp : Odd p) (hz : Odd z) (hpz : p ≤ z)
    (hreach : reachesTarget z p) (B : Finset ℕ) (hB : B ⊆ bypassLandingLabels z p z) (N : ℕ) :
    (∑ a ∈ B, positiveStartsFraction (fun n => firstOddLanding z n = some a) N) ≤
      predecessorFraction z N - predecessorFraction p N := by
  rw [predecessorFraction_sub_eq_addedPredecessors hreach N]
  apply sum_firstOddLandingFractions_le B
  intro n a ha hn
  exact (bypass_iff_ownHeight_landing hp hz hpz).mpr ⟨a, hn, (mem_labels.mp (hB ha)).2.2⟩

/-- **Exact cell decomposition.** The gain from `p` to `z` is the sum of the
first-landing cells at cutoff `z` over the odd labels at most `z` that reach
`z` and miss `p`. -/
theorem gain_eq_sum_ownHeight_cells {p z : ℕ} (hp : Odd p) (hz : Odd z) (hpz : p ≤ z)
    (hreach : reachesTarget z p) (N : ℕ) :
    predecessorFraction z N - predecessorFraction p N =
      ∑ a ∈ bypassLandingLabels z p z,
        positiveStartsFraction (fun n => firstOddLanding z n = some a) N := by
  apply le_antisymm
  · rw [gain_eq_ownHeight_label_fraction hp hz hpz hreach N]
    refine (positiveStartsFraction_mono (Q := fun n => ∃ a ∈ bypassLandingLabels z p z,
      firstOddLanding z n = some a) (fun n hn => ?_) N).trans
      (positiveStartsFraction_exists_le_sum (bypassLandingLabels z p z)
        (fun a n => firstOddLanding z n = some a) N)
    have hn' : (firstOddLanding z n).getD 0 ∈ bypassLandingLabels z p z := hn
    cases h : firstOddLanding z n with
    | none =>
      rw [h] at hn'
      have h0 : (0 : ℕ) ∈ bypassLandingLabels z p z := hn'
      exact absurd (mem_labels.mp h0).2.1 (by decide)
    | some a =>
      rw [h] at hn'
      have ha : a ∈ bypassLandingLabels z p z := hn'
      exact ⟨a, ha, rfl⟩
  · exact sum_ownHeight_cells_le_gain hp hz hpz hreach _ (Finset.Subset.refl _) N

/-- **The full alternate arm as own-height cells.** At an exponent-one odd edge
`p ↦ z` of an unbounded orbit, the mass of the arm `4z` plus the two entry
starts equals the sum of the first-landing cells at cutoff `z` over the odd
labels at most `z` that reach `z` and miss `p`. -/
theorem fourfold_arm_add_entry_eq_sum_ownHeight_cells {r i : ℕ}
    (hescape : ∀ B, ∃ j, B < collatzStep^[j] r)
    (hp : Odd (collatzStep^[i] r)) (hz : Odd (collatzStep^[i+2] r)) (N : ℕ) :
    predecessorFraction (4 * collatzStep^[i+2] r) N +
        positiveStartsFraction
          (fun n => n = collatzStep^[i+2] r ∨ n = 2 * collatzStep^[i+2] r) N =
      ∑ a ∈ bypassLandingLabels (collatzStep^[i+2] r) (collatzStep^[i] r) (collatzStep^[i+2] r),
        positiveStartsFraction (fun n => firstOddLanding (collatzStep^[i+2] r) n = some a) N := by
  have heq := edge_eq hp
  have hreach : reachesTarget (collatzStep^[i+2] r) (collatzStep^[i] r) :=
    ⟨2, by rw [← iterate_add_apply collatzStep 2 i, Nat.add_comm 2 i]⟩
  have h1 := ordinary_predecessorFraction_gain_eq_fourfold_branch_add_entry hp hz heq
    (tail_nonperiodic hescape (i+2)) N
  have h2 := gain_eq_sum_ownHeight_cells hp hz (by omega) hreach N
  exact h1.symm.trans h2

/-- **Reciprocal floor.** Under the uniform first-landing floor, every full
alternate arm at an exponent-one odd edge of an unbounded orbit has mass at
least `c / z` up to its two entry starts, eventually in the sample size. -/
theorem ownHeight_floor_le_fourfold_arm (hfloor : UniformLowLandingLowerBound) :
    ∃ c : ℝ, 0 < c ∧ ∀ r i : ℕ, (∀ B, ∃ j, B < collatzStep^[j] r) →
      Odd (collatzStep^[i] r) → Odd (collatzStep^[i+2] r) →
      ∀ᶠ N in atTop, c / (collatzStep^[i+2] r : ℝ) ≤
        predecessorFraction (4 * collatzStep^[i+2] r) N +
          positiveStartsFraction
            (fun n => n = collatzStep^[i+2] r ∨ n = 2 * collatzStep^[i+2] r) N := by
  obtain ⟨c, hc, hAtoms⟩ := hfloor
  refine ⟨c, hc, fun r i hescape hp hz => ?_⟩
  have heq := edge_eq hp
  have hzpos : 0 < collatzStep^[i+2] r := hz.pos
  have hunit : ¬3 ∣ collatzStep^[i+2] r := by
    rintro ⟨k, hk⟩
    omega
  have hreach : reachesTarget (collatzStep^[i+2] r) (collatzStep^[i] r) :=
    ⟨2, by rw [← iterate_add_apply collatzStep 2 i, Nat.add_comm 2 i]⟩
  have hmem : collatzStep^[i+2] r ∈ bypassLandingLabels (collatzStep^[i+2] r)
      (collatzStep^[i] r) (collatzStep^[i+2] r) := by
    refine mem_labels.mpr ⟨le_refl _, hz, ⟨0, rfl⟩, ?_⟩
    rintro ⟨s, hs⟩
    exact tail_nonperiodic hescape (i+2) (2+s) (by omega)
      (by rw [iterate_add_apply collatzStep 2 s, hs, ← iterate_add_apply collatzStep 2 i,
        Nat.add_comm 2 i])
  filter_upwards [hAtoms _ hzpos] with N hN
  have hcell := hN _ hzpos (le_refl _) hz hunit
  have hsum := sum_ownHeight_cells_le_gain hp hz (by omega) hreach
    {collatzStep^[i+2] r} (Finset.singleton_subset_iff.mpr hmem) N
  rw [Finset.sum_singleton] at hsum
  have hgain := ordinary_predecessorFraction_gain_eq_fourfold_branch_add_entry hp hz heq
    (tail_nonperiodic hescape (i+2)) N
  linarith only [hcell, hsum, hgain]

/-- **Reciprocal occupation is a lower bound for the joint fraction.** Under
the uniform first-landing floor, the joint failed-landing fraction of a window
is eventually at least `c` times the sum of `1 / z_i` over its arms without a
visitor at most `M`, up to the entry starts. -/
theorem floor_sum_le_joint (hfloor : UniformLowLandingLowerBound) :
    ∃ c : ℝ, 0 < c ∧ ∀ (r M : ℕ) (S U : Finset ℕ), (∀ B, ∃ j, B < collatzStep^[j] r) →
      U ⊆ S →
      (∀ i ∈ U, Odd (collatzStep^[i] r) ∧ Odd (collatzStep^[i+2] r)) →
      (∀ i ∈ U, ∀ t, M < collatzStep^[t] (collatzStep^[i+2] r)) →
      (∀ i ∈ U, ∀ a ≤ M, ¬reachesTarget (4 * collatzStep^[i+2] r) a) →
      ∀ᶠ N in atTop, (∑ i ∈ U, c / (collatzStep^[i+2] r : ℝ)) ≤
        positiveStartsFraction (jointArmFailure r M S) N +
          ∑ i ∈ U, positiveStartsFraction
            (fun n => n = collatzStep^[i+2] r ∨ n = 2 * collatzStep^[i+2] r) N := by
  obtain ⟨c, hc, hfl⟩ := ownHeight_floor_le_fourfold_arm hfloor
  refine ⟨c, hc, fun r M S U hescape hUS hodd hhigh hno => ?_⟩
  have hall : ∀ᶠ N in atTop, ∀ i ∈ U, c / (collatzStep^[i+2] r : ℝ) ≤
      predecessorFraction (4 * collatzStep^[i+2] r) N +
        positiveStartsFraction
          (fun n => n = collatzStep^[i+2] r ∨ n = 2 * collatzStep^[i+2] r) N :=
    (eventually_all_finset U).mpr
      (fun i hi => hfl r i hescape (hodd i hi).1 (hodd i hi).2)
  filter_upwards [hall] with N hN
  have h1 := Finset.sum_le_sum hN
  rw [Finset.sum_add_distrib] at h1
  have h2 := sum_arms_without_low_visitor_le_joint hescape S U hUS hodd hhigh hno N
  linarith only [h1, h2]

/-- The no-divergence criterion with the joint budget: for every unbounded
orbit it suffices to exhibit one sample size at which the selected large arms
outnumber the parity bound for low minima plus their own joint failed-landing
fraction divided by the arm floor. -/
theorem noDivergentOrbit_of_many_large_fourfold_arms_joint
    (hArms : ∀ r : ℕ, 0 < r → (∀ B, ∃ j, B < collatzStep^[j] r) →
      ∃ (M m N : ℕ) (S : Finset ℕ) (ε : ℝ), 0 < m ∧ M < 2^(10*m) ∧ 0 < ε ∧
        (∀ i ∈ S, Odd (collatzStep^[i] r) ∧ Odd (collatzStep^[i+2] r)) ∧
        (∀ i ∈ S, ∀ t, M < collatzStep^[t] (collatzStep^[i+2] r)) ∧
        (∀ i ∈ S, ε ≤ predecessorFraction (4 * collatzStep^[i+2] r) N) ∧
        (7 * (243/32 : ℝ)^m + 1 + (2 : ℝ)^(10*m) * (3125/3456 : ℝ)^m +
          positiveStartsFraction (jointArmFailure r M S) N / ε < (S.card : ℝ))) :
    NoDivergentOrbit := by
  intro r hr
  by_contra! hescape
  obtain ⟨M, m, N, S, ε, hm, hM, hε, hodd, hhigh, hlarge, hcard⟩ := hArms r hr hescape
  have hcount := card_large_fourfold_arms_le_minima_add_joint hescape S hodd hhigh hε hlarge
  have hmin := card_ordinaryOrbitMinimaUpTo_le_parity_tail hm hM
  linarith only [hcard, hcount, hmin]

end JointFourfoldFailure
end CollatzConjecture
