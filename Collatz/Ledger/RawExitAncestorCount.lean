import Collatz.Ledger.LastExit
import Collatz.Ledger.MazurPredecessorDensity

/-! # Raw odd-ancestor counts at cofinal last exits -/

namespace CollatzConjecture

open Function

/-- Odd starts among all positive starts up to `N` that reach the target. -/
noncomputable def oddPredecessorFraction (a N : ℕ) : ℝ :=
  positiveStartsFraction (fun n => Odd n ∧ reachesTarget a n) N

private theorem exists_two_pow_mul_odd {n : ℕ} (hn : 0 < n) :
    ∃ k u : ℕ, Odd u ∧ n = 2 ^ k * u := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases h : Odd n
    · exact ⟨0, n, h, by simp⟩
    · have he : Even n := Nat.not_odd_iff_even.mp h
      rw [Nat.even_iff] at he
      obtain ⟨k, u, hu, hhalf⟩ := ih (n / 2) (by omega) (by omega)
      have hh : n = 2 * (n / 2) := by omega
      exact ⟨k + 1, u, hu, by rw [pow_succ']; simpa only [mul_assoc, ← hhalf] using hh⟩

private theorem reachesTarget_of_two_pow_mul {a u k : ℕ} (ha : Odd a)
    (h : reachesTarget a (2 ^ k * u)) : reachesTarget a u := by
  obtain ⟨j, hj⟩ := h
  by_cases hkj : k ≤ j
  · exact ⟨j - k, by
      rw [← iterate_collatzStep_two_pow_mul u k, ← iterate_add_apply, Nat.sub_add_cancel hkj, hj]⟩
  · have hgap : 0 < k - j := by omega
    have hsplit : 2 ^ k * u = 2 ^ j * (2 ^ (k - j) * u) := by
      rw [← mul_assoc, ← pow_add, show j + (k - j) = k by omega]
    rw [hsplit, iterate_collatzStep_two_pow_mul] at hj
    obtain ⟨d, hd⟩ := Nat.exists_eq_succ_of_ne_zero hgap.ne'
    rw [hd, pow_succ'] at hj
    have he : Even a := ⟨2 ^ d * u, by rw [← hj]; ring⟩
    exact ((Nat.not_even_iff_odd.mpr ha) he).elim

/-- Removing at most `K-1` initial halvings counts an odd predecessor with multiplicity at
most `K`. The remaining possible starts are multiples of `2^K`. -/
theorem predecessorFraction_le_odd_mul_add (a N K : ℕ) (ha : Odd a) :
    predecessorFraction a N ≤ (K : ℝ) * oddPredecessorFraction a N + 1 / (2 : ℝ)^K := by
  classical
  let U := @Finset.filter ℕ (fun j => Odd (j + 1) ∧ reachesTarget a (j + 1))
    (fun j => Classical.propDecidable (Odd (j + 1) ∧ reachesTarget a (j + 1))) (Finset.range N)
  let A := @Finset.filter ℕ (fun j => reachesTarget a (j + 1))
    (fun j => Classical.propDecidable (reachesTarget a (j + 1))) (Finset.range N)
  let C := ((Finset.range K).product U).image (fun p => 2 ^ p.1 * (p.2 + 1) - 1)
  let D := (Finset.range (N / 2 ^ K)).image (fun j => 2 ^ K * (j + 1) - 1)
  have hcover : A ⊆ C ∪ D := by
    intro j hj
    obtain ⟨hjN, hjP⟩ := Finset.mem_filter.mp hj
    obtain ⟨k, u, hu, heq⟩ := exists_two_pow_mul_odd (show 0 < j + 1 by omega)
    have hjN := Finset.mem_range.mp hjN
    by_cases hlt : k < K
    · apply Finset.mem_union_left
      have huN : u ≤ N := calc
        u = 1 * u := by simp
        _ ≤ 2 ^ k * u := Nat.mul_le_mul_right u (Nat.succ_le_iff.mpr (by positivity))
        _ = j + 1 := heq.symm
        _ ≤ N := by omega
      have huP : reachesTarget a u := reachesTarget_of_two_pow_mul ha (heq ▸ hjP)
      have huU : u - 1 ∈ U := by
        simp only [U, Finset.mem_filter, Finset.mem_range]
        refine ⟨by omega, ?_⟩
        simpa only [Nat.sub_add_cancel (Nat.succ_le_iff.mpr hu.pos)] using And.intro hu huP
      refine Finset.mem_image.mpr ⟨(k, u - 1), Finset.mem_product.mpr ⟨Finset.mem_range.mpr hlt,
        huU⟩, ?_⟩
      simp only [Nat.sub_add_cancel (Nat.succ_le_iff.mpr hu.pos)]
      omega
    · apply Finset.mem_union_right
      have hKk : K ≤ k := by omega
      let w := 2 ^ (k - K) * u
      have hw : 0 < w := Nat.mul_pos (by positivity) hu.pos
      have hwEq : 2 ^ K * w = j + 1 := by
        dsimp [w]
        rw [← mul_assoc, ← pow_add, show K + (k - K) = k by omega, ← heq]
      have hwN : w ≤ N / 2 ^ K := by
        apply (Nat.le_div_iff_mul_le (by positivity)).2
        rw [mul_comm, hwEq]
        omega
      refine Finset.mem_image.mpr ⟨w - 1, Finset.mem_range.mpr (by omega), ?_⟩
      rw [Nat.sub_add_cancel (Nat.succ_le_iff.mpr hw), hwEq]
      omega
  have hcard : A.card ≤ K * U.card + N / 2 ^ K := calc
    A.card ≤ (C ∪ D).card := Finset.card_le_card hcover
    _ ≤ C.card + D.card := Finset.card_union_le _ _
    _ ≤ K * U.card + N / 2 ^ K := by
      apply Nat.add_le_add
      · calc
          C.card ≤ ((Finset.range K).product U).card := Finset.card_image_le
          _ = K * U.card := by
            have h := Finset.card_product (Finset.range K) U
            rw [Finset.card_range] at h
            exact h
      · calc
          D.card ≤ (Finset.range (N / 2 ^ K)).card := Finset.card_image_le
          _ = _ := Finset.card_range _
  unfold predecessorFraction oddPredecessorFraction positiveStartsFraction
  change (A.card : ℝ) / N ≤ (K : ℝ) * ((U.card : ℝ) / N) + 1 / (2 : ℝ)^K
  rcases Nat.eq_zero_or_pos N with hzero | hpos
  · simp [hzero]
  have hp : 0 < (N : ℝ) := by exact_mod_cast hpos
  have hpow : 0 < (2 : ℝ)^K := by positivity
  have htail : ((N / 2^K : ℕ) : ℝ) ≤ (N : ℝ) / (2 : ℝ)^K := by
    apply (le_div_iff₀ hpow).2
    exact_mod_cast Nat.div_mul_le_self N (2^K)
  have hreal : (A.card : ℝ) ≤ (K : ℝ) * (U.card : ℝ) + ((N / 2^K : ℕ) : ℝ) := by
    exact_mod_cast hcard
  calc
    _ ≤ ((K : ℝ) * (U.card : ℝ) + (N : ℝ) / (2 : ℝ)^K) / N :=
      div_le_div_of_nonneg_right (hreal.trans (add_le_add (le_refl _) htail)) hp.le
    _ = _ := by field_simp [hp.ne', hpow.ne']

/-- An eventual lower bound on all predecessors gives an eventual lower bound on odd
predecessors, uniformly in the odd target. -/
theorem oddPredecessorFraction_uniform_lower_of_predecessorFraction {δ : ℝ} (hδ : 0 < δ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ a N, Odd a → δ ≤ predecessorFraction a N →
      ε ≤ oddPredecessorFraction a N := by
  obtain ⟨K, hK⟩ := exists_nat_gt (2 / δ)
  have hpow : (K : ℝ) < (2 : ℝ)^K := by exact_mod_cast Nat.lt_two_pow_self (n := K)
  have htail : 1 / (2 : ℝ)^K < δ / 2 := by
    have hmul := (div_lt_iff₀ hδ).mp (hK.trans hpow)
    exact (div_lt_iff₀ (by positivity)).2 (by nlinarith)
  refine ⟨δ / (2 * (K + 1)), by positivity, ?_⟩
  intro a N ha hmass
  have hb := hmass.trans (predecessorFraction_le_odd_mul_add a N K ha)
  have hnonneg : 0 ≤ oddPredecessorFraction a N := by unfold oddPredecessorFraction positiveStartsFraction; positivity
  apply (div_le_iff₀ (by positivity)).2
  nlinarith

/-- A divergent orbit forces a linear odd-ancestor count below the height cutoff itself
at a true last exit of every sufficiently large cutoff. The density input is Mazur's theorem. -/
theorem exists_high_oddPredecessorFraction_lastExit {a : ℕ} (ha : 0 < a)
    (hunbounded : ∀ B, ∃ m, B < collatzStep^[m] a) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ R : ℕ, ∀ X ≥ R, ∃ z,
      (∀ H, ExitCandidate X H z) ∧ Odd z ∧ X ≤ 2 * z ∧ ε ≤ oddPredecessorFraction z X := by
  obtain ⟨δ, hδ, R, N₀, hR⟩ :=
    exists_highPredecessorMass_lastExit positiveUnitPredecessorMass_fromMazur ha hunbounded
  obtain ⟨ε, hε, hodd⟩ := oddPredecessorFraction_uniform_lower_of_predecessorFraction hδ
  refine ⟨ε, hε, max R N₀, fun X hX => ?_⟩
  obtain ⟨z, hz, hmass⟩ := hR X ((le_max_left _ _).trans hX)
  have hc := hz 0
  obtain ⟨_, hmod, hband, _⟩ := hc
  have hzo : Odd z := Nat.odd_iff.mpr (by omega)
  exact ⟨z, hz, hzo, by omega, hodd z X hzo (hmass X ((le_max_right _ _).trans hX))⟩

/-- A cofinal uniform raw odd-ancestor bound on finite exit candidates rules out every
divergent orbit using the verified Mazur density theorem. -/
theorem noDivergentOrbit_of_small_rawOddExitAncestorCounts (H : ℕ → ℕ)
    (hsmall : ∀ ε : ℝ, 0 < ε → ∀ R : ℕ, ∃ X ≥ R, ∀ z,
      ExitCandidate X (H X) z → oddPredecessorFraction z X < ε) : NoDivergentOrbit := by
  intro a ha
  by_contra! hunbounded
  obtain ⟨ε, hε, R, hex⟩ := exists_high_oddPredecessorFraction_lastExit ha hunbounded
  obtain ⟨X, hXR, hbound⟩ := hsmall ε hε R
  obtain ⟨z, hz, _, _, hmass⟩ := hex X hXR
  exact (not_lt_of_ge hmass) (hbound z (hz (H X)))

#print axioms predecessorFraction_le_odd_mul_add
#print axioms oddPredecessorFraction_uniform_lower_of_predecessorFraction
#print axioms exists_high_oddPredecessorFraction_lastExit
#print axioms noDivergentOrbit_of_small_rawOddExitAncestorCounts

end CollatzConjecture
