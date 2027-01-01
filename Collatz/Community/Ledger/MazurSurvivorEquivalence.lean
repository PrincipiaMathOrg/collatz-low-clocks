import Collatz.Ledger.MazurPredecessorDensity

/-!
# Survivor density is equivalent to Collatz, modulo landed Mazur

Formalizes n-c9de7580c3.  `Survivor15 x` means the ordinary Collatz orbit
of `x` never reaches `≤ 15`.  The octave density is reindexed from the
note: `survivorDensity h` is the survivor proportion in `[2^h, 2^(h+1))`
(the note's `D (h+1)`).

Two sufficient hypotheses, incomparable as stated (adversarial check in
verify.py: `D h = 1/log (h+2)` tends to `0` with `h * D h → ∞`, and a
spike model has `liminf h * D h = 0` without `D → 0`), each imply the
conjecture given the landed `positiveUnitPredecessorMass_fromMazur`:
`survivorDensity → 0`, and the sharper `liminf`-form
`∀ ε > 0, ∀ H₀, ∃ h ≥ H₀, (h+1) * survivorDensity h < ε`.
Conversely the conjecture makes every octave count `0`.  Hence both are
equivalent to the conjecture modulo that landed theorem; neither is a
softer input.  A sparse subsequence `D (h_j) = o(1)` with no rate is
*not* shown sufficient: the monotonicity bound below only gives a bad
fraction `O(H * D H)` at those scales.
-/

namespace CollatzConjecture

open Filter
open scoped Topology

/-- The orbit of `x` never reaches `≤ 15`. -/
def Survivor15 (x : ℕ) : Prop := ∀ i, 15 < collatzStep^[i] x

/-- Survivors in the octave `[2^h, 2^(h+1))`. -/
noncomputable def survivorOctave (h : ℕ) : Finset ℕ := by
  classical
  exact (Finset.Ico (2 ^ h) (2 ^ (h + 1))).filter Survivor15

theorem mem_survivorOctave {h x : ℕ} :
    x ∈ survivorOctave h ↔ 2 ^ h ≤ x ∧ x < 2 ^ (h + 1) ∧ Survivor15 x := by
  classical
  simp [survivorOctave, and_assoc]

/-- Bad starts in `[1, 2^H]`. -/
noncomputable def badFinset (H : ℕ) : Finset ℕ := by
  classical
  exact (Finset.Icc 1 (2 ^ H)).filter (fun x => ¬ReachesOne x)

theorem mem_badFinset {H x : ℕ} :
    x ∈ badFinset H ↔ 1 ≤ x ∧ x ≤ 2 ^ H ∧ ¬ReachesOne x := by
  classical
  simp [badFinset, and_assoc]

/-- Survivor proportion in the octave `[2^h, 2^(h+1))`. -/
noncomputable def survivorDensity (h : ℕ) : ℝ :=
  (survivorOctave h).card / (2 ^ h : ℝ)

theorem reachesOne_of_le_fifteen {v : ℕ} (hv : 0 < v) (h15 : v ≤ 15) :
    ReachesOne v := by
  interval_cases v <;>
    first
      | exact ⟨0, by decide⟩
      | exact ⟨1, by decide⟩
      | exact ⟨2, by decide⟩
      | exact ⟨3, by decide⟩
      | exact ⟨4, by decide⟩
      | exact ⟨5, by decide⟩
      | exact ⟨6, by decide⟩
      | exact ⟨7, by decide⟩
      | exact ⟨8, by decide⟩
      | exact ⟨9, by decide⟩
      | exact ⟨10, by decide⟩
      | exact ⟨14, by decide⟩
      | exact ⟨16, by decide⟩
      | exact ⟨17, by decide⟩
      | exact ⟨19, by decide⟩

theorem survivor15_iff_not_reachesOne {x : ℕ} (hx : 0 < x) :
    Survivor15 x ↔ ¬ReachesOne x := by
  constructor
  · intro hsurv ⟨i, hi⟩
    have := hsurv i
    rw [hi] at this
    omega
  · intro hbad i
    by_contra hle
    push Not at hle
    have hpos : 0 < collatzStep^[i] x := iterate_collatzStep_pos hx i
    exact hbad ((reachesOne_iff_iterate i x).mp
      (reachesOne_of_le_fifteen hpos hle))

theorem collatzStep_two_mul (x : ℕ) : collatzStep (2 * x) = x := by
  simp [collatzStep, Nat.mul_div_cancel_left x (by norm_num : 0 < 2)]

theorem survivor15_two_mul {x : ℕ} (hx : 0 < x) :
    Survivor15 (2 * x) ↔ Survivor15 x := by
  constructor
  · intro h i
    have hi := h (i + 1)
    rwa [Function.iterate_succ_apply, collatzStep_two_mul] at hi
  · intro h i
    cases i with
    | zero =>
      simp only [Function.iterate_zero, id_eq]
      have h0 := h 0
      simp only [Function.iterate_zero, id_eq] at h0
      omega
    | succ i =>
      rw [Function.iterate_succ_apply, collatzStep_two_mul]
      exact h i

/-- Octave survivor counts are nondecreasing, by the doubling injection. -/
theorem survivorOctave_card_mono_succ (h : ℕ) :
    (survivorOctave h).card ≤ (survivorOctave (h + 1)).card := by
  apply Finset.card_le_card_of_injOn (fun x => 2 * x)
  · intro x hx
    rw [Finset.mem_coe, mem_survivorOctave] at hx
    rw [Finset.mem_coe, mem_survivorOctave]
    refine ⟨?_, ?_, (survivor15_two_mul (lt_of_lt_of_le (by positivity) hx.1)).mpr hx.2.2⟩
    · calc 2 ^ (h + 1) = 2 * 2 ^ h := by ring
        _ ≤ 2 * x := by omega
    · calc 2 * x < 2 * 2 ^ (h + 1) := by omega
        _ = 2 ^ (h + 1 + 1) := by ring
  · intro x _ y _ hxy
    simp only [] at hxy
    omega

theorem survivorOctave_card_mono : Monotone fun h => (survivorOctave h).card :=
  monotone_nat_of_le_succ survivorOctave_card_mono_succ

theorem survivorOctave_card_le (h : ℕ) : (survivorOctave h).card ≤ 2 ^ h := by
  classical
  calc (survivorOctave h).card
      ≤ (Finset.Ico (2 ^ h) (2 ^ (h + 1))).card := by
        apply Finset.card_le_card
        intro x hx
        rw [mem_survivorOctave] at hx
        exact Finset.mem_Ico.mpr ⟨hx.1, hx.2.1⟩
    _ = 2 ^ h := by
        rw [Nat.card_Ico]
        have : 2 ^ (h + 1) = 2 * 2 ^ h := by ring
        omega

theorem survivorDensity_nonneg (h : ℕ) : 0 ≤ survivorDensity h := by
  unfold survivorDensity
  positivity

theorem survivorOctave_card_eq (h : ℕ) :
    ((survivorOctave h).card : ℝ) = (2 ^ h : ℝ) * survivorDensity h := by
  unfold survivorDensity
  field_simp

theorem iterate_two_pow (H : ℕ) : collatzStep^[H] (2 ^ H) = 1 := by
  induction H with
  | zero => simp
  | succ H ih =>
    rw [Function.iterate_succ_apply]
    have : collatzStep (2 ^ (H + 1)) = 2 ^ H := by
      rw [show (2 : ℕ) ^ (H + 1) = 2 * 2 ^ H by ring, collatzStep_two_mul]
    rw [this, ih]

/-- Bad starts in `[1, 2^H]` are covered by the octave survivor sets
`h < H` (the endpoint `2^H` reaches `1`). -/
theorem bad_card_le_sum_survivorOctave (H : ℕ) :
    (badFinset H).card
      ≤ ∑ h ∈ Finset.range H, (survivorOctave h).card := by
  classical
  calc (badFinset H).card
      ≤ ((Finset.range H).biUnion survivorOctave).card := by
        apply Finset.card_le_card
        intro x hx
        rw [mem_badFinset] at hx
        obtain ⟨hx1, hxH, hbad⟩ := hx
        have hxlt : x < 2 ^ H := by
          rcases eq_or_lt_of_le hxH with rfl | hlt
          · exact absurd ⟨H, iterate_two_pow H⟩ hbad
          · exact hlt
        refine Finset.mem_biUnion.mpr ⟨Nat.log 2 x, ?_, ?_⟩
        · rw [Finset.mem_range]
          by_contra hge
          push Not at hge
          have h1 : 2 ^ H ≤ 2 ^ Nat.log 2 x :=
            Nat.pow_le_pow_right (by norm_num) hge
          have h2 : 2 ^ Nat.log 2 x ≤ x := Nat.pow_log_le_self 2 (by omega)
          omega
        · rw [mem_survivorOctave]
          exact ⟨Nat.pow_log_le_self 2 (by omega),
            Nat.lt_pow_succ_log_self (by norm_num) x,
            (survivor15_iff_not_reachesOne (by omega)).mpr hbad⟩
    _ ≤ ∑ h ∈ Finset.range H, (survivorOctave h).card :=
        Finset.card_biUnion_le

/-- `badStartFraction` at `2^H` is the bad count in `[1, 2^H]` over `2^H`. -/
theorem badStartFraction_two_pow (H : ℕ) :
    badStartFraction (2 ^ H)
      = ((badFinset H).card : ℝ)
        / (2 ^ H : ℝ) := by
  classical
  have hcard : ((Finset.range (2 ^ H)).filter
        (fun j => ¬ReachesOne (j + 1))).card = (badFinset H).card := by
    apply Finset.card_bij (fun j _ => j + 1)
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_range] at hj
      rw [mem_badFinset]
      exact ⟨by omega, by omega, hj.2⟩
    · intro a _ b _ hab
      omega
    · intro x hx
      rw [mem_badFinset] at hx
      refine ⟨x - 1, ?_, by omega⟩
      simp only [Finset.mem_filter, Finset.mem_range]
      refine ⟨by omega, ?_⟩
      have hxx : x - 1 + 1 = x := by omega
      rw [hxx]
      exact hx.2.2

  unfold badStartFraction positiveStartsFraction
  simp only []
  rw [hcard]
  norm_cast

/-- Key bound: bad fraction at `2^(h+1)` is at most `(h+1) * D h / 2`,
by monotonicity of octave counts. -/
theorem badStartFraction_two_pow_succ_le (h : ℕ) :
    badStartFraction (2 ^ (h + 1)) ≤ ((h + 1 : ℕ) : ℝ) * survivorDensity h / 2 := by
  rw [badStartFraction_two_pow]
  have hsum : ∑ j ∈ Finset.range (h + 1), (survivorOctave j).card
      ≤ (h + 1) * (survivorOctave h).card := by
    calc ∑ j ∈ Finset.range (h + 1), (survivorOctave j).card
        ≤ ∑ _j ∈ Finset.range (h + 1), (survivorOctave h).card := by
          apply Finset.sum_le_sum
          intro j hj
          rw [Finset.mem_range] at hj
          exact survivorOctave_card_mono (by omega)
      _ = (h + 1) * (survivorOctave h).card := by
          rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
  have hcard := bad_card_le_sum_survivorOctave (h + 1)
  have hpos : (0 : ℝ) < (2 ^ (h + 1) : ℝ) := by positivity
  rw [div_le_iff₀ hpos]
  calc ((badFinset (h + 1)).card : ℝ)
      ≤ ((h + 1) * (survivorOctave h).card : ℕ) := by
        exact_mod_cast le_trans hcard hsum
    _ = ((h + 1 : ℕ) : ℝ) * survivorDensity h / 2 * (2 ^ (h + 1) : ℝ) := by
        push_cast
        rw [survivorOctave_card_eq]
        ring

/-- The `liminf`-form hypothesis: `(h+1) * D h` is arbitrarily small
arbitrarily far out.  This is the sharp form from n-c9de7580c3. -/
def SurvivorDensityLiminfZero : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ H₀ : ℕ, ∃ h ≥ H₀, ((h + 1 : ℕ) : ℝ) * survivorDensity h < ε

theorem collatz_of_survivorDensityLiminfZero
    (hlim : SurvivorDensityLiminfZero) (n : ℕ) (hn : 0 < n) :
    ∃ i, collatzStep^[i] n = 1 := by
  apply collatz_of_arbitrarily_small_badStartFraction
    positiveUnitPredecessorMass_fromMazur _ n hn
  intro δ hδ N₀
  obtain ⟨h, hh, hsmall⟩ := hlim (2 * δ) (by positivity) N₀
  refine ⟨2 ^ (h + 1), ?_, ?_⟩
  · calc N₀ ≤ h := hh
      _ ≤ 2 ^ (h + 1) := le_trans (Nat.le_succ h) (Nat.lt_two_pow_self.le)
  · calc badStartFraction (2 ^ (h + 1))
        ≤ ((h + 1 : ℕ) : ℝ) * survivorDensity h / 2 :=
          badStartFraction_two_pow_succ_le h
      _ < δ := by linarith

/-- `D h → 0` also suffices, by the geometric-weight split: early
octaves contribute at most `2^h₀ / 2^H`, late octaves at most `ε / 2`. -/
theorem collatz_of_survivorDensity_tendsto_zero
    (hlim : Tendsto survivorDensity atTop (𝓝 0)) (n : ℕ) (hn : 0 < n) :
    ∃ i, collatzStep^[i] n = 1 := by
  apply collatz_of_arbitrarily_small_badStartFraction
    positiveUnitPredecessorMass_fromMazur _ n hn
  intro δ hδ N₀
  obtain ⟨h₀, hh₀⟩ := (hlim.eventually (Iio_mem_nhds (show (0:ℝ) < δ / 2 by positivity))).exists_forall_of_atTop
  -- choose H large: H ≥ h₀, 2^H ≥ N₀, and 2^h₀ / 2^H < δ / 2
  obtain ⟨H, hHh₀, hHN₀, hHsmall⟩ : ∃ H, h₀ ≤ H ∧ N₀ ≤ 2 ^ H ∧
      (2 ^ h₀ : ℝ) / (2 ^ H : ℝ) < δ / 2 := by
    obtain ⟨H, hH⟩ := exists_nat_gt ((2 ^ h₀ : ℝ) / (δ / 2))
    refine ⟨max H (max h₀ N₀), by omega, ?_, ?_⟩
    · calc N₀ ≤ max H (max h₀ N₀) := by omega
        _ ≤ 2 ^ max H (max h₀ N₀) := Nat.lt_two_pow_self.le
    · have hpow : (2 ^ h₀ : ℝ) / (δ / 2) < (2 ^ max H (max h₀ N₀) : ℝ) := by
        calc (2 ^ h₀ : ℝ) / (δ / 2) < H := hH
          _ ≤ max H (max h₀ N₀) := by exact_mod_cast le_max_left _ _
          _ ≤ (2 ^ max H (max h₀ N₀) : ℝ) := by
              exact_mod_cast Nat.lt_two_pow_self.le
      rw [div_lt_iff₀ (by positivity : (0:ℝ) < 2 ^ max H (max h₀ N₀))]
      rw [div_lt_iff₀ (show (0:ℝ) < δ / 2 by positivity)] at hpow
      linarith [mul_pos (show (0:ℝ) < δ / 2 by positivity)
        (show (0:ℝ) < 2 ^ max H (max h₀ N₀) by positivity)]
  refine ⟨2 ^ H, hHN₀, ?_⟩
  rw [badStartFraction_two_pow]
  have hpos : (0 : ℝ) < (2 ^ H : ℝ) := by positivity
  rw [div_lt_iff₀ hpos]
  have hcard := bad_card_le_sum_survivorOctave H
  have hsum : ((∑ j ∈ Finset.range H, (survivorOctave j).card : ℕ) : ℝ)
      ≤ (2 ^ h₀ : ℝ) + δ / 2 * (2 ^ H : ℝ) := by
    have hgeom : ∀ m : ℕ, ∑ j ∈ Finset.range m, (2 ^ j : ℝ) ≤ (2 ^ m : ℝ) := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        rw [Finset.sum_range_succ]
        have : (2 : ℝ) ^ (m + 1) = 2 ^ m + 2 ^ m := by ring
        linarith
    have hearly : ∑ j ∈ Finset.range h₀, ((survivorOctave j).card : ℝ)
        ≤ (2 ^ h₀ : ℝ) :=
      le_trans (Finset.sum_le_sum fun j _ => by
        exact_mod_cast survivorOctave_card_le j) (hgeom h₀)
    have hlate : ∑ j ∈ Finset.Ico h₀ H, ((survivorOctave j).card : ℝ)
        ≤ δ / 2 * (2 ^ H : ℝ) := by
      calc ∑ j ∈ Finset.Ico h₀ H, ((survivorOctave j).card : ℝ)
          ≤ ∑ j ∈ Finset.Ico h₀ H, δ / 2 * (2 ^ j : ℝ) := by
            apply Finset.sum_le_sum
            intro j hj
            rw [Finset.mem_Ico] at hj
            rw [survivorOctave_card_eq]
            rw [mul_comm ((2:ℝ) ^ j) (survivorDensity j)]
            exact mul_le_mul_of_nonneg_right (le_of_lt (hh₀ j hj.1))
              (show (0:ℝ) ≤ (2:ℝ) ^ j by positivity)
        _ = δ / 2 * ∑ j ∈ Finset.Ico h₀ H, (2 ^ j : ℝ) := by rw [Finset.mul_sum]
        _ ≤ δ / 2 * ∑ j ∈ Finset.range H, (2 ^ j : ℝ) := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            apply Finset.sum_le_sum_of_subset_of_nonneg
            · intro j hj
              rw [Finset.mem_Ico] at hj
              exact Finset.mem_range.mpr hj.2
            · intro j _ _
              positivity
        _ ≤ δ / 2 * (2 ^ H : ℝ) :=
            mul_le_mul_of_nonneg_left (hgeom H) (by positivity)
    calc ((∑ j ∈ Finset.range H, (survivorOctave j).card : ℕ) : ℝ)
        = ∑ j ∈ Finset.range H, ((survivorOctave j).card : ℝ) := by
          push_cast
          ring
      _ = (∑ j ∈ Finset.range h₀, ((survivorOctave j).card : ℝ))
            + ∑ j ∈ Finset.Ico h₀ H, ((survivorOctave j).card : ℝ) :=
          (Finset.sum_range_add_sum_Ico _ hHh₀).symm
      _ ≤ (2 ^ h₀ : ℝ) + δ / 2 * (2 ^ H : ℝ) := add_le_add hearly hlate
  calc ((badFinset H).card : ℝ)
      ≤ ((∑ j ∈ Finset.range H, (survivorOctave j).card : ℕ) : ℝ) := by
        exact_mod_cast hcard
    _ ≤ (2 ^ h₀ : ℝ) + δ / 2 * (2 ^ H : ℝ) := hsum
    _ < δ * (2 ^ H : ℝ) := by
        push_cast
        have h1 : (2 ^ h₀ : ℝ) < δ / 2 * (2 ^ H : ℝ) := by
          rw [div_lt_iff₀ (by positivity : (0:ℝ) < 2 ^ H)] at hHsmall
          linarith
        linarith

theorem survivorDensity_eq_zero_of_collatz
    (hcol : ∀ n : ℕ, 0 < n → ∃ i, collatzStep^[i] n = 1) (h : ℕ) :
    survivorDensity h = 0 := by
  classical
  have hempty : survivorOctave h = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro x hx
    rw [mem_survivorOctave] at hx
    have hxpos : 0 < x := lt_of_lt_of_le (by positivity) hx.1
    exact (survivor15_iff_not_reachesOne hxpos).mp hx.2.2 (hcol x hxpos)
  rw [survivorDensity, hempty]
  simp

/-- **Equivalence, density form.**  Survivor octave density tending to
zero is equivalent to the conjecture, modulo the landed Mazur theorem
imported above (no extra hypothesis remains in the statement). -/
theorem survivorDensity_tendsto_zero_iff_collatz :
    Tendsto survivorDensity atTop (𝓝 0)
      ↔ ∀ n : ℕ, 0 < n → ∃ i, collatzStep^[i] n = 1 := by
  constructor
  · intro hlim n hn
    exact collatz_of_survivorDensity_tendsto_zero hlim n hn
  · intro hcol
    have heq : survivorDensity = fun _ => 0 :=
      funext (survivorDensity_eq_zero_of_collatz hcol)
    rw [heq]
    exact tendsto_const_nhds

/-- **Equivalence, sharp `liminf` form.**  `(h+1) * D h` arbitrarily
small arbitrarily far out is also equivalent to the conjecture modulo
landed Mazur.  The two hypotheses are incomparable in general (see
verify.py), so neither equivalence is a weakening of the other. -/
theorem survivorDensityLiminfZero_iff_collatz :
    SurvivorDensityLiminfZero
      ↔ ∀ n : ℕ, 0 < n → ∃ i, collatzStep^[i] n = 1 := by
  constructor
  · intro hlim n hn
    exact collatz_of_survivorDensityLiminfZero hlim n hn
  · intro hcol ε hε H₀
    exact ⟨H₀, le_refl H₀, by
      rw [survivorDensity_eq_zero_of_collatz hcol]
      simpa using hε⟩

#print axioms collatz_of_survivorDensityLiminfZero
#print axioms collatz_of_survivorDensity_tendsto_zero
#print axioms survivorDensity_tendsto_zero_iff_collatz
#print axioms survivorDensityLiminfZero_iff_collatz

end CollatzConjecture
