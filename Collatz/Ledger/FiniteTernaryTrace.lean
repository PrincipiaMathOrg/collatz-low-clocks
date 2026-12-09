import Collatz.Ledger.ShortcutCriticalEntryTail
import Collatz.Ledger.ShortcutTernaryOffsets
import Erdos1135.Tao.Section5.AffineSourceLaw

/-! # A finite Syracuse density bound sufficient to exclude divergence -/

namespace CollatzConjecture

open Function Erdos1135.Tao

/-- The finite Syracuse residue probability scaled by the number of residues. -/
noncomputable def finiteSyracuseDensity (k z : ℕ) : ℝ :=
  (3 : ℝ)^k * (syracPMF k (z : ZMod (3^k))).toReal

/-- A compatible forward valuation word contributes its full geometric probability to
the residue of the target. The random offset uses the reversed word. -/
theorem finiteSyracuseDensity_ge_word {k z : ℕ} {as : List ℕ+} (hlen : as.length = k)
    (hcompat : (z : ZMod (3^k)) = taoAffineOffsetZMod k as) :
    (3 : ℝ)^k / (2 : ℝ)^taoTupleWeight as ≤ finiteSyracuseDensity k z := by
  classical
  have hrev : as.reverse.length = k := by simpa using hlen
  have hforward : taoAffineOffsetZMod k as = taoSection7OffsetZMod k as.reverse := by
    simpa using (taoAffineOffsetZMod_reverse_eq_taoSection7OffsetZMod hrev)
  have hoff := hcompat.trans hforward
  let f : List ℕ+ → ℝ := fun bs =>
    if (z : ZMod (3^k)) = taoSection7OffsetZMod k bs then
      (geom2PNatListPMF k bs).toReal else 0
  have hf_nonneg (bs : List ℕ+) : 0 ≤ f bs := by
    dsimp [f]
    split <;> positivity
  have hf : Summable f := Summable.of_nonneg_of_le hf_nonneg
    (fun bs => by
      dsimp [f]
      split
      · exact le_rfl
      · positivity) (pmf_summable_toReal (geom2PNatListPMF k))
  have hterm : f as.reverse ≤ (syracPMF k (z : ZMod (3^k))).toReal := by
    rw [syracPMF_eq_geom2PNatListPMF_map_taoSection7OffsetZMod,
      pmf_map_apply_toReal_tsum]
    exact hf.le_tsum _ (fun bs _ => hf_nonneg bs)
  have hmass : f as.reverse = 1 / (2 : ℝ)^taoTupleWeight as := by
    simp only [f, ite_eq_left hoff]
    rw [← hrev, geom2PNatListPMF_apply_length_toReal, geom2PNatListMass_eq_inv_pow,
      taoTupleWeight_reverse]
  calc
    _ = (3 : ℝ)^k * (1 / (2 : ℝ)^taoTupleWeight as) := by rw [mul_one_div]
    _ ≤ _ := mul_le_mul_of_nonneg_left (hmass ▸ hterm) (by positivity)

private theorem exists_odd_unbounded_of_unbounded {a : ℕ} (ha : 0 < a)
    (hu : HasUnboundedOrbit a) : ∃ b : ℕ, Odd b ∧ HasUnboundedOrbit b := by
  induction a using Nat.strong_induction_on with
  | ind a ih =>
    by_cases ho : Odd a
    · exact ⟨a, ho, hu⟩
    · have he : Even a := Nat.not_odd_iff_even.mp ho
      have huv : HasUnboundedOrbit (a / 2) := by
        simpa [collatzStep, he] using hasUnboundedOrbit_iterate hu 1
      have he' := Nat.even_iff.mp he
      exact ih (a / 2) (by omega) (by omega) huv

private theorem exists_near_crossing_of_unbounded {a d : ℕ} (ha : a < 2^(d+1))
    (hu : HasUnboundedOrbit a) : ∃ j : ℕ,
      Odd (shortcutStep^[j] a) ∧ 2^d ≤ shortcutStep^[j] a ∧
      (∀ i ≤ j, shortcutStep^[i] a < 2^(d+1)) := by
  classical
  have hex : ∃ j, 2^(d+1) ≤ shortcutStep^[j] a := by
    by_contra! hsmall
    exact ((hasUnboundedOrbit_iff_not_hasBoundedOrbit a).1 hu)
      ((hasBoundedOrbit_iff_shortcutBound a).2 ⟨_, fun j => (hsmall j).le⟩)
  let t := Nat.find hex
  have ht : 2^(d+1) ≤ shortcutStep^[t] a := Nat.find_spec hex
  have hp : 0 < t := by
    by_contra! h
    have ht0 : t = 0 := by omega
    simp [ht0, not_le_of_gt ha] at ht
  let j := t - 1
  have hj : j + 1 = t := by dsimp [j]; omega
  have hbelow (i : ℕ) (hi : i ≤ j) : shortcutStep^[i] a < 2^(d+1) :=
    lt_of_not_ge (fun h => (show i < t by omega).not_ge (Nat.find_min' hex h))
  have hnext : 2^(d+1) ≤ shortcutStep (shortcutStep^[j] a) := by
    calc
      _ ≤ shortcutStep^[t] a := ht
      _ = _ := by rw [← hj, iterate_succ_apply']
  have hodd : Odd (shortcutStep^[j] a) := by
    apply Nat.not_even_iff_odd.1
    intro he
    rw [shortcutStep, ite_eq_left he] at hnext
    have hb := hbelow j le_rfl
    omega
  refine ⟨j, hodd, ?_, hbelow⟩
  rw [shortcutStep, ite_eq_right (Nat.not_even_iff_odd.2 hodd), pow_succ] at hnext
  omega

private theorem shortcut_oddDepth_le_of_prefix_below {a j d : ℕ} (hu : HasUnboundedOrbit a)
    (hbelow : ∀ i < j, shortcutStep^[i] a < 2^(d+1)) :
    (shortcutOddCount j a : ℝ) ≤ 3 * (99 / 50 : ℝ)^10 * (99 / 50 : ℝ)^d := by
  have hcount := shortcutOrbit_dyadicCount_le_of_oddCountTail
    (injective_shortcutIterates_of_hasUnboundedOrbit hu) shortcutOddCount_high_card_le j d
  have hfilter : (Finset.range j).filter (fun i => shortcutStep^[i] a < 2^(d+1)) =
      Finset.range j := Finset.filter_true_of_mem (fun i hi => hbelow i (Finset.mem_range.1 hi))
  rw [hfilter, Finset.card_range] at hcount
  exact (Nat.cast_le.mpr (shortcutOddCount_le j a)).trans hcount

/-- A prefix starting at an odd state supplies one word of the finite Syracuse law. -/
theorem finiteSyracuseDensity_ge_shortcutSlope {a j : ℕ} (ha : Odd a) :
    (3 : ℝ)^shortcutOddCount j a / (2 : ℝ)^j ≤
      finiteSyracuseDensity (shortcutOddCount j a) (shortcutStep^[j] a) := by
  obtain ⟨as, hlen, hweight, heq⟩ := exists_shortcut_ternary_offset_word (j := j) ha
  have hc := (taoAffineOffsetZMod_eq_iff_cleared (shortcutOddCount j a) as
    (shortcutStep^[j] a)).2
  have hmod := congrArg (fun m : ℕ => (m : ZMod (3^shortcutOddCount j a))) heq
  have hcompat := hc (by simpa [hweight] using hmod)
  simpa only [hweight] using finiteSyracuseDensity_ge_word hlen hcompat

/-- An escaping orbit forces a linear lower bound for an explicit finite residue law in
every sufficiently large dyadic shell. The required odd depth is strictly sublinear in
the real height. No density assumption at the starting point is needed. -/
theorem exists_linear_finiteSyracuseDensity_of_unbounded {a : ℕ} (ha : Odd a)
    (hu : HasUnboundedOrbit a) : ∃ ε : ℝ, 0 < ε ∧ ∀ d ≥ a, ∃ z k : ℕ,
      Odd z ∧ 2^d ≤ z ∧ z < 2^(d+1) ∧
      (k : ℝ) ≤ 3 * (99 / 50 : ℝ)^10 * (99 / 50 : ℝ)^d ∧
      ε * (2 : ℝ)^d ≤ finiteSyracuseDensity k z := by
  let C : ℝ := 300 * (99 / 50 : ℝ)^10
  have haR : 0 < (a : ℝ) := by exact_mod_cast ha.pos
  refine ⟨1 / ((a : ℝ) * Real.exp C), by positivity, ?_⟩
  intro d hd
  have hstart : a < 2^(d+1) := (Nat.lt_two_pow_self (n := a)).trans_le
    (Nat.pow_le_pow_right (by decide) (by omega))
  obtain ⟨j, hzOdd, hzlo, hzhi⟩ := exists_near_crossing_of_unbounded hstart hu
  let z := shortcutStep^[j] a
  let k := shortcutOddCount j a
  let s : ℝ := (3 : ℝ)^k / (2 : ℝ)^j
  let c := ∑ i ∈ Finset.range j, shortcutLogCorrection (shortcutStep^[i] a)
  have hcorrection : c ≤ C := by
    have hb (i : ℕ) (_hi : i < j) : 2^0 ≤ shortcutStep^[i] a := by
      obtain ⟨l, hl⟩ := exists_collatzIterate_eq_shortcutIterate i a
      rw [← hl, pow_zero]
      exact iterate_collatzStep_pos ha.pos l
    simpa [C, c] using shortcutCorrection_prefix_le_of_unbounded_of_dyadicLower ha.pos hu hb
  have hproduct : (z : ℝ) = (a : ℝ) * s * Real.exp c := by
    exact shortcutHeight_eq_coefficient_mul_exp ha.pos j
  have hratio : (z : ℝ) / ((a : ℝ) * Real.exp C) ≤ s := by
    apply (div_le_iff₀ (by positivity)).2
    calc
      _ = (a : ℝ) * s * Real.exp c := hproduct
      _ ≤ (a : ℝ) * s * Real.exp C :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hcorrection) (by positivity)
      _ = _ := by ring
  refine ⟨z, k, hzOdd, hzlo, hzhi j le_rfl,
    shortcut_oddDepth_le_of_prefix_below hu (fun i hi => hzhi i hi.le), ?_⟩
  calc
    _ ≤ (1 / ((a : ℝ) * Real.exp C)) * (z : ℝ) :=
      mul_le_mul_of_nonneg_left (by exact_mod_cast hzlo) (by positivity)
    _ = (z : ℝ) / ((a : ℝ) * Real.exp C) := by ring
    _ ≤ s := hratio
    _ ≤ _ := finiteSyracuseDensity_ge_shortcutSlope (j := j) ha

/-- Cofinal smallness of the finite Syracuse densities at sublinear odd depths rules out
divergence. The hypothesis concerns the actual integer representatives in the shell. -/
theorem noDivergentOrbit_of_small_finiteSyracuseDensities
    (hsmall : ∀ ε : ℝ, 0 < ε → ∀ A : ℕ, ∃ d ≥ A, ∀ z k : ℕ,
      Odd z → 2^d ≤ z → z < 2^(d+1) →
      (k : ℝ) ≤ 3 * (99 / 50 : ℝ)^10 * (99 / 50 : ℝ)^d →
      finiteSyracuseDensity k z < ε * (2 : ℝ)^d) : NoDivergentOrbit := by
  intro a ha
  by_contra h
  have hu := (hasUnboundedOrbit_iff_not_hasBoundedOrbit a).2 h
  obtain ⟨b, hb, hbu⟩ := exists_odd_unbounded_of_unbounded ha hu
  obtain ⟨ε, hε, hpos⟩ := exists_linear_finiteSyracuseDensity_of_unbounded hb hbu
  obtain ⟨d, hdb, hd⟩ := hsmall ε hε b
  obtain ⟨z, k, hz, hlo, hhi, hk, hmass⟩ := hpos d hdb
  exact (not_lt_of_ge hmass) (hd z k hz hlo hhi hk)

#print axioms finiteSyracuseDensity_ge_word
#print axioms finiteSyracuseDensity_ge_shortcutSlope
#print axioms exists_linear_finiteSyracuseDensity_of_unbounded
#print axioms noDivergentOrbit_of_small_finiteSyracuseDensities

end CollatzConjecture
