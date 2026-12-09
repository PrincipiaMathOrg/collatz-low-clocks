import Collatz.Community.Ledger.RankSetForcing

set_option maxRecDepth 16384
set_option maxHeartbeats 2000000

namespace CollatzConjecture.RankSetForcingExample

open RankLift RankSign RankIntervals RankSetForcing Fin.CommRing

def dispersedBase : Set (Fin 97) := {0, 48}

/-- A finite certificate for two separated components in the rank order. -/
theorem dispersed_separation :
    DifferenceAvoidance 96 154 (thickening 96 dispersedBase 1) 4 := by
  have hc (r : Fin 97) (hr : r ∈ thickening 96 dispersedBase 1) :
      r = 0 ∨ r = 1 ∨ r = 48 ∨ r = 49 := by
    obtain ⟨t, ht, hr⟩ := hr
    have ht' : t = 0 ∨ t = 1 := by omega
    rcases ht' with rfl | rfl
    · simp only [predecessor_apply, Nat.cast_zero, sub_zero, dispersedBase,
        Set.mem_insert_iff, Set.mem_singleton_iff] at hr
      rcases hr with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inr (Or.inl h))
    · simp only [predecessor_apply, Nat.cast_one, dispersedBase,
        Set.mem_insert_iff, Set.mem_singleton_iff] at hr
      rcases hr with h | h
      · have he : r = 1 := by
          calc
            r = (r - 1) + 1 := by abel
            _ = 1 := by rw [h]; norm_num
        exact Or.inr (Or.inl he)
      · have he : r = 49 := by
          calc
            r = (r - 1) + 1 := by abel
            _ = 49 := by rw [h]; norm_num
        exact Or.inr (Or.inr (Or.inr he))
  intro a ha b hb d hd hshort he
  rcases hc a ha with rfl | rfl | rfl | rfl <;>
    rcases hc b hb with rfl | rfl | rfl | rfl <;>
    interval_cases d <;> exact absurd he (by decide)

/-- The initial interval containing these four sites fails the old test. -/
theorem initial_interval_fails : ¬ ModularSeparation 96 154 49 4 := by
  intro h
  have hh := h 2 (by omega) (by omega)
  norm_num at hh

/-- Rational arithmetic alone separates the shape's gap from 4/97^2. -/
theorem gap_97 {ω : ℝ} (hw : 1 < ω) (hω : ω ^ 97 = 2) :
    (4 : ℝ) / 97 ^ 2 < ω ^ 154 - 3 := by
  have hloPow : (100717 / 100000 : ℝ) ^ 97 < 2 := by norm_num
  have hhiPow : 3 + (4 : ℝ) / 97 ^ 2 < (100717 / 100000 : ℝ) ^ 154 := by norm_num
  have hwpos : 0 < ω := by linarith
  have hlo : (100717 / 100000 : ℝ) < ω := by
    by_contra! h
    have hp := pow_le_pow_left₀ hwpos.le h 97
    rw [hω] at hp
    linarith
  have hp := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 100717 / 100000) hlo.le 154
  linarith

/-- No centered integral cycle of this shape has forcing at most four and
all first-difference sites contained in the two dispersed base ranks. -/
theorem no_centered_cycle_two_site_changes (C : CycleData 96 154)
    (hcenter : ∀ i < 97, i * 154 ≤ 97 * C.cumulative i)
    (hA : ∀ r, forcing C (by decide : Nat.Coprime 154 97) 0 r ≤ 4)
    (hsupport : ∀ r, dyadicDifference (forcing C (by decide : Nat.Coprime 154 97) 0) r ≠ 0 →
      r ∈ dispersedBase) : False := by
  let ω : ℝ := (2 : ℝ) ^ (1 / (97 : ℝ))
  have hw : 1 < ω := by
    exact Real.one_lt_rpow (by norm_num) (by norm_num)
  have hω : ω ^ 97 = 2 := by
    dsimp [ω]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  have hgap := centered_cycle_gap_of_rank_set (q := 3) (m := 1)
    C (by decide : Nat.Coprime 154 97) (by omega) (by omega) hcenter
    dispersed_separation hsupport hA (by norm_num) hw hω
  have hbound : ω ^ 154 - 3 ≤ (4 : ℝ) / 97 ^ 2 := by simpa using hgap.2
  have hlarge := gap_97 hw hω
  linarith

#print axioms dispersed_separation
#print axioms initial_interval_fails
#print axioms gap_97
#print axioms no_centered_cycle_two_site_changes

end CollatzConjecture.RankSetForcingExample
