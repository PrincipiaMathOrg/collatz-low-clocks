import Collatz.Ledger.SquareTritBound

/-! # A finite integer comparison equivalent to exclusion of divergent orbits -/

namespace CollatzConjecture.SquareTrit

open Finset Function Filter
open scoped Topology

/-- A single comparison in a natural number row. -/
def small (k t y : ℕ) : Prop := k * row t y < 4^t*y^2

/-- The test uses one period for each requested precision. -/
def PeriodTest : Prop :=
  ∀ k : ℕ, 0 < k → ∃ t : ℕ, ∀ y : ℕ, 0 < y → y ≤ 3^t → small k t y

/-- The cone test can stop at the upper bound on growth from the first k inputs. -/
def ConeTest : Prop :=
  ∀ k : ℕ, 0 < k → ∃ t : ℕ, ∀ y : ℕ, 0 < y → 2^t*y ≤ 3^t*k → small k t y

theorem small_iff {k y : ℕ} (hk : 0 < k) (t : ℕ) (hy : 0 < y) :
    small k t y ↔ (row t y : ℝ) / (4^t * (y:ℝ)^2) < 1/(k:ℝ) := by
  rw [div_lt_div_iff₀ (by positivity) (by positivity), one_mul, mul_comm (row t y : ℝ)]
  unfold small
  norm_cast

theorem eventual (h : NoDivergentOrbit) {k : ℕ} (hk : 0 < k) :
    ∀ᶠ t : ℕ in atTop, ∀ y : ℕ, 0 < y → small k t y := by
  have hkR : (0:ℝ) < k := by exact_mod_cast hk
  filter_upwards [(tends_zero h).eventually (gt_mem_nhds (one_div_pos.mpr hkR))] with t ht
  intro y hy
  exact (small_iff hk t hy).2 (lt_of_le_of_lt (upper t hy) ht)

theorem periodTest_cone (h : PeriodTest) : ConeTest := by
  intro k hk
  obtain ⟨t,ht⟩ := h k hk
  have hall : ∀ y : ℕ, 0 < y → small k t y := by
    intro y
    induction y using Nat.strong_induction_on with
    | ind y ih =>
      intro hy
      by_cases hb : y ≤ 3^t
      · exact ht y hy hb
      have hp : 0 < 3^t := by positivity
      have h₀ := ih (y-3^t) (by omega) (by omega)
      have he : row t (y-3^t) = row t y := by
        simpa only [Nat.sub_add_cancel (Nat.le_of_not_ge hb)] using (periodic t (y-3^t)).symm
      unfold small at h₀ ⊢
      rw [he] at h₀
      exact lt_of_lt_of_le h₀ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.sub_le _ _) _))
  exact ⟨t,fun y hy _ => hall y hy⟩

theorem lower (t : ℕ) {n : ℕ} (hn : 0 < n) :
    (shortcutSurvival t n / (n:ℝ))^2 ≤
      (row t (shortcutStep^[t] n) : ℝ) / (4^t * (shortcutStep^[t] n:ℝ)^2) := by
  rw [shortcutSurvival_div_eq_endpoint t hn, div_pow, div_pow, div_div]
  have hpath : (9:ℝ)^shortcutOddCount t n ≤ (row t (shortcutStep^[t] n) : ℝ) := by
    exact_mod_cast path_le t hn
  rw [pow_right_comm (3:ℝ) _ 2, pow_right_comm (2:ℝ) _ 2]
  norm_num
  exact div_le_div_of_nonneg_right hpath (by positivity)

theorem obstruction {n : ℕ} (hn : 0 < n) (hu : HasUnboundedOrbit n) :
    ∃ k : ℕ, 0 < k ∧ n+1 ≤ k ∧ ∀ t : ℕ, ¬small k t (shortcutStep^[t] n) := by
  obtain ⟨c,hc,hfloor⟩ := shortcutSurvival_uniform_floor_of_unbounded
  have hnR : (0:ℝ) < n := by exact_mod_cast hn
  have hp : 0 < (c/(n:ℝ))^2 := by positivity
  obtain ⟨l,hl⟩ := exists_nat_one_div_lt hp
  let k := l+1+n
  have hk : 0 < k := by unfold k; omega
  refine ⟨k,hk,by unfold k; omega,?_⟩
  intro t hs
  have hy : 0 < shortcutStep^[t] n := by
    obtain ⟨i,hi⟩ := exists_collatzIterate_eq_shortcutIterate t n
    rw [← hi]
    exact iterate_collatzStep_pos hn i
  have hstep := (small_iff hk t hy).1 hs
  apply (not_le_of_gt hstep)
  calc
    _ ≤ 1 / ((l:ℝ)+1) := one_div_le_one_div_of_le (by positivity) (by
      have : l+1 ≤ k := by unfold k; omega
      exact_mod_cast this)
    _ ≤ (c/(n:ℝ))^2 := hl.le
    _ ≤ (shortcutSurvival t n/(n:ℝ))^2 :=
      pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_right (hfloor t n hn hu) hnR.le) _
    _ ≤ _ := lower t hn

theorem of_cone (h : ConeTest) : NoDivergentOrbit := by
  intro n hn
  change HasBoundedOrbit n
  by_contra hb
  have hu := (hasUnboundedOrbit_iff_not_hasBoundedOrbit n).2 hb
  obtain ⟨k,hk,hkn,hno⟩ := obstruction hn hu
  obtain ⟨t,ht⟩ := h k hk
  have hy : 0 < shortcutStep^[t] n := by
    obtain ⟨i,hi⟩ := exists_collatzIterate_eq_shortcutIterate t n
    rw [← hi]
    exact iterate_collatzStep_pos hn i
  apply hno t (ht _ hy _)
  exact (Nat.mul_le_mul_left _ (Nat.le_succ _)).trans
    ((cone t n).trans (Nat.mul_le_mul_left _ hkn))

theorem period_iff : NoDivergentOrbit ↔ PeriodTest := by
  refine ⟨?_, fun h => of_cone (periodTest_cone h)⟩
  intro h k hk
  obtain ⟨t, ht⟩ := (eventual h hk).exists
  exact ⟨t, fun y hy _ => ht y hy⟩

theorem cone_iff : NoDivergentOrbit ↔ ConeTest :=
  ⟨fun h => periodTest_cone (period_iff.mp h), of_cone⟩

#print axioms small_iff
#print axioms eventual
#print axioms periodTest_cone
#print axioms lower
#print axioms obstruction
#print axioms of_cone
#print axioms period_iff
#print axioms cone_iff
end CollatzConjecture.SquareTrit
