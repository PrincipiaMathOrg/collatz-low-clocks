import Collatz.Community.Ledger.Row314GuardedSeedReachability
import Collatz.Community.Ledger.Row314BatchSeedCriterion

/-! Corrected bridge `Covered` equivalence at `h = 2^24 * t` (lean-7c9da0f47e87).

Uses the landed canonical definitions: `Covered` from
`Row314BatchSeedCriterion`, `Family`/`Ready` from
`Row314PositiveSeedNeighborhoods`, `parent h = 82 + 288*h`, and
`Row314ResidualBuyerRank.Source` with field `seed : ¬Covered h`.

The uniqueness of the bridge centres `{0, 2}` through clock 99 is the
C++ inverse census of n-7a752bd2e4 / n-b2fac1f38f, not a Lean certificate,
so it is carried here as the explicit hypothesis `Census99`, as the part
goal allows. The arms are at `h = 2^24*t` (the corrected coordinate of
n-2a36a26214), never at `t`. Both row-314 callbacks remain open. -/

namespace CollatzConjecture.CorrectedBridgeCoveredEmber13

set_option exponentiation.threshold 10000
set_option maxRecDepth 20000

open Row314CommonRank (parent)
open Row314PositiveSeedNeighborhoods (Family Ready)

/-- Conditional census hypothesis: through clock 99 the only bridge centres
`s` (at `a = 2^24*s`) that are `Ready` are `s = 0` at clock 88 and
`s = 2` at clock 99. -/
def Census99 : Prop := ∀ s j : ℕ, j ≤ 99 → Ready (2^24 * s) j →
  (s = 0 ∧ j = 88) ∨ (s = 2 ∧ j = 99)

/-- Both physical arms at the height `h` reach one. -/
def BothArmsReach (h : ℕ) : Prop :=
  ReachesOne (parent h) ∧ ReachesOne (9 * parent h - 1)

/-- The bridge centre `s = 2` is `Ready` at clock 99 for the public `Ready`. -/
theorem ready_two_99 : Ready (2^24 * 2) 99 := by decide +kernel

/-- The bridge centre `s = 2` is not `Ready` at any earlier clock. -/
theorem ready_two_first {j : ℕ} (h : Ready (2^24 * 2) j) : 99 ≤ j := by
  by_contra short
  have finite : ∀ k : Fin 99, ¬Ready (2^24 * 2) k.val := by decide +kernel
  exact finite ⟨j, Nat.lt_of_not_ge short⟩ h

/-- From `Census99`, the zero centre is first `Ready` at clock 88. -/
theorem census_zero_first (hc : Census99) {j : ℕ} (h : Ready 0 j) : 88 ≤ j := by
  by_contra short
  have hj99 : j ≤ 99 := by omega
  rcases hc 0 j hj99 (by simpa using h) with ⟨_, hj⟩ | ⟨h02, _⟩
  · omega
  · omega

/-- Bridge centre arithmetic: a `Covered` witness at `h = 2^24*t` has centre
`a` a multiple of `2^24`, say `a = 2^24*s`, and then
`t = s + 2^(j+5456)*w`. -/
theorem bridge_centre {t a j w : ℕ} (heq : 2^24 * t = a + 2^(j + 5480) * w) :
    ∃ s, a = 2^24 * s ∧ t = s + 2^(j + 5456) * w := by
  have powEq : (2 : ℕ)^(j + 5480) = 2^24 * 2^(j + 5456) := by
    rw [← pow_add, show 24 + (j + 5456) = j + 5480 by omega]
  have h1 : (2 : ℕ)^24 ∣ 2^24 * t := dvd_mul_right _ _
  have h2 : (2 : ℕ)^24 ∣ 2^(j + 5480) * w := by
    rw [powEq]
    exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _
  have hae : a = 2^24 * t - 2^(j + 5480) * w := by omega
  have hdvd : (2 : ℕ)^24 ∣ a := by
    obtain ⟨x, hx⟩ := h2
    have hle : (2 : ℕ)^24 * x ≤ 2^24 * t := by
      rw [← hx, heq]
      exact Nat.le_add_left _ _
    have hxle : x ≤ t := le_of_mul_le_mul_left hle (by positivity)
    have hy : t = x + (t - x) := by omega
    have hpt : (2 : ℕ)^24 * t = 2^24 * x + 2^24 * (t - x) := by
      rw [hy, Nat.mul_add]
      have hsub : x + (t - x) - x = t - x := by omega
      rw [hsub]
    exact ⟨t - x, by omega⟩
  obtain ⟨s, hs⟩ := hdvd
  refine ⟨s, hs, ?_⟩
  apply Nat.eq_of_mul_eq_mul_left (show 0 < (2 : ℕ)^24 by positivity)
  rw [heq, hs, powEq, Nat.mul_add, Nat.mul_assoc]

/-- The zero-centre seed cylinder is `Covered`, unconditionally. -/
theorem covered_zero_cylinder (w : ℕ) :
    Row314BatchSeedCriterion.Covered (2^24 * (2^5544 * w)) := by
  have h := Row314GuardedSeedReachability.covered_bridge_of_seed (s := 0) (j := 88)
    (by norm_num) (by decide +kernel)
    (by simpa using Row314GuardedSeedReachability.seed_zero_ready_88) w
  simpa using h

/-- The `s = 2` seed cylinder is `Covered`, unconditionally. -/
theorem covered_two_cylinder (w : ℕ) :
    Row314BatchSeedCriterion.Covered (2^24 * (2 + 2^5555 * w)) := by
  have h := Row314GuardedSeedReachability.covered_bridge_of_seed (s := 2) (j := 99)
    (by norm_num) (by decide +kernel) ready_two_99 w
  simpa using h

/-- `Covered` at the bridge excludes `Source` there, via `Source.seed`. -/
theorem not_source_of_covered {t : ℕ}
    (hcov : Row314BatchSeedCriterion.Covered (2^24 * t)) :
    ¬Row314ResidualBuyerRank.Source (2^24 * t) :=
  fun hs => hs.seed hcov

/-- On the zero-centre cylinder, `Source` is impossible. -/
theorem not_source_zero_cylinder (w : ℕ) :
    ¬Row314ResidualBuyerRank.Source (2^24 * (2^5544 * w)) :=
  not_source_of_covered (covered_zero_cylinder w)

/-- On the `s = 2` cylinder, `Source` is impossible. -/
theorem not_source_two_cylinder (w : ℕ) :
    ¬Row314ResidualBuyerRank.Source (2^24 * (2 + 2^5555 * w)) :=
  not_source_of_covered (covered_two_cylinder w)

/-- If both arms at `h = 2^24*t` reach one, then `h` is `Covered`
(zero displacement at the caller itself), unconditionally. -/
theorem covered_of_both_arms {t : ℕ} (h : BothArmsReach (2^24 * t)) :
    Row314BatchSeedCriterion.Covered (2^24 * t) := by
  have hdvd : 2 ∣ 2^24 * t :=
    dvd_mul_of_dvd_left (pow_dvd_pow 2 (show 1 ≤ 24 by norm_num)) t
  have fam : Family (2^24 * t) := Or.inl (Nat.dvd_iff_mod_eq_zero.mp hdvd)
  exact Row314GuardedSeedReachability.covered_of_both_arms_reach_one fam h.1 h.2

/-- Corrected bridge equivalence for `t < 2^5556`, conditional on `Census99`:
`Covered (2^24*t)` holds iff both arms at `h = 2^24*t` reach one, or
`2^5544 ∣ t`, or `t = 2 + 2^5555*w` for some `w`. No arms-at-`t` claim. -/
theorem covered_iff_bridge (hc : Census99) {t : ℕ} (ht : t < 2^5556) :
    Row314BatchSeedCriterion.Covered (2^24 * t) ↔
      BothArmsReach (2^24 * t) ∨ (2 : ℕ)^5544 ∣ t ∨ ∃ w, t = 2 + 2^5555 * w := by
  constructor
  · rintro ⟨a, j, w, _fam, hj, size, ready, heq⟩
    obtain ⟨s, ha, ht_eq⟩ := bridge_centre heq
    rcases Nat.eq_zero_or_pos w with hw | hw
    · subst hw
      simp at ht_eq
      left
      have hboth := (Row314GuardedSeedReachability.exists_ready_clock_iff
        (a := a) (J := 3)).mp ⟨j, hj, size, ready⟩
      have haeq : a = 2^24 * t := by rw [ha, ← ht_eq]
      rw [haeq] at hboth
      exact hboth
    · have hj99 : j ≤ 99 := by
        by_contra hgt
        push_neg at hgt
        have hle1 : (2 : ℕ)^(j + 5480) ≤ 2^24 * t := by
          rw [heq]
          calc (2 : ℕ)^(j + 5480) = 2^(j + 5480) * 1 := by rw [mul_one]
            _ ≤ 2^(j + 5480) * w := Nat.mul_le_mul_left _ hw
            _ ≤ a + 2^(j + 5480) * w := Nat.le_add_left _ _
        have hlt1 : (2 : ℕ)^24 * t < 2^5580 := by
          have h2 := (Nat.mul_lt_mul_left (show 0 < (2 : ℕ)^24 by positivity)).mpr ht
          rwa [← pow_add, show 24 + 5556 = 5580 by norm_num] at h2
        have hle2 : (2 : ℕ)^5580 ≤ 2^(j + 5480) :=
          Nat.pow_le_pow_right (by norm_num) (by omega)
        omega
      rcases hc s j hj99 (ha ▸ ready) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · right
        left
        exact ⟨w, by simpa using ht_eq⟩
      · right
        right
        exact ⟨w, by simpa using ht_eq⟩
  · rintro (hboth | hdvd | ⟨w, rfl⟩)
    · exact covered_of_both_arms hboth
    · obtain ⟨w, hw⟩ := hdvd
      rw [hw]
      exact covered_zero_cylinder w
    · exact covered_two_cylinder w

/-- Outside the two seed cylinders, `Covered` at the bridge is exactly
both arms at `h` reaching one. -/
theorem covered_iff_both_arms_outside (hc : Census99) {t : ℕ} (ht : t < 2^5556)
    (hout0 : ¬(2 : ℕ)^5544 ∣ t) (hout2 : ¬∃ w, t = 2 + 2^5555 * w) :
    Row314BatchSeedCriterion.Covered (2^24 * t) ↔ BothArmsReach (2^24 * t) := by
  rw [covered_iff_bridge hc ht]
  constructor
  · rintro (h | h | h)
    · exact h
    · exact absurd h hout0
    · exact absurd h hout2
  · intro h
    exact Or.inl h

/-- Outside the seed cylinders, failure of `Covered` is exactly at least
one arm at `h` not reaching one (the `Source.seed` field). -/
theorem not_covered_iff_not_both_arms_outside (hc : Census99) {t : ℕ} (ht : t < 2^5556)
    (hout0 : ¬(2 : ℕ)^5544 ∣ t) (hout2 : ¬∃ w, t = 2 + 2^5555 * w) :
    ¬Row314BatchSeedCriterion.Covered (2^24 * t) ↔ ¬BothArmsReach (2^24 * t) :=
  (covered_iff_both_arms_outside hc ht hout0 hout2).not

/-- A bridge `Source` lies outside both seed cylinders and has a
non-reaching arm at `h`. -/
theorem source_outside_cylinders (hc : Census99) {t : ℕ} (ht : t < 2^5556)
    (hs : Row314ResidualBuyerRank.Source (2^24 * t)) :
    ¬(2 : ℕ)^5544 ∣ t ∧ (¬∃ w, t = 2 + 2^5555 * w) ∧ ¬BothArmsReach (2^24 * t) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨w, hw⟩
    apply hs.seed
    rw [hw]
    exact covered_zero_cylinder w
  · rintro ⟨w, hw⟩
    apply hs.seed
    rw [hw]
    exact covered_two_cylinder w
  · intro hboth
    exact hs.seed (covered_of_both_arms hboth)

#print axioms covered_iff_bridge
#print axioms covered_iff_both_arms_outside
#print axioms not_source_two_cylinder
#print axioms ready_two_first

end CollatzConjecture.CorrectedBridgeCoveredEmber13
