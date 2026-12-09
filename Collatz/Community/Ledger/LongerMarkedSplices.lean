import Collatz.Community.Ledger.InitialSiblingDepth
import Collatz.Ledger.ShortcutOddCountMoment
import Collatz.Community.Ledger.ForwardEditObstruction
import Collatz.Ledger.MinimumScoreDownstream

/-!
# Additional actual inverse splices for the least-score argument

The first seven-odd-step word reuses InitialSiblingMerger.siblingWord.
The second belongs to the all-depth family proved below. The four ternary
classes miss the existing short expanding-ancestor and marked-splice tests.
These are actual shortcut paths; no assertion of orbit equidistribution is made.
-/

namespace CollatzConjecture.LongerMarkedSplices

open Function

set_option maxRecDepth 10000
set_option maxHeartbeats 3000000

def secondFamilyWord (r : ℕ) : List ℕ := List.replicate r 1 ++ [2, 1, 1, 3]

theorem secondFamilyWord_length (r : ℕ) : (secondFamilyWord r).length = r + 4 := by
  simp [secondFamilyWord]

theorem secondFamilyWord_sum (r : ℕ) : (secondFamilyWord r).sum = r + 7 := by
  simp [secondFamilyWord]

theorem secondFamilyWord_positive (r : ℕ) : ∀ a ∈ secondFamilyWord r, 0 < a := by
  intro a ha
  change a ∈ List.replicate r 1 ++ [2, 1, 1, 3] at ha
  rcases List.mem_append.mp ha with h | h
  · have he := (List.mem_replicate.mp h).2
    omega
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with h | h | h | h <;> omega

theorem secondFamilyWord_numerator (r : ℕ) :
    wordNumerator (secondFamilyWord r) = 3 ^ (r + 4) + 22 * 2 ^ r := by
  induction r with
  | zero => norm_num [secondFamilyWord, wordNumerator]
  | succ r ih =>
    have hw : secondFamilyWord (r + 1) = 1 :: secondFamilyWord r := by
      simp [secondFamilyWord, List.replicate_succ]
    rw [hw, wordNumerator, secondFamilyWord_length, ih]
    simp only [pow_one]
    rw [show r + 1 + 4 = (r + 4) + 1 by omega, pow_succ, pow_succ]
    ring

/-- A variable-length genuine splice. The two displayed integer identities
are the complete arithmetic certificate; the affine realization theorem
supplies every intermediate division. -/
theorem second_family_affineWord {r q x u : ℕ} (hx : Odd x)
    (hshape : u + 1 = 2 ^ (r + 1) * q)
    (hres : 3 ^ (r + 3) * q = 32 * x + 7) :
    AffineWord (secondFamilyWord r) u (shortcutStep x) := by
  have hs : 2 * shortcutStep x = 3 * x + 1 := by
    rw [shortcutStep, ite_eq_right (Nat.not_even_iff_odd.mpr hx)]
    have := Nat.odd_iff.mp hx
    omega
  apply affineWord_of_formula
  rw [secondFamilyWord_sum, secondFamilyWord_length, secondFamilyWord_numerator]
  calc
    2 ^ (r + 7) * shortcutStep x = 2 ^ r * 64 * (2 * shortcutStep x) := by
      rw [pow_add]
      norm_num
      ring
    _ = 2 ^ r * 64 * (3 * x + 1) := by rw [hs]
    _ = 6 * 2 ^ r * (3 ^ (r + 3) * q) + 22 * 2 ^ r := by rw [hres]; ring
    _ = 3 ^ (r + 4) * (2 ^ (r + 1) * q) + 22 * 2 ^ r := by
      rw [show r + 4 = (r + 3) + 1 by omega, pow_succ, pow_succ]
      ring
    _ = 3 ^ (r + 4) * (u + 1) + 22 * 2 ^ r := by rw [hshape]
    _ = 3 ^ (r + 4) * u + (3 ^ (r + 4) + 22 * 2 ^ r) := by ring

theorem second_family_shortcut {r q x u : ℕ} (hx : Odd x)
    (hshape : u + 1 = 2 ^ (r + 1) * q)
    (hres : 3 ^ (r + 3) * q = 32 * x + 7) :
    shortcutStep^[r + 7] u = shortcutStep x := by
  simpa only [secondFamilyWord_sum] using InitialSiblingMerger.shortcut_of_affineWord
    (second_family_affineWord hx hshape hres) (secondFamilyWord_positive r)

def firstWord : List ℕ := [1, 1, 1, 1, 2, 1, 3]
def secondWord : List ℕ := secondFamilyWord 3

def ExtraSpliceClasses (x : ℕ) : Prop :=
  x % 2187 = 592 ∨ x % 2187 = 2050 ∨ x % 2187 = 1435 ∨ x % 2187 = 2164

/-- The first word is an existing initial-sibling construction, now placed
in explicit new unit classes. Its word algebra is reused, not reproved. -/
theorem first_classes_certificate {x : ℕ} (hx : Odd x)
    (hres : x % 2187 = 592 ∨ x % 2187 = 2050) :
    ∃ u : ℕ, Odd u ∧ ¬3 ∣ u ∧ u < x ∧ 729 * u + 569 = 512 * x ∧
      AffineWord firstWord u (shortcutStep x) ∧
      shortcutStep^[10] u = shortcutStep x ∧ shortcutOddCount 10 u = 7 := by
  let k := x / 729
  let q := 13 + 16 * k
  let u := 415 + 512 * k
  have hshape : x = 592 + 729 * k := by dsimp [k]; omega
  have huo : Odd u := Nat.odd_iff.mpr (by dsimp [u]; omega)
  have huunit : ¬3 ∣ u := by
    rw [Nat.dvd_iff_mod_eq_zero]
    dsimp [u, k]
    omega
  have humod : u % 1024 = 927 := by
    have := Nat.odd_iff.mp hx
    dsimp [u]
    omega
  have hw : AffineWord firstWord u (shortcutStep x) := by
    have h := InitialSiblingMerger.initial_sibling_affineWord (s := 2) (t := 7)
      (q := q) (n := x) (z := u) (by decide) (by decide)
      (Nat.not_even_iff_odd.mpr hx)
      (by dsimp [u, q]; omega)
      (by dsimp [q]; omega)
    exact h
  have ht : shortcutStep^[10] u = shortcutStep x := by
    have hh := InitialSiblingMerger.shortcut_of_affineWord hw (by simp [firstWord])
    rw [show firstWord.sum = 10 by decide] at hh
    exact hh
  have hc : shortcutOddCount 10 u = 7 := by
    calc
      shortcutOddCount 10 u = shortcutOddCount 10 (u % 2 ^ 10) :=
        (shortcutOddCount_mod_pow 10 u).symm
      _ = shortcutOddCount 10 927 := by rw [show (2 : ℕ) ^ 10 = 1024 by decide, humod]
      _ = 7 := by decide
  exact ⟨u, huo, huunit, by dsimp [u]; omega, by dsimp [u]; omega, hw, ht, hc⟩

/-- The second new word supplies two additional unit classes. -/
theorem second_classes_certificate {x : ℕ} (hx : Odd x)
    (hres : x % 2187 = 1435 ∨ x % 2187 = 2164) :
    ∃ u : ℕ, Odd u ∧ ¬3 ∣ u ∧ u < x ∧ 729 * u + 617 = 512 * x ∧
      AffineWord secondWord u (shortcutStep x) ∧
      shortcutStep^[10] u = shortcutStep x ∧ shortcutOddCount 10 u = 7 := by
  let k := x / 729
  let q := 31 + 32 * k
  let u := 495 + 512 * k
  have hshape : x = 706 + 729 * k := by dsimp [k]; omega
  have huo : Odd u := Nat.odd_iff.mpr (by dsimp [u]; omega)
  have huunit : ¬3 ∣ u := by
    rw [Nat.dvd_iff_mod_eq_zero]
    dsimp [u, k]
    omega
  have humod : u % 1024 = 1007 := by
    have := Nat.odd_iff.mp hx
    dsimp [u]
    omega
  have hw : AffineWord secondWord u (shortcutStep x) := second_family_affineWord (r := 3) (q := q) hx
    (by dsimp [u, q]; omega) (by dsimp [q]; omega)
  have ht : shortcutStep^[10] u = shortcutStep x := by
    simpa only [secondWord, secondFamilyWord_sum] using
      InitialSiblingMerger.shortcut_of_affineWord hw (secondFamilyWord_positive 3)
  have hc : shortcutOddCount 10 u = 7 := by
    calc
      shortcutOddCount 10 u = shortcutOddCount 10 (u % 2 ^ 10) :=
        (shortcutOddCount_mod_pow 10 u).symm
      _ = shortcutOddCount 10 1007 := by rw [show (2 : ℕ) ^ 10 = 1024 by decide, humod]
      _ = 7 := by decide
  exact ⟨u, huo, huunit, by dsimp [u]; omega, by dsimp [u]; omega, hw, ht, hc⟩

/-- All four classes have a positive odd unit visitor with seven odd inputs
at clock ten into the next shortcut state. This holds for every odd x,
without a marked-phase or first-exponent-one hypothesis. -/
theorem extra_classes_splice {x : ℕ} (hx : Odd x) (hres : ExtraSpliceClasses x) :
    ∃ u : ℕ, Odd u ∧ ¬3 ∣ u ∧ u < x ∧
      shortcutStep^[10] u = shortcutStep x ∧ shortcutOddCount 10 u = 7 := by
  rcases hres with h | h | h | h
  · obtain ⟨u, ho, hu, hlt, _, _, ht, hc⟩ := first_classes_certificate hx (Or.inl h)
    exact ⟨u, ho, hu, hlt, ht, hc⟩
  · obtain ⟨u, ho, hu, hlt, _, _, ht, hc⟩ := first_classes_certificate hx (Or.inr h)
    exact ⟨u, ho, hu, hlt, ht, hc⟩
  · obtain ⟨u, ho, hu, hlt, _, _, ht, hc⟩ := second_classes_certificate hx (Or.inl h)
    exact ⟨u, ho, hu, hlt, ht, hc⟩
  · obtain ⟨u, ho, hu, hlt, _, _, ht, hc⟩ := second_classes_certificate hx (Or.inr h)
    exact ⟨u, ho, hu, hlt, ht, hc⟩

/-- These are additional to the existing explicit one-, three- and six-clock
expanding-ancestor classes and the existing two-class marked splice. -/
theorem extra_classes_miss_previous_tests {x : ℕ} (h : ExtraSpliceClasses x) :
    x % 9 ≠ 2 ∧ x % 9 ≠ 8 ∧ x % 27 ≠ 13 ∧ x % 27 ≠ 22 ∧
      x % 243 ≠ 10 ∧ x % 243 ≠ 91 ∧ x % 243 ≠ 40 ∧ x % 243 ≠ 121 := by
  dsimp [ExtraSpliceClasses] at h
  omega

#print axioms second_family_affineWord
#print axioms first_classes_certificate
#print axioms second_classes_certificate
#print axioms extra_classes_splice
#print axioms extra_classes_miss_previous_tests

/-!
# Least-score consequences of the longer actual inverse splices

This supplies an additional all-depth splice family and four new finite
classes to the existing minimum-score argument. It does not assert an
occupation upper bound or discharge the divergence obligation.
-/


open Function

set_option maxRecDepth 10000
set_option maxHeartbeats 3000000

/-- The accepted general affine-word slope theorem supplies the exact
odd-input count of the new variable-length family. -/
theorem second_family_profile {r q x u : ℕ} (hx : Odd x)
    (hshape : u + 1 = 2 ^ (r + 1) * q)
    (hres : 3 ^ (r + 3) * q = 32 * x + 7) :
    shortcutStep^[r + 7] u = shortcutStep x ∧ shortcutOddCount (r + 7) u = r + 4 := by
  have hw := second_family_affineWord hx hshape hres
  have hs := ForwardWordSlope.shortcutSlope_affineWord hw (secondFamilyWord_positive r)
  rw [shortcutSlope_eq_three_pow, secondFamilyWord_sum, secondFamilyWord_length] at hs
  exact ⟨second_family_shortcut hx hshape hres,
    Nat.pow_right_injective (by decide : 2 ≤ (3 : ℕ)) hs⟩

/-- Every member of the longer family forces its actual homogeneous gain
to have already been inherited by a least-score forward path. -/
theorem second_family_prefix_gain {n x u r q j : ℕ}
    (hn : 0 < n) (hu : HasUnboundedOrbit n)
    (hmin : ∀ v, 0 < v → ¬3 ∣ v → HasUnboundedOrbit v →
      shortcutLimitScore n ≤ shortcutLimitScore v)
    (hx : Odd x) (hhit : shortcutStep^[j] n = x)
    (hupos : 0 < u) (hunit : ¬3 ∣ u)
    (hshape : u + 1 = 2 ^ (r + 1) * q)
    (hres : 3 ^ (r + 3) * q = 32 * x + 7) :
    3 ^ (r + 3) * 2 ^ j ≤ 2 ^ (r + 6) * 3 ^ shortcutOddCount j n := by
  obtain ⟨ht, hc⟩ := second_family_profile hx hshape hres
  have hmeet : shortcutStep^[r + 7] u = shortcutStep^[j + 1] n := by
    have hh : shortcutStep^[j + 1] n = shortcutStep x := by
      rw [iterate_succ_apply', hhit]
    exact ht.trans hh.symm
  have hcomparison := shortcut_downstream_gain_le_of_minimizing_limitScore
    hn hu hmin hupos hunit hmeet
  have hp : shortcutOddCount (j + 1) n = shortcutOddCount j n + 1 := by
    rw [shortcutOddCount_add, hhit]
    simp [shortcutOddCount, Nat.not_even_iff_odd.mpr hx]
  rw [hc, hp, pow_succ (2 : ℕ) j,
    show r + 4 = (r + 3) + 1 by omega, pow_succ (3 : ℕ) (r + 3),
    show r + 7 = (r + 6) + 1 by omega, pow_succ (2 : ℕ) (r + 6),
    pow_succ (3 : ℕ) (shortcutOddCount j n)] at hcomparison
  nlinarith only [hcomparison]

/-- The four additional classes require inherited gain at least 729/512,
at any odd visit and without a marked-phase restriction. -/
theorem extra_classes_prefix_gain {n x j : ℕ}
    (hn : 0 < n) (hu : HasUnboundedOrbit n)
    (hmin : ∀ v, 0 < v → ¬3 ∣ v → HasUnboundedOrbit v →
      shortcutLimitScore n ≤ shortcutLimitScore v)
    (hx : Odd x) (hhit : shortcutStep^[j] n = x) (hres : ExtraSpliceClasses x) :
    729 * 2 ^ j ≤ 512 * 3 ^ shortcutOddCount j n := by
  obtain ⟨u, huo, hunit, _, ht, hc⟩ := extra_classes_splice hx hres
  have hmeet : shortcutStep^[10] u = shortcutStep^[j + 1] n := by
    have hh : shortcutStep^[j + 1] n = shortcutStep x := by
      rw [iterate_succ_apply', hhit]
    exact ht.trans hh.symm
  have hcomparison := shortcut_downstream_gain_le_of_minimizing_limitScore
    hn hu hmin huo.pos hunit hmeet
  have hp : shortcutOddCount (j + 1) n = shortcutOddCount j n + 1 := by
    rw [shortcutOddCount_add, hhit]
    simp [shortcutOddCount, Nat.not_even_iff_odd.mpr hx]
  rw [hc, hp, pow_succ (2 : ℕ) j, pow_succ (3 : ℕ) (shortcutOddCount j n)] at hcomparison
  norm_num at hcomparison
  omega

/-- A least-score positive odd start avoids all four new classes. -/
theorem extra_classes_excluded_at_minimizing_limitScore {x : ℕ}
    (hx : Odd x) (hu : HasUnboundedOrbit x)
    (hmin : ∀ v, 0 < v → ¬3 ∣ v → HasUnboundedOrbit v →
      shortcutLimitScore x ≤ shortcutLimitScore v) : ¬ExtraSpliceClasses x := by
  intro hres
  have h := extra_classes_prefix_gain hx.pos hu hmin hx (j := 0) rfl hres
  norm_num [shortcutOddCount] at h

/-- Even after allowing the old 81/64 gain budget, a least-score path
cannot visit any of these additional classes while that budget lasts. -/
theorem extra_classes_excluded_under_short_gain {n x j : ℕ}
    (hn : 0 < n) (hu : HasUnboundedOrbit n)
    (hmin : ∀ v, 0 < v → ¬3 ∣ v → HasUnboundedOrbit v →
      shortcutLimitScore n ≤ shortcutLimitScore v)
    (hx : Odd x) (hhit : shortcutStep^[j] n = x)
    (hlow : 64 * 3 ^ shortcutOddCount j n ≤ 81 * 2 ^ j) : ¬ExtraSpliceClasses x := by
  intro hres
  have h := extra_classes_prefix_gain hn hu hmin hx hhit hres
  have hp : 0 < (2 : ℕ) ^ j := by positivity
  omega

/-- Each new ternary class has an explicit marked instance; both source
and target data refer to actual integer shortcut trajectories. -/
theorem marked_examples :
    (2779 % 2187 = 592 ∧ 2779 % 16 = 11 ∧
      shortcutStep^[10] 1951 = shortcutStep 2779 ∧ shortcutOddCount 10 1951 = 7) ∧
    (17359 % 2187 = 2050 ∧ 17359 % 16 = 15 ∧
      shortcutStep^[10] 12191 = shortcutStep 17359 ∧ shortcutOddCount 10 12191 = 7) ∧
    (1435 % 2187 = 1435 ∧ 1435 % 16 = 11 ∧
      shortcutStep^[10] 1007 = shortcutStep 1435 ∧ shortcutOddCount 10 1007 = 7) ∧
    (4351 % 2187 = 2164 ∧ 4351 % 16 = 15 ∧
      shortcutStep^[10] 3055 = shortcutStep 4351 ∧ shortcutOddCount 10 3055 = 7) := by
  decide

#print axioms second_family_profile
#print axioms second_family_prefix_gain
#print axioms extra_classes_prefix_gain
#print axioms extra_classes_excluded_at_minimizing_limitScore
#print axioms extra_classes_excluded_under_short_gain
#print axioms marked_examples

end CollatzConjecture.LongerMarkedSplices
