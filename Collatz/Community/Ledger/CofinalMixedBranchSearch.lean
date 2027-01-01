import Collatz.Community.Ledger.AdaptiveMixedBranchLift

/-! Formalizes n-b80e3d8234 (requested by @kelvinleung): at a specified cofactor
`t0`, a valid same-source mixed `Branch` centered at `t0` whose sources are
cofinally full-horizon live exists exactly when a finite Boolean search over
actual orbit receipts succeeds.  The search is bounded by a supplied source
contraction `shortcutSlope h n < 2^h` (forward clocks) and by supplied orbit
caps `M x` for every `0 < x < n` (backward clocks).  Sufficiency is
`AdaptiveMixedBranchLift.lift` at minimal dyadic depth; necessity cancels the
period from the affine fee and shortens backward clocks by a cycle period. -/

namespace CollatzConjecture.CofinalMixedBranchSearch

open Function TriplingOneFamilySparseRequests
open AdaptiveMixedSourceRule AdaptiveMixedBranchLift

theorem two_adic_mul {x y : ℕ} (xp : 0 < x) (yp : 0 < y) :
    (x*y).factorization 2 = x.factorization 2 + y.factorization 2 := by
  rw [Nat.factorization_mul xp.ne' yp.ne', Finsupp.add_apply]

theorem slope_pos (k n : ℕ) : 0 < shortcutSlope k n := by
  rw [shortcutSlope_eq_three_pow]
  positivity

theorem iterate_pos {y : ℕ} (hy : 0 < y) (k : ℕ) : 0 < shortcutStep^[k] y := by
  have h := shortcutSlope_mul_le_shortcutIterate k y
  rcases Nat.eq_zero_or_pos (shortcutStep^[k] y) with z | z
  · rw [z, Nat.mul_zero] at h
    exact absurd h (Nat.not_le.mpr (Nat.mul_pos (slope_pos k y) hy))
  · exact z

/-- Source noncontraction through depth `N`, as a Boolean. -/
def slopeTest (n N : ℕ) : Bool :=
  (List.range (N+1)).all fun k => decide (2^k ≤ shortcutSlope k n)

theorem slopeTest_iff {n N : ℕ} : slopeTest n N = true ↔ ∀ k ≤ N, 2^k ≤ shortcutSlope k n := by
  unfold slopeTest
  rw [List.all_eq_true]
  constructor
  · intro h k hk
    exact of_decide_eq_true (h k (List.mem_range.mpr (by omega)))
  · intro h k hk
    exact decide_eq_true (h k (by have := List.mem_range.mp hk; omega))

/-- One arm record: forward clock `i`, base `y`, backward clock `j`. -/
def recordOK (a b n s i y j : ℕ) : Bool :=
  decide (0 < y ∧ shortcutStep^[i] a = shortcutStep^[j] y ∧
    2^j * b * shortcutSlope i a ≤ 2^i * s * shortcutSlope j y) &&
    slopeTest n (s.factorization 2 + neededDepth i b)

/-- Finite search for one arm: forward clocks below `v2 b + h - v2 s`,
bases below the source, backward clocks below the cap of the base. -/
def armSearch (a b n s h : ℕ) (M : ℕ → ℕ) : Bool :=
  (List.range (b.factorization 2 + h - s.factorization 2)).any fun i =>
    (List.range n).any fun y => (List.range (M y)).any fun j => recordOK a b n s i y j

/-- The finite test at cofactor `t0`.  If `h ≤ v2 s` there is no candidate. -/
def search (r : RequestRay) (t0 h : ℕ) (M : ℕ → ℕ) : Bool :=
  decide (r.sourceStride.factorization 2 < h) &&
    armSearch (parent r t0) r.parentStride (source r t0) r.sourceStride h M &&
    armSearch (9*parent r t0-1) (9*r.parentStride) (source r t0) r.sourceStride h M

theorem cycle_shift {y c d j : ℕ} (rep : shortcutStep^[c] y = shortcutStep^[d] y)
    (cd : c < d) (cj : c ≤ j) : shortcutStep^[j + (d-c)] y = shortcutStep^[j] y := by
  have e1 : j + (d-c) = (j-c) + d := by omega
  have e2 : j = (j-c) + c := by omega
  rw [e1, iterate_add_apply, ← rep, ← iterate_add_apply, ← e2]

/-- A backward clock can be shortened below the orbit cap of its base,
keeping the meeting point and the fee: drop one cycle period at a time,
using `shortcutSlope p z ≤ 2^p` at a repeated positive point `z`. -/
theorem shorten {y m A F G : ℕ} (hy : 0 < y) (cap : ∀ k, shortcutStep^[k] y ≤ m) :
    ∀ j, shortcutStep^[j] y = A → 2^j * F ≤ G * shortcutSlope j y →
      ∃ j' < m, shortcutStep^[j'] y = A ∧ 2^j' * F ≤ G * shortcutSlope j' y := by
  intro j
  induction j using Nat.strong_induction_on with
  | _ j ih =>
  intro hA hF
  by_cases hj : j < m
  · exact ⟨j, hj, hA, hF⟩
  have card : (Finset.Icc 1 m).card < (Finset.range (m+1)).card := by simp
  have maps : ∀ k ∈ Finset.range (m+1), (fun k => shortcutStep^[k] y) k ∈ Finset.Icc 1 m :=
    fun k _ => Finset.mem_Icc.mpr ⟨iterate_pos hy k, cap k⟩
  obtain ⟨k1, m1, k2, m2, ne, same⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to card maps
  have b1 := Finset.mem_range.mp m1
  have b2 := Finset.mem_range.mp m2
  obtain ⟨c, d, rep, cd, dm⟩ : ∃ c d, shortcutStep^[c] y = shortcutStep^[d] y ∧ c < d ∧ d ≤ m := by
    rcases Nat.lt_or_gt_of_ne ne with lt | gt
    · exact ⟨k1, k2, same, lt, by omega⟩
    · exact ⟨k2, k1, same.symm, gt, by omega⟩
  let p := d - c
  let j' := j - p
  have jEq : j = j' + p := by omega
  have cj : c ≤ j' := by omega
  have back : shortcutStep^[j'] y = A := by
    rw [← cycle_shift rep cd cj, ← jEq]
    exact hA
  let z := shortcutStep^[j'] y
  have zp : 0 < z := iterate_pos hy j'
  have zfix : shortcutStep^[p] z = z := by
    change shortcutStep^[p] (shortcutStep^[j'] y) = shortcutStep^[j'] y
    rw [← iterate_add_apply, Nat.add_comm]
    exact cycle_shift rep cd cj
  have periodSlope : shortcutSlope p z ≤ 2^p := by
    have hs := shortcutSlope_mul_le_shortcutIterate p z
    rw [zfix] at hs
    exact Nat.le_of_mul_le_mul_right hs zp
  have split : shortcutSlope j y = shortcutSlope j' y * shortcutSlope p z := by
    rw [jEq, shortcutSlope_add]
  have scaled : 2^p * (2^j' * F) ≤ 2^p * (G * shortcutSlope j' y) := by
    calc
      2^p * (2^j' * F) = 2^j * F := by rw [jEq, pow_add]; ring
      _ ≤ G * shortcutSlope j y := hF
      _ = G * shortcutSlope j' y * shortcutSlope p z := by rw [split]; ring
      _ ≤ G * shortcutSlope j' y * 2^p := Nat.mul_le_mul_left _ periodSlope
      _ = _ := by ring
  exact ih j' (by omega) back (Nat.le_of_mul_le_mul_left scaled (by positivity))

/-- Necessity for one arm: a checked arm on a branch of period `D` whose
source progression is noncontracting through `v2 (s D)` yields a record
passing the finite search. -/
theorem arm_record {r : RequestRay} {t0 D c a h : ℕ} {M : ℕ → ℕ}
    {w : MixedAffineSourceRule.Arm} (cp : 0 < c) (Dp : 0 < D)
    (contract : shortcutSlope h (source r t0) < 2^h)
    (caps : ∀ x, 0 < x → x < source r t0 → ∀ j, shortcutStep^[j] x ≤ M x)
    (ok : MixedAffineSourceRule.armOK (reindex r t0 D) a (c*D) w = true)
    (test : ∀ k ≤ r.sourceStride.factorization 2 + D.factorization 2,
      2^k ≤ shortcutSlope k (source r t0)) :
    armSearch a c (source r t0) r.sourceStride h M = true := by
  obtain ⟨pos, lt, le, dvdF, dvdB, meet, eq⟩ : 0 < w.base ∧ w.base < source r t0 ∧
      w.stride ≤ r.sourceStride * D ∧ 2^w.forward ∣ c*D ∧ 2^w.backward ∣ w.stride ∧
      shortcutStep^[w.forward] a = shortcutStep^[w.backward] w.base ∧
      shortcutSlope w.forward a*((c*D)/2^w.forward) =
        shortcutSlope w.backward w.base*(w.stride/2^w.backward) := of_decide_eq_true ok
  have fee : 2^w.backward * c * shortcutSlope w.forward a ≤
      2^w.forward * r.sourceStride * shortcutSlope w.backward w.base := by
    obtain ⟨P, hP⟩ := dvdF
    obtain ⟨Q, hQ⟩ := dvdB
    rw [hP, hQ, Nat.mul_div_cancel_left _ (by positivity),
      Nat.mul_div_cancel_left _ (by positivity)] at eq
    have scaled : (2^w.backward * c * shortcutSlope w.forward a) * D ≤
        (2^w.forward * r.sourceStride * shortcutSlope w.backward w.base) * D := by
      calc
        (2^w.backward * c * shortcutSlope w.forward a) * D =
            2^w.backward * shortcutSlope w.forward a * (c*D) := by ring
        _ = 2^w.backward * 2^w.forward * (shortcutSlope w.forward a * P) := by rw [hP]; ring
        _ = 2^w.forward * shortcutSlope w.backward w.base * (2^w.backward * Q) := by
          rw [eq]; ring
        _ = 2^w.forward * shortcutSlope w.backward w.base * w.stride := by rw [hQ]
        _ ≤ 2^w.forward * shortcutSlope w.backward w.base * (r.sourceStride * D) :=
          Nat.mul_le_mul_left _ le
        _ = _ := by ring
    exact Nat.le_of_mul_le_mul_right scaled Dp
  have depth : neededDepth w.forward c ≤ D.factorization 2 := by
    have := minimal_depth cp cp Dp dvdF dvdF
    rwa [max_self] at this
  have testN : ∀ k ≤ r.sourceStride.factorization 2 + neededDepth w.forward c,
      2^k ≤ shortcutSlope k (source r t0) := fun k hk => test k (by omega)
  have forward : w.forward < c.factorization 2 + h - r.sourceStride.factorization 2 := by
    by_contra no
    have big : h ≤ r.sourceStride.factorization 2 + neededDepth w.forward c := by
      unfold neededDepth
      omega
    exact absurd (testN h big) (Nat.not_le.mpr contract)
  obtain ⟨j', hj', hA, hF⟩ := shorten pos (caps w.base pos lt) w.backward rfl
    (F := c * shortcutSlope w.forward a) (G := 2^w.forward * r.sourceStride)
    (by rw [← Nat.mul_assoc]; exact fee)
  unfold armSearch
  refine List.any_eq_true.mpr ⟨w.forward, List.mem_range.mpr forward,
    List.any_eq_true.mpr ⟨w.base, List.mem_range.mpr lt,
      List.any_eq_true.mpr ⟨j', List.mem_range.mpr hj', ?_⟩⟩⟩
  refine Bool.and_eq_true_iff.mpr ⟨decide_eq_true ⟨pos, meet.trans hA.symm, ?_⟩,
    slopeTest_iff.mpr testN⟩
  rw [Nat.mul_assoc (2^j')]
  exact hF

/-- Sufficiency for one arm: a passing record is a numerical receipt with
source noncontraction through its own forced depth. -/
theorem receipt_of_search {a b n s h : ℕ} {M : ℕ → ℕ} (yes : armSearch a b n s h M = true) :
    ∃ w : Receipt a b n s, ∀ k ≤ s.factorization 2 + neededDepth w.forward b,
      2^k ≤ shortcutSlope k n := by
  obtain ⟨i, -, hi⟩ := List.any_eq_true.mp yes
  obtain ⟨y, hy, hy'⟩ := List.any_eq_true.mp hi
  obtain ⟨j, -, hj⟩ := List.any_eq_true.mp hy'
  obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp hj
  obtain ⟨pos, meet, fee⟩ := of_decide_eq_true h1
  exact ⟨⟨i, j, y, pos, List.mem_range.mp hy, meet, fee⟩, slopeTest_iff.mp h2⟩

/-- n-b80e3d8234: at cofactor `t0`, given a source contraction at horizon `h`
and orbit caps below the source, a valid branch centered at `t0` with
cofinally many full-horizon live sources exists iff the finite search passes. -/
theorem cofinal_branch_iff {r : RequestRay} {t0 h : ℕ} {M : ℕ → ℕ}
    (parentPos : 0 < parent r t0) (stridePos : 0 < r.parentStride)
    (sourceStridePos : 0 < r.sourceStride)
    (contract : shortcutSlope h (source r t0) < 2^h)
    (caps : ∀ x, 0 < x → x < source r t0 → ∀ j, shortcutStep^[j] x ≤ M x) :
    (∃ b : Branch, b.request = r ∧ b.offset = t0 ∧ b.valid = true ∧
      ∀ bound, ∃ u, bound < source r (t0 + b.period*u) ∧
        FullHorizonOccupancy.Live (source r (t0 + b.period*u))) ↔
      search r t0 h M = true := by
  constructor
  · rintro ⟨⟨req, off, D, lo, hi⟩, hr, ho, valid, cofinal⟩
    dsimp only at hr ho cofinal
    rw [hr, ho] at valid
    change (decide (t0 < D) && MixedAffineSourceRule.valid ⟨reindex r t0 D, lo, hi⟩) = true
      at valid
    obtain ⟨offLt, entryOK⟩ := Bool.and_eq_true_iff.mp valid
    have Dp : 0 < D := by have := of_decide_eq_true offLt; omega
    change ((decide (0 < parent r t0) &&
      MixedAffineSourceRule.armOK (reindex r t0 D) (parent r t0) (r.parentStride*D) lo) &&
      MixedAffineSourceRule.armOK (reindex r t0 D) (9*parent r t0-1)
        (9*(r.parentStride*D)) hi) = true at entryOK
    obtain ⟨left, right⟩ := Bool.and_eq_true_iff.mp entryOK
    obtain ⟨-, left⟩ := Bool.and_eq_true_iff.mp left
    rw [← Nat.mul_assoc] at right
    have sDp : 0 < r.sourceStride * D := Nat.mul_pos sourceStridePos Dp
    have test : ∀ k ≤ r.sourceStride.factorization 2 + D.factorization 2,
        2^k ≤ shortcutSlope k (source r t0) := by
      rw [← two_adic_mul sourceStridePos Dp,
        ← FullHorizonOccupancy.progression_iff _ _ sDp]
      intro K
      obtain ⟨u, far, live⟩ := cofinal K
      have shape : source r (t0 + D*u) = source r t0 + r.sourceStride*D*u := by
        unfold source
        ring
      rw [shape] at far live
      refine ⟨_, far, ?_, live⟩
      change (source r t0 + r.sourceStride*D*u) % (r.sourceStride*D) =
        source r t0 % (r.sourceStride*D)
      rw [Nat.add_mul_mod_self_left]
    have ls := arm_record stridePos Dp contract caps left test
    have hs := arm_record (by omega : 0 < 9*r.parentStride) Dp contract caps right test
    have small : r.sourceStride.factorization 2 < h := by
      by_contra no
      exact absurd (test h (by omega)) (Nat.not_le.mpr contract)
    unfold search
    exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨decide_eq_true small, ls⟩, hs⟩
  · intro yes
    unfold search at yes
    obtain ⟨both, hs⟩ := Bool.and_eq_true_iff.mp yes
    obtain ⟨-, ls⟩ := Bool.and_eq_true_iff.mp both
    obtain ⟨lo, lot⟩ := receipt_of_search ls
    obtain ⟨hi, hit⟩ := receipt_of_search hs
    refine ⟨lift lo hi, rfl, rfl, lift_valid lo hi parentPos stridePos, ?_⟩
    apply (cofinal_source_iff lo hi sourceStridePos).mpr
    intro k hk
    rcases le_total (neededDepth lo.forward r.parentStride)
        (neededDepth hi.forward (9*r.parentStride)) with hle | hle
    · rw [max_eq_right hle] at hk
      exact hit k hk
    · rw [max_eq_left hle] at hk
      exact lot k hk

#print axioms shorten
#print axioms arm_record
#print axioms cofinal_branch_iff

end CollatzConjecture.CofinalMixedBranchSearch
