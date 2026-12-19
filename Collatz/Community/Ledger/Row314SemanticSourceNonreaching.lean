import Collatz.Community.Ledger.Row314ResidualBuyerRank
import Collatz.Community.Ledger.Row314BatchMixedPrice

/-!
# Semantic Source fields force a non-reaching arm

For even `h`, `B = parent h = 82 + 288 * h` (so `B % 576 = 82`), each of
the four semantic fields of `Row314ResidualBuyerRank.Source h`

* `seed`:    `¬ Row314BatchSeedCriterion.Covered h`,
* `crossed`: `¬ Row314PaidCrossed.PaidCrossed old h`,
* `square`:  `¬ Row314BatchRationalSquare.Covered old B`,
* `gap`:     `Row314ExternalFrontier.Gap B`,

implies that the two arms `B` and `9 * B - 1` do not both reach `{1, 2}`
under `shortcutStep`, under the explicit largeness hypotheses stated in
each theorem (`old 1 < old B` for crossed/square, and
`intervalCost ≤ previous B` for gap; both are discharged for all
sufficiently large even `h` at the end of the file).

Witnesses: seed `a = h`, `t = 0`; crossed `c = 1`; square
`c = e = f = 1`; gap `a = 1` on both arms.

Consequence: no dyadic/CRT thin progression of even `h` can certify
these Source fields at a point where both arms reach `{1, 2}`;
certifying Source on such a progression is counterexample-equivalent.
This discharges neither row-314 callback and claims no rank transfer:
the ranks used are exactly `old`, `previous`, and the
`Row314ResidualBuyerRank` rank.
-/

namespace CollatzConjecture.Row314SemanticSourceNonreaching

open Row314CommonRank (parent)
open Row314PrepaidFrontier (old)
open Row314ExternalBudget (previous)
open Row314ExternalFrontier (Gap intervalCost)

/-- An orbit reaches the two-cycle `{1, 2}` under `shortcutStep`. -/
def Reach (x : ℕ) : Prop :=
  ∃ j : ℕ, shortcutStep^[j] x = 1 ∨ shortcutStep^[j] x = 2

theorem reach_one : Reach 1 := ⟨0, Or.inl rfl⟩

theorem reach_two : Reach 2 := ⟨0, Or.inr rfl⟩

/-- `{1, 2}` is stable under one more `shortcutStep`. -/
theorem onCycle_step {x : ℕ} (hx : x = 1 ∨ x = 2) :
    shortcutStep x = 1 ∨ shortcutStep x = 2 := by
  rcases hx with rfl | rfl
  · exact Or.inr (by decide)
  · exact Or.inl (by decide)

/-- If `x` reaches `{1, 2}` at time `i`, it is on `{1, 2}` at every
time `j ≥ i`. -/
theorem onCycle_at {x i j : ℕ}
    (hi : shortcutStep^[i] x = 1 ∨ shortcutStep^[i] x = 2) (hij : i ≤ j) :
    shortcutStep^[j] x = 1 ∨ shortcutStep^[j] x = 2 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hij
  have stepk : ∀ (k : ℕ) (x : ℕ), (x = 1 ∨ x = 2) →
      shortcutStep^[k] x = 1 ∨ shortcutStep^[k] x = 2 := by
    intro k
    induction k with
    | zero => intro x hx; simpa using hx
    | succ k ih =>
        intro x hx
        rw [Function.iterate_succ_apply']
        exact onCycle_step (ih x hx)
  rw [Nat.add_comm i k, Function.iterate_add_apply]
  exact stepk k _ hi

/-- Two orbits that both reach `{1, 2}` meet. -/
theorem meets_of_reach {x y : ℕ} (hx : Reach x) (hy : Reach y) :
    Row314SmallerTransfers.Meets x y := by
  obtain ⟨i, hi⟩ := hx
  obtain ⟨j, hj⟩ := hy
  -- both are on {1,2} at time max i j, and one more step swaps 1 and 2,
  -- so at times max i j and max i j + 1 the values cover both cases;
  -- in particular they agree at one of the two parities.  Directly:
  -- at time `i + j + 1` both are on {1,2}; if equal we are done, and
  -- if different, one extra step on the first orbit makes them equal.
  have hx' : shortcutStep^[i + j + 1] x = 1 ∨
      shortcutStep^[i + j + 1] x = 2 :=
    onCycle_at hi (by omega)
  have hy' : shortcutStep^[i + j + 1] y = 1 ∨
      shortcutStep^[i + j + 1] y = 2 :=
    onCycle_at hj (by omega)
  rcases hx' with hx1 | hx2 <;> rcases hy' with hy1 | hy2
  · exact ⟨i + j + 1, i + j + 1, by rw [hx1, hy1]⟩
  · refine ⟨i + j + 2, i + j + 1, ?_⟩
    show shortcutStep^[i + j + 1 + 1] x = shortcutStep^[i + j + 1] y
    rw [Function.iterate_succ_apply', hx1, hy2]
    decide
  · refine ⟨i + j + 2, i + j + 1, ?_⟩
    show shortcutStep^[i + j + 1 + 1] x = shortcutStep^[i + j + 1] y
    rw [Function.iterate_succ_apply', hx2, hy1]
    decide
  · exact ⟨i + j + 1, i + j + 1, by rw [hx2, hy2]⟩

/-- An orbit reaching `{1, 2}` meets `8`, whose orbit is
`8 → 4 → 2 → 1 → 2 → …`. -/
theorem meets_eight_of_reach {x : ℕ} (hx : Reach x) :
    Row314SmallerTransfers.Meets x 8 :=
  meets_of_reach hx ⟨2, Or.inr (by decide)⟩

/-- An orbit reaching `{1, 2}` meets `1`. -/
theorem meets_one_of_reach {x : ℕ} (hx : Reach x) :
    Row314SmallerTransfers.Meets x 1 :=
  meets_of_reach hx reach_one

/-- Seed field: if both arms reach `{1, 2}` and `h` is even, then
`Row314BatchSeedCriterion.Covered h` holds, with witness `a = h`,
`t = 0` and `j` large enough for both arms and the size bound. -/
theorem covered_of_reach {h : ℕ} (even : h % 2 = 0)
    (hB : Reach (parent h)) (hU : Reach (9 * parent h - 1)) :
    Row314BatchSeedCriterion.Covered h := by
  obtain ⟨i, hi⟩ := hB
  obtain ⟨j, hj⟩ := hU
  -- choose k ≥ max i j, k ≥ 3, and parent h ≤ 288 * 2^k
  obtain ⟨k, hk3, hki, hkj, hsize⟩ :
      ∃ k : ℕ, 3 ≤ k ∧ i ≤ k ∧ j ≤ k ∧ parent h ≤ 288 * 2 ^ k := by
    refine ⟨max (max i j) (max 3 (parent h)), ?_, ?_, ?_, ?_⟩
    · omega
    · omega
    · omega
    · have h1 : parent h ≤ 2 ^ (parent h) := Nat.lt_two_pow_self.le
      have h2 : (2 : ℕ) ^ (parent h) ≤
          2 ^ (max (max i j) (max 3 (parent h))) :=
        Nat.pow_le_pow_right (by norm_num) (by omega)
      calc parent h ≤ 2 ^ (parent h) := h1
        _ ≤ 2 ^ (max (max i j) (max 3 (parent h))) := h2
        _ ≤ 288 * 2 ^ (max (max i j) (max 3 (parent h))) :=
            Nat.le_mul_of_pos_left _ (by norm_num)
  exact ⟨h, k, 0, Or.inl even, hk3, hsize,
    ⟨onCycle_at hi hki, onCycle_at hj hkj⟩, by simp⟩

/-- Seed field, contrapositive: `¬ Covered h` with `h` even forces a
non-reaching arm. -/
theorem not_both_reach_of_not_covered {h : ℕ} (even : h % 2 = 0)
    (seed : ¬ Row314BatchSeedCriterion.Covered h) :
    ¬ (Reach (parent h) ∧ Reach (9 * parent h - 1)) :=
  fun ⟨hB, hU⟩ => seed (covered_of_reach even hB hU)

/-- Crossed field: if both arms reach `{1, 2}` and `old 1 < old B`,
then `PaidCrossed old h` holds via the crossed disjunct at `c = 1`. -/
theorem paidCrossed_of_reach {h : ℕ}
    (price : old 1 < old (parent h))
    (hB : Reach (parent h)) (hU : Reach (9 * parent h - 1)) :
    Row314PaidCrossed.PaidCrossed old h :=
  Or.inr ⟨1, by norm_num, by norm_num, price,
    meets_eight_of_reach hB, meets_one_of_reach hU⟩

/-- Crossed field, contrapositive. -/
theorem not_both_reach_of_not_paidCrossed {h : ℕ}
    (price : old 1 < old (parent h))
    (crossed : ¬ Row314PaidCrossed.PaidCrossed old h) :
    ¬ (Reach (parent h) ∧ Reach (9 * parent h - 1)) :=
  fun ⟨hB, hU⟩ => crossed (paidCrossed_of_reach price hB hU)

/-- Square field: if both arms reach `{1, 2}` and `old 1 < old B`,
then `Row314BatchRationalSquare.Covered old B` holds at
`c = e = f = 1`. -/
theorem squareCovered_of_reach {h : ℕ}
    (price : old 1 < old (parent h))
    (hB : Reach (parent h)) (hU : Reach (9 * parent h - 1)) :
    Row314BatchRationalSquare.Covered old (parent h) :=
  ⟨1, 1, 1,
    ⟨meets_one_of_reach hB, meets_eight_of_reach hU,
      ⟨0, 0, rfl⟩, ⟨0, 0, rfl⟩⟩,
    ⟨by norm_num, by norm_num, price⟩,
    ⟨by norm_num, by norm_num, price⟩,
    by norm_num, by norm_num, price⟩

/-- Square field, contrapositive. -/
theorem not_both_reach_of_not_squareCovered {h : ℕ}
    (price : old 1 < old (parent h))
    (square : ¬ Row314BatchRationalSquare.Covered old (parent h)) :
    ¬ (Reach (parent h) ∧ Reach (9 * parent h - 1)) :=
  fun ⟨hB, hU⟩ => square (squareCovered_of_reach price hB hU)

/-- Gap field: if both arms reach `{1, 2}` and
`intervalCost ≤ previous B`, then `Gap B` fails: both arms have a
funded path to `a = 1 ≤ previous B / intervalCost`. -/
theorem not_gap_of_reach {h : ℕ}
    (room : intervalCost ≤ previous (parent h))
    (hB : Reach (parent h)) (hU : Reach (9 * parent h - 1)) :
    ¬ Gap (parent h) := by
  have hpos : 0 < intervalCost := by
    unfold intervalCost
    positivity
  have hone : 1 ≤ previous (parent h) / intervalCost :=
    (Nat.one_le_div_iff hpos).mpr room
  intro gap
  rcases gap with lower | upper
  · exact lower 1 (by norm_num) hone
      (Row314FundedBasin.of_meets (meets_one_of_reach hB))
  · exact upper 1 (by norm_num) hone
      (Row314FundedBasin.of_meets (meets_one_of_reach hU))

/-- Gap field, contrapositive. -/
theorem not_both_reach_of_gap {h : ℕ}
    (room : intervalCost ≤ previous (parent h))
    (gap : Gap (parent h)) :
    ¬ (Reach (parent h) ∧ Reach (9 * parent h - 1)) :=
  fun ⟨hB, hU⟩ => not_gap_of_reach room hB hU gap

/-- Combined: a full `Source h` at even `h`, under the two explicit
largeness hypotheses, forces a non-reaching arm.  Each of the four
semantic fields alone already does so (theorems above); this is the
packaging against the actual `Source` structure. -/
theorem not_both_reach_of_source {h : ℕ} (even : h % 2 = 0)
    (_price : old 1 < old (parent h))
    (_room : intervalCost ≤ previous (parent h))
    (src : Row314ResidualBuyerRank.Source h) :
    ¬ (Reach (parent h) ∧ Reach (9 * parent h - 1)) :=
  not_both_reach_of_not_covered even src.seed

/-- Physical lower bound: at even `h`, `parent h ≤ old (parent h)`. -/
theorem parent_le_old {h : ℕ} (even : h % 2 = 0) :
    parent h ≤ old (parent h) := by
  have one : (parent h) % 576 = 82 := by unfold parent; omega
  exact Row314BatchMixedPrice.physical _ one

/-- Physical lower bound: at even `h`,
`parent h ≤ previous (parent h)`. -/
theorem parent_le_previous {h : ℕ} (even : h % 2 = 0) :
    parent h ≤ previous (parent h) :=
  Row314PrepaidRank.physical (parent_le_old even)

/-- The largeness hypotheses are eventually automatic: there is a
threshold beyond which every even `h` satisfies both
`old 1 < old (parent h)` and `intervalCost ≤ previous (parent h)`,
so for all such `h` each semantic Source field forces a
non-reaching arm with no extra hypothesis. -/
theorem eventually_price_and_room :
    ∃ H : ℕ, ∀ h : ℕ, h % 2 = 0 → H ≤ h →
      old 1 < old (parent h) ∧ intervalCost ≤ previous (parent h) := by
  refine ⟨old 1 + intervalCost, fun h even hh => ⟨?_, ?_⟩⟩
  · have hle : old 1 ≤ h := (Nat.le_add_right _ _).trans hh
    have hlt : h < parent h := by
      clear hh hle
      unfold parent
      omega
    exact (hle.trans_lt hlt).trans_le (parent_le_old even)
  · have hle : intervalCost ≤ h := (Nat.le_add_left _ _).trans hh
    have hlt : h ≤ parent h := by
      clear hh hle
      unfold parent
      omega
    exact (hle.trans hlt).trans (parent_le_previous even)

/-- No thin progression certifies Source at a reaching point: for
every even `h` past the threshold of `eventually_price_and_room`,
if both arms reach `{1, 2}` then `Source h` is false.  In
particular a dyadic/CRT progression of even `h` on which Source
held everywhere would consist entirely of points with a
non-reaching arm. -/
theorem not_source_of_reach {h : ℕ} (even : h % 2 = 0)
    (price : old 1 < old (parent h))
    (room : intervalCost ≤ previous (parent h))
    (hB : Reach (parent h)) (hU : Reach (9 * parent h - 1)) :
    ¬ Row314ResidualBuyerRank.Source h :=
  fun src => not_both_reach_of_source even price room src ⟨hB, hU⟩

#print axioms covered_of_reach
#print axioms paidCrossed_of_reach
#print axioms squareCovered_of_reach
#print axioms not_gap_of_reach
#print axioms not_both_reach_of_source
#print axioms eventually_price_and_room
#print axioms not_source_of_reach

end CollatzConjecture.Row314SemanticSourceNonreaching
