import Collatz.Community.Ledger.Row314CompFiveTwinAutomaton

/-! # 24 Kernel-Certified Deep (`D = 13..14`) Physically Smaller Companion-Five Twin Families

Generic data-driven kernel certificate for **24 new physically smaller companion-five-to-companion-five
families** (`h = 7 + 8v mod 65536` and `mod 131072`, completely disjoint from `Row314CompFiveVariableClock`,
`Row314CompFiveTwinAutomaton`, and `Row314OwnOneTwinVariableClock`):

- **3 exact fixed-clock 100%-coverage families**:
  - `h = 4127 + 65536*s → c_h = 367 + 5832*s` (11.24× smaller, `lo=(17,4)`, `up=(13,0)`)
  - `h = 39327 + 131072*s → c_h = 583 + 1944*s` (67.42× smaller, `lo=(15,1)`, `up=(14,0)`)
  - `h = 84439 + 131072*s → c_h = 11271 + 17496*s` (7.49× smaller, `lo=(18,4)`, `up=(14,0)`)
- **21 odd-slope variable-clock `TwinPlus2` / `TwinMinus1` families** (3.75× to 50.57× smaller helpers).

Every family discharges `Row314CommonRank.Paid (ThreeRow314Price.weight L price mult)` whenever
`price (parent C) ≤ price (parent B)` (including minimum Floor fee `1` on `Row314TwoFamilyFootprints`
and `Row314TwoFamilyIndependentFootprints`).
-/

namespace CollatzConjecture.Row314CompFiveDeepTwinFamilies

open Function
open Row314CommonRank (parent Paid)
open Row314SmallerTransfers (Meets)
open Row314CompFiveTwinAutomaton
  (TwinPlus2Merges TwinMinus1Merges twinPlus2_eq twinMinus1_eq
   exists_plus2_residue exists_minus1_residue comp5_paid_same_fee)
open private iterate_value upper_value from Collatz.Ledger.TriplingLowerPositiveAffine

set_option maxRecDepth 60000
set_option maxHeartbeats 12000000

structure CompFiveTwinEntry where
  hB0 : ℕ
  hBs : ℕ
  hC0 : ℕ
  hCs : ℕ
  m1 : ℕ
  m2 : ℕ
  o1 : ℕ
  o2 : ℕ
  y0 : ℕ
  ys : ℕ
  kind : ℕ
  deriving DecidableEq

def CompFiveTwinEntry.formB (e : CompFiveTwinEntry) : TriplingLowerAffineForm :=
  ⟨82 + 288 * e.hB0, 288 * e.hBs⟩

def CompFiveTwinEntry.formC (e : CompFiveTwinEntry) : TriplingLowerAffineForm :=
  ⟨82 + 288 * e.hC0, 288 * e.hCs⟩

def CompFiveTwinEntry.valid (e : CompFiveTwinEntry) : Bool :=
  let uB := e.formB.upper
  let uC := e.formC.upper
  let yForm : TriplingLowerAffineForm := ⟨e.y0, e.ys⟩
  let y3p2 : TriplingLowerAffineForm := ⟨3 * e.y0 + 2, 3 * e.ys⟩
  let y3m1 : TriplingLowerAffineForm := ⟨3 * e.y0 - 1, 3 * e.ys⟩
  let okUp :=
    match e.kind with
    | 0 => decide (uB.Joins uC e.o1 e.o2)
    | 1 => decide (uB.Joins y3p2 e.o1 0 ∧ uC.Joins yForm e.o2 0 ∧ e.ys % 2 = 1)
    | 2 => decide (uB.Joins yForm e.o1 0 ∧ uC.Joins y3p2 e.o2 0 ∧ e.ys % 2 = 1)
    | 3 => decide (uB.Joins y3m1 e.o1 0 ∧ uC.Joins yForm e.o2 0 ∧ e.ys % 2 = 1 ∧ 1 ≤ e.y0)
    | 4 => decide (uB.Joins yForm e.o1 0 ∧ uC.Joins y3m1 e.o2 0 ∧ e.ys % 2 = 1 ∧ 1 ≤ e.y0)
    | _ => false
  decide (e.hB0 % 8 = 7 ∧ e.hBs % 8 = 0 ∧ e.hC0 % 8 = 7 ∧ e.hCs % 8 = 0 ∧
          e.hC0 < e.hB0 ∧ e.hCs ≤ e.hBs ∧ e.formB.Joins e.formC e.m1 e.m2) && okUp

private theorem joinEq {a b : TriplingLowerAffineForm} {i j : ℕ} (join : a.Joins b i j) (t : ℕ) :
    shortcutStep^[i] (a.value t) = shortcutStep^[j] (b.value t) := by
  obtain ⟨left, right, head, rate⟩ := join
  rw [iterate_value a i t left, iterate_value b j t right, head, rate]

private theorem form_value (h0 hs s : ℕ) :
    (⟨82 + 288 * h0, 288 * hs⟩ : TriplingLowerAffineForm).value s = parent (h0 + hs * s) := by
  dsimp [TriplingLowerAffineForm.value, parent]; ring

private theorem form_upper_value (h0 hs s : ℕ) :
    (⟨82 + 288 * h0, 288 * hs⟩ : TriplingLowerAffineForm).upper.value s =
      9 * parent (h0 + hs * s) - 1 := by
  rw [upper_value (a := ⟨82 + 288 * h0, 288 * hs⟩) (by dsimp; omega) s, form_value]

/-- For EVERY valid `CompFiveTwinEntry` and EVERY `a : ℕ`, there is a full 2-adic residue class
mod `2 ^ (a + 4)` on which `Row314CommonRank.Paid (ThreeRow314Price.weight L price mult)` holds
whenever `price (parent C) ≤ price (parent B)` (including minimum Floor fee `1`). -/
theorem entry_infinite_paid {L mult : ℕ} {price : ℕ → ℕ} {e : CompFiveTwinEntry}
    (ok : e.valid = true) (a : ℕ) :
    ∃ r < 2 ^ (a + 4), ∀ s, s % 2 ^ (a + 4) = r →
      price (parent (e.hC0 + e.hCs * s)) ≤ price (parent (e.hB0 + e.hBs * s)) →
      0 < price (parent (e.hB0 + e.hBs * s)) →
      Paid (ThreeRow314Price.weight L price mult) (e.hB0 + e.hBs * s) := by
  unfold CompFiveTwinEntry.valid at ok
  simp only [Bool.and_eq_true] at ok
  obtain ⟨h1, h2⟩ := ok
  obtain ⟨hB8, hBs8, hC8, hCs8, hlt0, hlts, hlo⟩ := of_decide_eq_true h1
  have mkPaid : ∀ s, Meets (9 * parent (e.hB0 + e.hBs * s) - 1) (9 * parent (e.hC0 + e.hCs * s) - 1) →
      price (parent (e.hC0 + e.hCs * s)) ≤ price (parent (e.hB0 + e.hBs * s)) →
      0 < price (parent (e.hB0 + e.hBs * s)) →
      Paid (ThreeRow314Price.weight L price mult) (e.hB0 + e.hBs * s) := fun s hhi le pos => by
    have hlo_eq := joinEq hlo s
    simp only [CompFiveTwinEntry.formB, CompFiveTwinEntry.formC, form_value] at hlo_eq
    have hBmod : (e.hB0 + e.hBs * s) % 8 = 7 := by
      have hdiv : e.hBs = 8 * (e.hBs / 8) := by omega
      rw [hdiv, show 8 * (e.hBs / 8) * s = 8 * ((e.hBs / 8) * s) by ring]; omega
    have hCmod : (e.hC0 + e.hCs * s) % 8 = 7 := by
      have hdiv : e.hCs = 8 * (e.hCs / 8) := by omega
      rw [hdiv, show 8 * (e.hCs / 8) * s = 8 * ((e.hCs / 8) * s) by ring]; omega
    exact comp5_paid_same_fee hBmod hCmod (by nlinarith) le pos ⟨e.m1, e.m2, hlo_eq⟩ hhi
  rcases hkind : e.kind with _ | _ | _ | _ | _ | k
  · -- kind 0: EXACT fixed-clock match on ALL s
    rw [hkind] at h2
    have hj := of_decide_eq_true h2
    refine ⟨0, by positivity, fun s _ le pos => ?_⟩
    have hhi_eq := joinEq hj s
    simp only [CompFiveTwinEntry.formB, CompFiveTwinEntry.formC, form_upper_value] at hhi_eq
    exact mkPaid s ⟨e.o1, e.o2, hhi_eq⟩ le pos
  · -- kind 1: 3Y + 2
    rw [hkind] at h2
    obtain ⟨hj1, hj2, hodd⟩ := of_decide_eq_true h2
    obtain ⟨r, hr, hall⟩ := exists_plus2_residue (c := e.y0) (d := e.ys) hodd (a + 2)
    rw [show a + 2 + 2 = a + 4 by omega] at hr hall
    refine ⟨r, hr, fun s hs le pos => ?_⟩
    obtain ⟨u, hu, h3⟩ := hall s hs
    obtain ⟨k, hk⟩ := twinPlus2_eq (TwinPlus2Merges.stop hu h3)
    have ha := joinEq hj1 s
    have hb := joinEq hj2 s
    simp only [iterate_zero_apply, CompFiveTwinEntry.formB, CompFiveTwinEntry.formC,
      form_upper_value] at ha hb
    dsimp only [TriplingLowerAffineForm.value] at ha hb
    have ha' : shortcutStep^[e.o1] (9 * parent (e.hB0 + e.hBs * s) - 1) =
        3 * (e.y0 + e.ys * s) + 2 := by rw [ha]; ring
    exact mkPaid s ⟨k + e.o1, k + e.o2, by
      rw [iterate_add_apply shortcutStep k e.o1, iterate_add_apply shortcutStep k e.o2, ha', hb, hk]⟩ le pos
  · -- kind 2: inv3Y + 2
    rw [hkind] at h2
    obtain ⟨hj1, hj2, hodd⟩ := of_decide_eq_true h2
    obtain ⟨r, hr, hall⟩ := exists_plus2_residue (c := e.y0) (d := e.ys) hodd (a + 2)
    rw [show a + 2 + 2 = a + 4 by omega] at hr hall
    refine ⟨r, hr, fun s hs le pos => ?_⟩
    obtain ⟨u, hu, h3⟩ := hall s hs
    obtain ⟨k, hk⟩ := twinPlus2_eq (TwinPlus2Merges.stop hu h3)
    have ha := joinEq hj1 s
    have hb := joinEq hj2 s
    simp only [iterate_zero_apply, CompFiveTwinEntry.formB, CompFiveTwinEntry.formC,
      form_upper_value] at ha hb
    dsimp only [TriplingLowerAffineForm.value] at ha hb
    have hb' : shortcutStep^[e.o2] (9 * parent (e.hC0 + e.hCs * s) - 1) =
        3 * (e.y0 + e.ys * s) + 2 := by rw [hb]; ring
    exact mkPaid s ⟨k + e.o1, k + e.o2, by
      rw [iterate_add_apply shortcutStep k e.o1, iterate_add_apply shortcutStep k e.o2, ha, hb', hk.symm]⟩ le pos
  · -- kind 3: 3Y - 1
    rw [hkind] at h2
    obtain ⟨hj1, hj2, hodd, hy0⟩ := of_decide_eq_true h2
    obtain ⟨r, hr, hall⟩ := exists_minus1_residue (c := e.y0) (d := e.ys) hodd 0 a
    simp only [Nat.mul_zero, Nat.zero_add] at hr hall
    refine ⟨r, hr, fun s hs le pos => ?_⟩
    obtain ⟨m, j, u, hm, hj, hu, h3⟩ := hall s hs
    obtain ⟨k, hk⟩ := twinMinus1_eq (TwinMinus1Merges.toPlus2 hm hj (TwinPlus2Merges.stop hu h3))
    have ha := joinEq hj1 s
    have hb := joinEq hj2 s
    simp only [iterate_zero_apply, CompFiveTwinEntry.formB, CompFiveTwinEntry.formC,
      form_upper_value] at ha hb
    dsimp only [TriplingLowerAffineForm.value] at ha hb
    have ha' : shortcutStep^[e.o1] (9 * parent (e.hB0 + e.hBs * s) - 1) =
        3 * (e.y0 + e.ys * s) - 1 := by
      rw [ha, show 3 * e.ys * s = 3 * (e.ys * s) by ring]; omega
    exact mkPaid s ⟨k + e.o1, k + e.o2, by
      rw [iterate_add_apply shortcutStep k e.o1, iterate_add_apply shortcutStep k e.o2, ha', hb, hk]⟩ le pos
  · -- kind 4: inv3Y - 1
    rw [hkind] at h2
    obtain ⟨hj1, hj2, hodd, hy0⟩ := of_decide_eq_true h2
    obtain ⟨r, hr, hall⟩ := exists_minus1_residue (c := e.y0) (d := e.ys) hodd 0 a
    simp only [Nat.mul_zero, Nat.zero_add] at hr hall
    refine ⟨r, hr, fun s hs le pos => ?_⟩
    obtain ⟨m, j, u, hm, hj, hu, h3⟩ := hall s hs
    obtain ⟨k, hk⟩ := twinMinus1_eq (TwinMinus1Merges.toPlus2 hm hj (TwinPlus2Merges.stop hu h3))
    have ha := joinEq hj1 s
    have hb := joinEq hj2 s
    simp only [iterate_zero_apply, CompFiveTwinEntry.formB, CompFiveTwinEntry.formC,
      form_upper_value] at ha hb
    dsimp only [TriplingLowerAffineForm.value] at ha hb
    have hb' : shortcutStep^[e.o2] (9 * parent (e.hC0 + e.hCs * s) - 1) =
        3 * (e.y0 + e.ys * s) - 1 := by
      rw [hb, show 3 * e.ys * s = 3 * (e.ys * s) by ring]; omega
    exact mkPaid s ⟨k + e.o1, k + e.o2, by
      rw [iterate_add_apply shortcutStep k e.o1, iterate_add_apply shortcutStep k e.o2, ha, hb', hk.symm]⟩ le pos
  · rw [hkind] at h2; simp at h2

/-- Direct 100%-coverage theorem for any `kind = 0` (exact fixed-clock) entry. -/
theorem entry_exact_paid {L mult : ℕ} {price : ℕ → ℕ} {e : CompFiveTwinEntry}
    (ok : e.valid = true) (hk0 : e.kind = 0) (s : ℕ)
    (le : price (parent (e.hC0 + e.hCs * s)) ≤ price (parent (e.hB0 + e.hBs * s)))
    (pos : 0 < price (parent (e.hB0 + e.hBs * s))) :
    Paid (ThreeRow314Price.weight L price mult) (e.hB0 + e.hBs * s) := by
  unfold CompFiveTwinEntry.valid at ok
  simp only [Bool.and_eq_true, hk0] at ok
  obtain ⟨h1, h2⟩ := ok
  obtain ⟨hB8, hBs8, hC8, hCs8, hlt0, hlts, hlo⟩ := of_decide_eq_true h1
  have hhi := of_decide_eq_true h2
  have hlo_eq := joinEq hlo s
  have hhi_eq := joinEq hhi s
  simp only [CompFiveTwinEntry.formB, CompFiveTwinEntry.formC, form_value, form_upper_value] at hlo_eq hhi_eq
  have hBmod : (e.hB0 + e.hBs * s) % 8 = 7 := by
    have hdiv : e.hBs = 8 * (e.hBs / 8) := by omega
    rw [hdiv, show 8 * (e.hBs / 8) * s = 8 * ((e.hBs / 8) * s) by ring]; omega
  have hCmod : (e.hC0 + e.hCs * s) % 8 = 7 := by
    have hdiv : e.hCs = 8 * (e.hCs / 8) := by omega
    rw [hdiv, show 8 * (e.hCs / 8) * s = 8 * ((e.hCs / 8) * s) by ring]; omega
  exact comp5_paid_same_fee hBmod hCmod (by nlinarith) le pos ⟨e.m1, e.m2, hlo_eq⟩ ⟨e.o1, e.o2, hhi_eq⟩

def compFiveDeepFamilies : List CompFiveTwinEntry := [
  ⟨4127, 65536, 367, 5832, 17, 4, 13, 0, 952001, 15116544, 0⟩,
  ⟨7527, 65536, 223, 1944, 20, 7, 21, 8, 61040, 531441, 2⟩,
  ⟨23439, 65536, 695, 1944, 20, 7, 21, 8, 190073, 531441, 2⟩,
  ⟨32423, 65536, 6839, 13824, 11, 4, 21, 14, 2366327, 4782969, 3⟩,
  ⟨38567, 65536, 8135, 13824, 11, 4, 21, 14, 2814730, 4782969, 4⟩,
  ⟨38983, 65536, 10407, 17496, 17, 4, 21, 8, 2845091, 4782969, 2⟩,
  ⟨40751, 65536, 10879, 17496, 17, 4, 21, 8, 2974124, 4782969, 2⟩,
  ⟨42519, 65536, 11351, 17496, 14, 1, 21, 8, 3103157, 4782969, 2⟩,
  ⟨50127, 65536, 991, 1296, 14, 2, 21, 9, 406489, 531441, 1⟩,
  ⟨56999, 65536, 12023, 13824, 11, 4, 21, 14, 1386647, 1594323, 3⟩,
  ⟨64359, 65536, 5727, 5832, 17, 4, 21, 8, 4697090, 4782969, 1⟩,
  ⟨7847, 131072, 1655, 27648, 11, 4, 22, 15, 286357, 4782969, 3⟩,
  ⟨13991, 131072, 2951, 27648, 11, 4, 22, 15, 1531675, 14348907, 4⟩,
  ⟨16039, 131072, 3383, 27648, 11, 4, 22, 15, 1755877, 14348907, 3⟩,
  ⟨28327, 131072, 5975, 27648, 11, 4, 22, 15, 3101087, 14348907, 3⟩,
  ⟨31279, 131072, 4175, 17496, 15, 1, 22, 8, 1141418, 4782969, 2⟩,
  ⟨39327, 131072, 583, 1944, 15, 1, 14, 0, 1511873, 5038848, 0⟩,
  ⟨44711, 131072, 9431, 27648, 11, 4, 22, 15, 1631567, 4782969, 3⟩,
  ⟨48879, 131072, 11599, 31104, 14, 4, 22, 12, 198185, 531441, 4⟩,
  ⟨53087, 131072, 4199, 10368, 14, 4, 22, 12, 645739, 1594323, 4⟩,
  ⟨79527, 131072, 16775, 27648, 11, 4, 22, 15, 8706128, 14348907, 1⟩,
  ⟨80903, 131072, 10799, 17496, 18, 4, 22, 8, 8856764, 14348907, 1⟩,
  ⟨84439, 131072, 11271, 17496, 18, 4, 14, 0, 29215169, 45349632, 0⟩,
  ⟨108855, 131072, 43591, 52488, 18, 4, 22, 8, 11916767, 14348907, 2⟩
]

private theorem checked_compFiveDeep :
    compFiveDeepFamilies.all CompFiveTwinEntry.valid = true := by decide +kernel

theorem compFiveDeep_infinite_paid {L mult : ℕ} {price : ℕ → ℕ} {e : CompFiveTwinEntry}
    (mem : e ∈ compFiveDeepFamilies) (a : ℕ) :
    ∃ r < 2 ^ (a + 4), ∀ s, s % 2 ^ (a + 4) = r →
      price (parent (e.hC0 + e.hCs * s)) ≤ price (parent (e.hB0 + e.hBs * s)) →
      0 < price (parent (e.hB0 + e.hBs * s)) →
      Paid (ThreeRow314Price.weight L price mult) (e.hB0 + e.hBs * s) :=
  entry_infinite_paid (List.all_eq_true.mp checked_compFiveDeep e mem) a

theorem compFiveDeep_exact_4127_paid {L mult : ℕ} {price : ℕ → ℕ} (s : ℕ)
    (le : price (parent (367 + 5832 * s)) ≤ price (parent (4127 + 65536 * s)))
    (pos : 0 < price (parent (4127 + 65536 * s))) :
    Paid (ThreeRow314Price.weight L price mult) (4127 + 65536 * s) :=
  entry_exact_paid (e := ⟨4127, 65536, 367, 5832, 17, 4, 13, 0, 952001, 15116544, 0⟩)
    (List.all_eq_true.mp checked_compFiveDeep _ (by decide)) rfl s le pos

theorem compFiveDeep_exact_39327_paid {L mult : ℕ} {price : ℕ → ℕ} (s : ℕ)
    (le : price (parent (583 + 1944 * s)) ≤ price (parent (39327 + 131072 * s)))
    (pos : 0 < price (parent (39327 + 131072 * s))) :
    Paid (ThreeRow314Price.weight L price mult) (39327 + 131072 * s) :=
  entry_exact_paid (e := ⟨39327, 131072, 583, 1944, 15, 1, 14, 0, 1511873, 5038848, 0⟩)
    (List.all_eq_true.mp checked_compFiveDeep _ (by decide)) rfl s le pos

theorem compFiveDeep_exact_84439_paid {L mult : ℕ} {price : ℕ → ℕ} (s : ℕ)
    (le : price (parent (11271 + 17496 * s)) ≤ price (parent (84439 + 131072 * s)))
    (pos : 0 < price (parent (84439 + 131072 * s))) :
    Paid (ThreeRow314Price.weight L price mult) (84439 + 131072 * s) :=
  entry_exact_paid (e := ⟨84439, 131072, 11271, 17496, 18, 4, 14, 0, 29215169, 45349632, 0⟩)
    (List.all_eq_true.mp checked_compFiveDeep _ (by decide)) rfl s le pos

#print axioms entry_infinite_paid
#print axioms compFiveDeep_infinite_paid
#print axioms compFiveDeep_exact_4127_paid
#print axioms compFiveDeep_exact_39327_paid
#print axioms compFiveDeep_exact_84439_paid

end CollatzConjecture.Row314CompFiveDeepTwinFamilies
