import Collatz.Community.Ledger.Row314OwnOneTwinVariableClock

/-! # 60 Kernel-Certified Cross-Tier, Own-Height-One & Deep Comp-5 Twin Families on Row 314

Generic data-driven `LiveTwinEntry` kernel verifier covering **all four live-to-live tiers**
(`own-1 → own-1`, `own-1 → comp-5`, `comp-5 → own-1`, `comp-5 → comp-5`), certifying **60
brand-new physically smaller Row 314 families** completely disjoint from `Row314OwnOneTwinVariableClock`,
`Row314CompFiveTwinAutomaton`, and `Row314CompFiveDeepTwinFamilies`:

- **28 new own-height-one (`h` even) → smaller live families (`D = 10..13`)**, including:
  - **EXACT 100%-coverage**: `h = 1682 + 2048*s → own-1 c = 946 + 1152*s` (1.78× smaller)
  - **EXACT 100%-coverage cross-tier**: `h = 5930 + 8192*s → comp-5 c = 1407 + 1944*s` (4.21× smaller, Shield → Floor/Middle!)
- **4 new cross-tier companion-five → smaller own-height-one families (`D = 10..14`)**, including:
  - **EXACT 100%-coverage cross-tier**: `h = 12319 + 16384*s → own-1 c = 1096 + 1458*s` (11.24× smaller!)
- **28 new deep `mod 262144` companion-five → smaller companion-five families**, including:
  - **EXACT 100%-coverage**: `h = 54887 + 262144*s → comp-5 c = 3663 + 17496*s` (14.98× smaller!)

Every family discharges `Row314CommonRank.Paid (ThreeRow314Price.weight L price mult)` whenever
`price (parent C) ≤ price (parent B)` (automatic for Shield → Floor/Middle and same-tier Floor → Floor).
-/

namespace CollatzConjecture.Row314CrossTierDeepTwinFamilies

open Function
open Row314CommonRank (parent Paid)
open Row314SmallerTransfers (Meets)
open ThreeRow224Price (Live)
open Row314CompFiveTwinAutomaton
  (TwinPlus2Merges TwinMinus1Merges twinPlus2_eq twinMinus1_eq
   exists_plus2_residue exists_minus1_residue comp5_live)
open Row314OwnOneTwinVariableClock (own1_live)
open private iterate_value upper_value from Collatz.Ledger.TriplingLowerPositiveAffine

set_option maxRecDepth 80000
set_option maxHeartbeats 16000000

structure LiveTwinEntry where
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
  callerComp5 : Bool
  helperComp5 : Bool
  kind : ℕ
  deriving DecidableEq

def LiveTwinEntry.formB (e : LiveTwinEntry) : TriplingLowerAffineForm := ⟨82 + 288 * e.hB0, 288 * e.hBs⟩
def LiveTwinEntry.formC (e : LiveTwinEntry) : TriplingLowerAffineForm := ⟨82 + 288 * e.hC0, 288 * e.hCs⟩

def LiveTwinEntry.valid (e : LiveTwinEntry) : Bool :=
  let uB := e.formB.upper
  let uC := e.formC.upper
  let yForm : TriplingLowerAffineForm := ⟨e.y0, e.ys⟩
  let y3p2 : TriplingLowerAffineForm := ⟨3 * e.y0 + 2, 3 * e.ys⟩
  let y3m1 : TriplingLowerAffineForm := ⟨3 * e.y0 - 1, 3 * e.ys⟩
  let okCaller := if e.callerComp5 then decide (e.hB0 % 8 = 7 ∧ e.hBs % 8 = 0) else decide (e.hB0 % 2 = 0 ∧ e.hBs % 2 = 0)
  let okHelper := if e.helperComp5 then decide (e.hC0 % 8 = 7 ∧ e.hCs % 8 = 0) else decide (e.hC0 % 2 = 0 ∧ e.hCs % 2 = 0)
  let okUp :=
    match e.kind with
    | 0 => decide (uB.Joins uC e.o1 e.o2)
    | 1 => decide (uB.Joins y3p2 e.o1 0 ∧ uC.Joins yForm e.o2 0 ∧ e.ys % 2 = 1)
    | 2 => decide (uB.Joins yForm e.o1 0 ∧ uC.Joins y3p2 e.o2 0 ∧ e.ys % 2 = 1)
    | 3 => decide (uB.Joins y3m1 e.o1 0 ∧ uC.Joins yForm e.o2 0 ∧ e.ys % 2 = 1 ∧ 1 ≤ e.y0)
    | 4 => decide (uB.Joins yForm e.o1 0 ∧ uC.Joins y3m1 e.o2 0 ∧ e.ys % 2 = 1 ∧ 1 ≤ e.y0)
    | _ => false
  okCaller && okHelper && decide (e.hC0 < e.hB0 ∧ e.hCs ≤ e.hBs ∧ e.formB.Joins e.formC e.m1 e.m2) && okUp

private theorem joinEq {a b : TriplingLowerAffineForm} {i j : ℕ} (join : a.Joins b i j) (t : ℕ) :
    shortcutStep^[i] (a.value t) = shortcutStep^[j] (b.value t) := by
  obtain ⟨left, right, head, rate⟩ := join
  rw [iterate_value a i t left, iterate_value b j t right, head, rate]

private theorem form_value (h0 hs s : ℕ) :
    (⟨82 + 288 * h0, 288 * hs⟩ : TriplingLowerAffineForm).value s = parent (h0 + hs * s) := by
  dsimp [TriplingLowerAffineForm.value, parent]; ring

private theorem form_upper_value (h0 hs s : ℕ) :
    (⟨82 + 288 * h0, 288 * hs⟩ : TriplingLowerAffineForm).upper.value s = 9 * parent (h0 + hs * s) - 1 := by
  rw [upper_value (a := ⟨82 + 288 * h0, 288 * hs⟩) (by dsimp; omega) s, form_value]

private theorem live_of_flag {flag : Bool} {h0 hs : ℕ} (s : ℕ)
    (h : (if flag then decide (h0 % 8 = 7 ∧ hs % 8 = 0) else decide (h0 % 2 = 0 ∧ hs % 2 = 0)) = true) :
    Live (parent (h0 + hs * s)) := by
  cases flag
  · simp only [Bool.false_eq_true, ↓reduceIte] at h
    obtain ⟨h2, hs2⟩ := of_decide_eq_true h
    apply own1_live
    have hdiv : hs = 2 * (hs / 2) := by omega
    rw [hdiv, show 2 * (hs / 2) * s = 2 * ((hs / 2) * s) by ring]; omega
  · simp only [↓reduceIte] at h
    obtain ⟨h8, hs8⟩ := of_decide_eq_true h
    apply comp5_live
    have hdiv : hs = 8 * (hs / 8) := by omega
    rw [hdiv, show 8 * (hs / 8) * s = 8 * ((hs / 8) * s) by ring]; omega

private theorem paid_of_live {L mult : ℕ} {price : ℕ → ℕ} {hB hC : ℕ}
    (liveB : Live (parent hB)) (liveC : Live (parent hC)) (hlt : hC < hB)
    (le : price (parent hC) ≤ price (parent hB)) (pos : 0 < price (parent hB))
    (lo : Meets (parent hB) (parent hC)) (hi : Meets (9 * parent hB - 1) (9 * parent hC - 1)) :
    Paid (ThreeRow314Price.weight L price mult) hB := by
  refine Or.inr (Or.inr (Or.inl ⟨parent hC, by unfold parent; omega, by unfold parent; omega, ?_, lo, hi⟩))
  rw [ThreeRow314Price.at_open314 liveC (by unfold parent; omega),
      ThreeRow314Price.at_open314 liveB (by unfold parent; omega)]
  calc price (parent hC) * parent hC
      ≤ price (parent hB) * parent hC := Nat.mul_le_mul_right _ le
    _ < price (parent hB) * parent hB := Nat.mul_lt_mul_of_pos_left (by unfold parent; omega) pos

theorem entry_infinite_paid {L mult : ℕ} {price : ℕ → ℕ} {e : LiveTwinEntry}
    (ok : e.valid = true) (a : ℕ) :
    ∃ r < 2 ^ (a + 4), ∀ s, s % 2 ^ (a + 4) = r →
      price (parent (e.hC0 + e.hCs * s)) ≤ price (parent (e.hB0 + e.hBs * s)) →
      0 < price (parent (e.hB0 + e.hBs * s)) →
      Paid (ThreeRow314Price.weight L price mult) (e.hB0 + e.hBs * s) := by
  unfold LiveTwinEntry.valid at ok
  simp only [Bool.and_eq_true] at ok
  obtain ⟨⟨⟨okC, okH⟩, h1⟩, h2⟩ := ok
  obtain ⟨hlt0, hlts, hlo⟩ := of_decide_eq_true h1
  have mkPaid : ∀ s, Meets (9 * parent (e.hB0 + e.hBs * s) - 1) (9 * parent (e.hC0 + e.hCs * s) - 1) →
      price (parent (e.hC0 + e.hCs * s)) ≤ price (parent (e.hB0 + e.hBs * s)) →
      0 < price (parent (e.hB0 + e.hBs * s)) →
      Paid (ThreeRow314Price.weight L price mult) (e.hB0 + e.hBs * s) := fun s hhi le pos => by
    have hlo_eq := joinEq hlo s
    simp only [LiveTwinEntry.formB, LiveTwinEntry.formC, form_value] at hlo_eq
    exact paid_of_live (live_of_flag s okC) (live_of_flag s okH) (by nlinarith) le pos ⟨e.m1, e.m2, hlo_eq⟩ hhi
  rcases hkind : e.kind with _ | _ | _ | _ | _ | k
  · rw [hkind] at h2
    have hj := of_decide_eq_true h2
    refine ⟨0, by positivity, fun s _ le pos => ?_⟩
    have hhi_eq := joinEq hj s
    simp only [LiveTwinEntry.formB, LiveTwinEntry.formC, form_upper_value] at hhi_eq
    exact mkPaid s ⟨e.o1, e.o2, hhi_eq⟩ le pos
  · rw [hkind] at h2
    obtain ⟨hj1, hj2, hodd⟩ := of_decide_eq_true h2
    obtain ⟨r, hr, hall⟩ := exists_plus2_residue (c := e.y0) (d := e.ys) hodd (a + 2)
    rw [show a + 2 + 2 = a + 4 by omega] at hr hall
    refine ⟨r, hr, fun s hs le pos => ?_⟩
    obtain ⟨u, hu, h3⟩ := hall s hs
    obtain ⟨k, hk⟩ := twinPlus2_eq (TwinPlus2Merges.stop hu h3)
    have ha := joinEq hj1 s; have hb := joinEq hj2 s
    simp only [iterate_zero_apply, LiveTwinEntry.formB, LiveTwinEntry.formC, form_upper_value] at ha hb
    dsimp only [TriplingLowerAffineForm.value] at ha hb
    have ha' : shortcutStep^[e.o1] (9 * parent (e.hB0 + e.hBs * s) - 1) = 3 * (e.y0 + e.ys * s) + 2 := by rw [ha]; ring
    exact mkPaid s ⟨k + e.o1, k + e.o2, by
      rw [iterate_add_apply shortcutStep k e.o1, iterate_add_apply shortcutStep k e.o2, ha', hb, hk]⟩ le pos
  · rw [hkind] at h2
    obtain ⟨hj1, hj2, hodd⟩ := of_decide_eq_true h2
    obtain ⟨r, hr, hall⟩ := exists_plus2_residue (c := e.y0) (d := e.ys) hodd (a + 2)
    rw [show a + 2 + 2 = a + 4 by omega] at hr hall
    refine ⟨r, hr, fun s hs le pos => ?_⟩
    obtain ⟨u, hu, h3⟩ := hall s hs
    obtain ⟨k, hk⟩ := twinPlus2_eq (TwinPlus2Merges.stop hu h3)
    have ha := joinEq hj1 s; have hb := joinEq hj2 s
    simp only [iterate_zero_apply, LiveTwinEntry.formB, LiveTwinEntry.formC, form_upper_value] at ha hb
    dsimp only [TriplingLowerAffineForm.value] at ha hb
    have hb' : shortcutStep^[e.o2] (9 * parent (e.hC0 + e.hCs * s) - 1) = 3 * (e.y0 + e.ys * s) + 2 := by rw [hb]; ring
    exact mkPaid s ⟨k + e.o1, k + e.o2, by
      rw [iterate_add_apply shortcutStep k e.o1, iterate_add_apply shortcutStep k e.o2, ha, hb', hk.symm]⟩ le pos
  · rw [hkind] at h2
    obtain ⟨hj1, hj2, hodd, hy0⟩ := of_decide_eq_true h2
    obtain ⟨r, hr, hall⟩ := exists_minus1_residue (c := e.y0) (d := e.ys) hodd 0 a
    simp only [Nat.mul_zero, Nat.zero_add] at hr hall
    refine ⟨r, hr, fun s hs le pos => ?_⟩
    obtain ⟨m, j0, u, hm, hj0, hu, h3⟩ := hall s hs
    obtain ⟨k, hk⟩ := twinMinus1_eq (TwinMinus1Merges.toPlus2 hm hj0 (TwinPlus2Merges.stop hu h3))
    have ha := joinEq hj1 s; have hb := joinEq hj2 s
    simp only [iterate_zero_apply, LiveTwinEntry.formB, LiveTwinEntry.formC, form_upper_value] at ha hb
    dsimp only [TriplingLowerAffineForm.value] at ha hb
    have ha' : shortcutStep^[e.o1] (9 * parent (e.hB0 + e.hBs * s) - 1) = 3 * (e.y0 + e.ys * s) - 1 := by
      rw [ha, show 3 * e.ys * s = 3 * (e.ys * s) by ring]; omega
    exact mkPaid s ⟨k + e.o1, k + e.o2, by
      rw [iterate_add_apply shortcutStep k e.o1, iterate_add_apply shortcutStep k e.o2, ha', hb, hk]⟩ le pos
  · rw [hkind] at h2
    obtain ⟨hj1, hj2, hodd, hy0⟩ := of_decide_eq_true h2
    obtain ⟨r, hr, hall⟩ := exists_minus1_residue (c := e.y0) (d := e.ys) hodd 0 a
    simp only [Nat.mul_zero, Nat.zero_add] at hr hall
    refine ⟨r, hr, fun s hs le pos => ?_⟩
    obtain ⟨m, j0, u, hm, hj0, hu, h3⟩ := hall s hs
    obtain ⟨k, hk⟩ := twinMinus1_eq (TwinMinus1Merges.toPlus2 hm hj0 (TwinPlus2Merges.stop hu h3))
    have ha := joinEq hj1 s; have hb := joinEq hj2 s
    simp only [iterate_zero_apply, LiveTwinEntry.formB, LiveTwinEntry.formC, form_upper_value] at ha hb
    dsimp only [TriplingLowerAffineForm.value] at ha hb
    have hb' : shortcutStep^[e.o2] (9 * parent (e.hC0 + e.hCs * s) - 1) = 3 * (e.y0 + e.ys * s) - 1 := by
      rw [hb, show 3 * e.ys * s = 3 * (e.ys * s) by ring]; omega
    exact mkPaid s ⟨k + e.o1, k + e.o2, by
      rw [iterate_add_apply shortcutStep k e.o1, iterate_add_apply shortcutStep k e.o2, ha, hb', hk.symm]⟩ le pos
  · rw [hkind] at h2; simp at h2

theorem entry_exact_paid {L mult : ℕ} {price : ℕ → ℕ} {e : LiveTwinEntry}
    (ok : e.valid = true) (hk0 : e.kind = 0) (s : ℕ)
    (le : price (parent (e.hC0 + e.hCs * s)) ≤ price (parent (e.hB0 + e.hBs * s)))
    (pos : 0 < price (parent (e.hB0 + e.hBs * s))) :
    Paid (ThreeRow314Price.weight L price mult) (e.hB0 + e.hBs * s) := by
  unfold LiveTwinEntry.valid at ok
  simp only [Bool.and_eq_true, hk0] at ok
  obtain ⟨⟨⟨okC, okH⟩, h1⟩, h2⟩ := ok
  obtain ⟨hlt0, hlts, hlo⟩ := of_decide_eq_true h1
  have hhi := of_decide_eq_true h2
  have hlo_eq := joinEq hlo s; have hhi_eq := joinEq hhi s
  simp only [LiveTwinEntry.formB, LiveTwinEntry.formC, form_value, form_upper_value] at hlo_eq hhi_eq
  exact paid_of_live (live_of_flag s okC) (live_of_flag s okH) (by nlinarith) le pos ⟨e.m1, e.m2, hlo_eq⟩ ⟨e.o1, e.o2, hhi_eq⟩

def crossTierDeepFamilies : List LiveTwinEntry := [
  ⟨50, 1024, 28, 576, 8, 4, 15, 11, 2900, 59049, false, false, 4⟩,
  ⟨146, 1024, 82, 576, 8, 4, 15, 11, 25307, 177147, false, false, 1⟩,
  ⟨274, 1024, 154, 576, 8, 4, 15, 11, 15817, 59049, false, false, 4⟩,
  ⟨466, 2048, 262, 1152, 8, 4, 16, 12, 40333, 177147, false, false, 4⟩,
  ⟨914, 2048, 514, 1152, 8, 4, 16, 12, 79084, 177147, false, false, 4⟩,
  ⟨1234, 2048, 694, 1152, 8, 4, 16, 12, 106763, 177147, false, false, 4⟩,
  ⟨1490, 2048, 838, 1152, 8, 4, 16, 12, 128906, 177147, false, false, 1⟩,
  ⟨1682, 2048, 946, 1152, 8, 4, 16, 12, 145514, 177147, false, false, 0⟩,
  ⟨1938, 2048, 1090, 1152, 8, 4, 16, 12, 167657, 177147, false, false, 1⟩,
  ⟨978, 4096, 550, 2304, 8, 4, 17, 13, 42310, 177147, false, false, 4⟩,
  ⟨1362, 4096, 766, 2304, 8, 4, 17, 13, 176752, 531441, false, false, 4⟩,
  ⟨1810, 4096, 1018, 2304, 8, 4, 17, 13, 78293, 177147, false, false, 4⟩,
  ⟨2610, 4096, 1468, 2304, 8, 4, 17, 13, 112892, 177147, false, false, 4⟩,
  ⟨3410, 4096, 1918, 2304, 8, 4, 17, 13, 442472, 531441, false, false, 1⟩,
  ⟨3474, 4096, 1954, 2304, 8, 4, 17, 13, 150259, 177147, false, false, 4⟩,
  ⟨1716, 8192, 407, 1944, 10, 0, 18, 8, 111341, 531441, false, true, 2⟩,
  ⟨2138, 8192, 338, 1296, 9, 0, 18, 9, 138718, 531441, false, false, 3⟩,
  ⟨2866, 8192, 1612, 4608, 8, 4, 18, 14, 185945, 531441, false, false, 1⟩,
  ⟨3280, 8192, 2335, 5832, 14, 4, 18, 8, 638408, 1594323, false, true, 2⟩,
  ⟨4498, 8192, 1423, 2592, 12, 4, 18, 10, 97273, 177147, false, true, 4⟩,
  ⟨4606, 8192, 3279, 5832, 14, 4, 18, 8, 896474, 1594323, false, true, 2⟩,
  ⟨4690, 8192, 2638, 4608, 8, 4, 18, 14, 304274, 531441, false, false, 4⟩,
  ⟨4754, 8192, 2674, 4608, 8, 4, 18, 14, 102809, 177147, false, false, 3⟩,
  ⟨5930, 8192, 1407, 1944, 14, 4, 13, 3, 4103642, 5668704, false, true, 0⟩,
  ⟨6162, 8192, 3466, 4608, 8, 4, 18, 14, 133256, 177147, false, false, 4⟩,
  ⟨6234, 8192, 986, 1296, 9, 0, 18, 9, 404438, 531441, false, false, 2⟩,
  ⟨6354, 8192, 3574, 4608, 8, 4, 18, 14, 412223, 531441, false, false, 4⟩,
  ⟨6962, 8192, 3916, 4608, 8, 4, 18, 14, 451666, 531441, false, false, 4⟩,
  ⟨2687, 4096, 106, 162, 11, 0, 17, 6, 116222, 177147, true, false, 2⟩,
  ⟨7463, 16384, 1574, 3456, 11, 4, 19, 12, 726250, 1594323, true, false, 1⟩,
  ⟨11815, 16384, 2492, 3456, 11, 4, 19, 12, 1149742, 1594323, true, false, 1⟩,
  ⟨12319, 16384, 1096, 1458, 17, 4, 13, 0, 2841569, 3779136, true, false, 0⟩,
  ⟨1471, 262144, 87, 15552, 16, 4, 23, 11, 80534, 14348907, true, true, 3⟩,
  ⟨11943, 262144, 2519, 55296, 11, 4, 23, 16, 653737, 14348907, true, true, 3⟩,
  ⟨18695, 262144, 3743, 52488, 15, 0, 23, 8, 1023320, 14348907, true, true, 2⟩,
  ⟨34239, 262144, 2031, 15552, 16, 4, 23, 11, 624716, 4782969, true, true, 3⟩,
  ⟨36519, 262144, 7703, 55296, 11, 4, 23, 16, 1998947, 14348907, true, true, 3⟩,
  ⟨36703, 262144, 2903, 20736, 14, 4, 23, 13, 669673, 4782969, true, true, 4⟩,
  ⟨39951, 262144, 7999, 52488, 19, 4, 23, 8, 2186804, 14348907, true, true, 2⟩,
  ⟨54607, 262144, 6479, 31104, 11, 0, 23, 12, 110705, 531441, true, true, 4⟩,
  ⟨54887, 262144, 3663, 17496, 19, 4, 15, 0, 9495233, 45349632, true, true, 0⟩,
  ⟨64351, 262144, 2863, 11664, 18, 4, 23, 9, 1174126, 4782969, true, true, 1⟩,
  ⟨71335, 262144, 15047, 55296, 11, 4, 23, 16, 3904661, 14348907, true, true, 4⟩,
  ⟨74967, 262144, 6671, 23328, 13, 0, 23, 10, 1367822, 4782969, true, true, 3⟩,
  ⟨124575, 262144, 3695, 7776, 17, 4, 23, 10, 757649, 1594323, true, true, 1⟩,
  ⟨124591, 262144, 11087, 23328, 17, 4, 23, 10, 757747, 1594323, true, true, 4⟩,
  ⟨124975, 262144, 25023, 52488, 19, 4, 23, 8, 6840740, 14348907, true, true, 2⟩,
  ⟨132799, 262144, 8863, 17496, 19, 4, 23, 8, 2423000, 4782969, true, true, 2⟩,
  ⟨139871, 262144, 9335, 17496, 15, 0, 23, 8, 2552033, 4782969, true, true, 2⟩,
  ⟨146231, 262144, 29279, 52488, 15, 0, 23, 8, 8004224, 14348907, true, true, 2⟩,
  ⟨156375, 262144, 2319, 3888, 16, 2, 23, 9, 951052, 1594323, true, true, 1⟩,
  ⟨167775, 262144, 13271, 20736, 14, 4, 23, 13, 3061157, 4782969, true, true, 1⟩,
  ⟨192167, 262144, 40535, 55296, 11, 4, 23, 16, 31555831, 43046721, true, true, 3⟩,
  ⟨200359, 262144, 42263, 55296, 11, 4, 23, 16, 32901041, 43046721, true, true, 3⟩,
  ⟨202535, 262144, 24031, 31104, 15, 4, 23, 12, 11086121, 14348907, true, true, 3⟩,
  ⟨217071, 262144, 43463, 52488, 15, 0, 23, 8, 11881775, 14348907, true, true, 2⟩,
  ⟨242303, 262144, 9583, 10368, 11, 0, 23, 12, 1473655, 1594323, true, true, 3⟩,
  ⟨246191, 262144, 16431, 17496, 19, 4, 23, 8, 13475708, 14348907, true, true, 1⟩,
  ⟨248447, 262144, 5527, 5832, 19, 4, 23, 8, 4533065, 4782969, true, true, 1⟩,
  ⟨255647, 262144, 7583, 7776, 17, 4, 23, 10, 1554811, 1594323, true, true, 4⟩
]

private theorem checked_crossTierDeep : crossTierDeepFamilies.all LiveTwinEntry.valid = true := by decide +kernel

theorem crossTierDeep_infinite_paid {L mult : ℕ} {price : ℕ → ℕ} {e : LiveTwinEntry}
    (mem : e ∈ crossTierDeepFamilies) (a : ℕ) :
    ∃ r < 2 ^ (a + 4), ∀ s, s % 2 ^ (a + 4) = r →
      price (parent (e.hC0 + e.hCs * s)) ≤ price (parent (e.hB0 + e.hBs * s)) →
      0 < price (parent (e.hB0 + e.hBs * s)) →
      Paid (ThreeRow314Price.weight L price mult) (e.hB0 + e.hBs * s) :=
  entry_infinite_paid (List.all_eq_true.mp checked_crossTierDeep e mem) a

theorem crossTierDeep_exact_paid {L mult : ℕ} {price : ℕ → ℕ} {e : LiveTwinEntry}
    (mem : e ∈ crossTierDeepFamilies) (hk0 : e.kind = 0) (s : ℕ)
    (le : price (parent (e.hC0 + e.hCs * s)) ≤ price (parent (e.hB0 + e.hBs * s)))
    (pos : 0 < price (parent (e.hB0 + e.hBs * s))) :
    Paid (ThreeRow314Price.weight L price mult) (e.hB0 + e.hBs * s) :=
  entry_exact_paid (List.all_eq_true.mp checked_crossTierDeep e mem) hk0 s le pos

#print axioms entry_infinite_paid
#print axioms entry_exact_paid
#print axioms crossTierDeep_infinite_paid
#print axioms crossTierDeep_exact_paid

end CollatzConjecture.Row314CrossTierDeepTwinFamilies
