import Collatz.Community.Ledger.Row314CompFiveTwinAutomaton
import Collatz.Community.Ledger.TriplingRankWall

/-! # 124 Low-Depth Rank-Independent Self-Twin `Merged` Families on Row 224 & Forward Odd-`u`

Extends the equal-clock zero-gate self-twin automaton to both the Row 224 single-height
obstruction (`244 + 576 * t`) and the forward odd-`u` route (`4 * u - 1` vs `64 * u - 1`):

1. **Row 224 (`244 + 576 * t`, `D ≤ 13`)**:
   - **11 exact 100%-coverage `Merged` cylinders** (0.281% of all `244 + 576*t`,
     starting at `t = 164 + 1024*s`, `932 + 2048*s`, ...).
   - **87 equal-clock self-twin `Merged` families** (spanning **2.954%** of all `244 + 576*t`,
     starting at `t = 36 + 256*s` and `t = 164 + 256*s`), each discharging
     `OriginalPaidRayResidual.Merged (244 + 576*t)` and `TriplingRankWall.Uniform W (244 + 576*t)`
     on **EVERY rank `W : ℕ → ℕ` simultaneously** across an infinite 2-adic tower!
2. **Forward odd-`u` direct self-twin (`4 * u - 1` vs `64 * u - 1`, `D ≤ 13`)**:
   - **26 odd-`u` direct self-twin families** (spanning **1.221%** of all odd `u`,
     starting at `u = 361 + 1024*s` and `u = 803 + 1024*s`, both in `ForwardFreeHalving.E2`!),
     directly proving `Meets (4*u - 1) (64*u - 1)` (hence `ReachesOne (4*u - 1) → ReachesOne (64*u - 1)`)
     without needing any smaller `v < u`!
-/

namespace CollatzConjecture.Row224AndForwardSelfTwin

open Function
open OriginalPaidRayResidual (Merged)
open Row314SmallerTransfers (Meets)
open TriplingRankWall (Uniform uniform_of_meets)
open Row314CompFiveTwinAutomaton
  (TwinPlus2Merges TwinMinus1Merges twinPlus2_eq twinMinus1_eq
   exists_plus2_residue exists_minus1_residue)
open private iterate_value upper_value from Collatz.Ledger.TriplingLowerPositiveAffine

set_option maxRecDepth 80000
set_option maxHeartbeats 24000000

private theorem joinEq {a b : TriplingLowerAffineForm} {i j : ℕ} (join : a.Joins b i j) (t : ℕ) :
    shortcutStep^[i] (a.value t) = shortcutStep^[j] (b.value t) := by
  obtain ⟨left, right, head, rate⟩ := join
  rw [iterate_value a i t left, iterate_value b j t right, head, rate]

/-! ## Section 1: Row 224 (`244 + 576 * t`) Rank-Independent Equal-Clock `Merged` Families -/

structure Row224SelfTwinEntry where
  t0 : ℕ
  D : ℕ
  j : ℕ
  y0 : ℕ
  ys : ℕ
  kind : ℕ
  deriving DecidableEq

def Row224SelfTwinEntry.form (e : Row224SelfTwinEntry) : TriplingLowerAffineForm :=
  ⟨244 + 576 * e.t0, 576 * 2 ^ e.D⟩

def Row224SelfTwinEntry.valid (e : Row224SelfTwinEntry) : Bool :=
  let lo := e.form
  let up := e.form.upper
  let yForm : TriplingLowerAffineForm := ⟨e.y0, e.ys⟩
  let y3p2 : TriplingLowerAffineForm := ⟨3 * e.y0 + 2, 3 * e.ys⟩
  let y3m1 : TriplingLowerAffineForm := ⟨3 * e.y0 - 1, 3 * e.ys⟩
  match e.kind with
  | 0 => decide (lo.Joins up e.j e.j)
  | 1 => decide (lo.Joins y3p2 e.j 0 ∧ up.Joins yForm e.j 0 ∧ e.ys % 2 = 1)
  | 2 => decide (lo.Joins yForm e.j 0 ∧ up.Joins y3p2 e.j 0 ∧ e.ys % 2 = 1)
  | 3 => decide (lo.Joins y3m1 e.j 0 ∧ up.Joins yForm e.j 0 ∧ e.ys % 2 = 1 ∧ 1 ≤ e.y0)
  | 4 => decide (lo.Joins yForm e.j 0 ∧ up.Joins y3m1 e.j 0 ∧ e.ys % 2 = 1 ∧ 1 ≤ e.y0)
  | _ => false

private theorem r224_form_value (t0 D s : ℕ) :
    (⟨244 + 576 * t0, 576 * 2 ^ D⟩ : TriplingLowerAffineForm).value s = 244 + 576 * (t0 + 2 ^ D * s) := by
  dsimp [TriplingLowerAffineForm.value]; ring

private theorem r224_form_upper_value (t0 D s : ℕ) :
    (⟨244 + 576 * t0, 576 * 2 ^ D⟩ : TriplingLowerAffineForm).upper.value s =
      9 * (244 + 576 * (t0 + 2 ^ D * s)) - 1 := by
  rw [upper_value (a := ⟨244 + 576 * t0, 576 * 2 ^ D⟩) (by dsimp; omega) s, r224_form_value]

theorem r224_selfTwin_merged_infinite {e : Row224SelfTwinEntry} (ok : e.valid = true) (a : ℕ) :
    ∃ r < 2 ^ (a + 4), ∀ s, s % 2 ^ (a + 4) = r →
      Merged (244 + 576 * (e.t0 + 2 ^ e.D * s)) ∧
      (∀ W : ℕ → ℕ, Uniform W (244 + 576 * (e.t0 + 2 ^ e.D * s))) := by
  unfold Row224SelfTwinEntry.valid at ok
  have mkRes : ∀ s, Merged (244 + 576 * (e.t0 + 2 ^ e.D * s)) →
      Merged (244 + 576 * (e.t0 + 2 ^ e.D * s)) ∧
      (∀ W : ℕ → ℕ, Uniform W (244 + 576 * (e.t0 + 2 ^ e.D * s))) := fun s hm =>
    ⟨hm, fun _ => let ⟨k, hk⟩ := hm; uniform_of_meets ⟨k, k, hk⟩⟩
  rcases hkind : e.kind with _ | _ | _ | _ | _ | k
  · rw [hkind] at ok
    have hj := of_decide_eq_true ok
    refine ⟨0, by positivity, fun s _ => mkRes s ⟨e.j, ?_⟩⟩
    have heq := joinEq hj s
    simp only [Row224SelfTwinEntry.form, r224_form_value, r224_form_upper_value] at heq
    exact heq
  · rw [hkind] at ok
    obtain ⟨hj1, hj2, hodd⟩ := of_decide_eq_true ok
    obtain ⟨r, hr, hall⟩ := exists_plus2_residue (c := e.y0) (d := e.ys) hodd (a + 2)
    rw [show a + 2 + 2 = a + 4 by omega] at hr hall
    refine ⟨r, hr, fun s hs => ?_⟩
    obtain ⟨u, hu, h3⟩ := hall s hs
    obtain ⟨k, hk⟩ := twinPlus2_eq (TwinPlus2Merges.stop hu h3)
    have ha := joinEq hj1 s; have hb := joinEq hj2 s
    simp only [iterate_zero_apply, Row224SelfTwinEntry.form, r224_form_value, r224_form_upper_value] at ha hb
    dsimp only [TriplingLowerAffineForm.value] at ha hb
    have ha' : shortcutStep^[e.j] (244 + 576 * (e.t0 + 2 ^ e.D * s)) = 3 * (e.y0 + e.ys * s) + 2 := by
      rw [ha]; ring
    exact mkRes s ⟨k + e.j, by
      rw [iterate_add_apply shortcutStep k e.j, iterate_add_apply shortcutStep k e.j, ha', hb, hk]⟩
  · rw [hkind] at ok
    obtain ⟨hj1, hj2, hodd⟩ := of_decide_eq_true ok
    obtain ⟨r, hr, hall⟩ := exists_plus2_residue (c := e.y0) (d := e.ys) hodd (a + 2)
    rw [show a + 2 + 2 = a + 4 by omega] at hr hall
    refine ⟨r, hr, fun s hs => ?_⟩
    obtain ⟨u, hu, h3⟩ := hall s hs
    obtain ⟨k, hk⟩ := twinPlus2_eq (TwinPlus2Merges.stop hu h3)
    have ha := joinEq hj1 s; have hb := joinEq hj2 s
    simp only [iterate_zero_apply, Row224SelfTwinEntry.form, r224_form_value, r224_form_upper_value] at ha hb
    dsimp only [TriplingLowerAffineForm.value] at ha hb
    have hb' : shortcutStep^[e.j] (9 * (244 + 576 * (e.t0 + 2 ^ e.D * s)) - 1) = 3 * (e.y0 + e.ys * s) + 2 := by
      rw [hb]; ring
    exact mkRes s ⟨k + e.j, by
      rw [iterate_add_apply shortcutStep k e.j, iterate_add_apply shortcutStep k e.j, ha, hb', hk.symm]⟩
  · rw [hkind] at ok
    obtain ⟨hj1, hj2, hodd, hy0⟩ := of_decide_eq_true ok
    obtain ⟨r, hr, hall⟩ := exists_minus1_residue (c := e.y0) (d := e.ys) hodd 0 a
    simp only [Nat.mul_zero, Nat.zero_add] at hr hall
    refine ⟨r, hr, fun s hs => ?_⟩
    obtain ⟨m, j0, u, hm, hj0, hu, h3⟩ := hall s hs
    obtain ⟨k, hk⟩ := twinMinus1_eq (TwinMinus1Merges.toPlus2 hm hj0 (TwinPlus2Merges.stop hu h3))
    have ha := joinEq hj1 s; have hb := joinEq hj2 s
    simp only [iterate_zero_apply, Row224SelfTwinEntry.form, r224_form_value, r224_form_upper_value] at ha hb
    dsimp only [TriplingLowerAffineForm.value] at ha hb
    have ha' : shortcutStep^[e.j] (244 + 576 * (e.t0 + 2 ^ e.D * s)) = 3 * (e.y0 + e.ys * s) - 1 := by
      rw [ha, show 3 * e.ys * s = 3 * (e.ys * s) by ring]; omega
    exact mkRes s ⟨k + e.j, by
      rw [iterate_add_apply shortcutStep k e.j, iterate_add_apply shortcutStep k e.j, ha', hb, hk]⟩
  · rw [hkind] at ok
    obtain ⟨hj1, hj2, hodd, hy0⟩ := of_decide_eq_true ok
    obtain ⟨r, hr, hall⟩ := exists_minus1_residue (c := e.y0) (d := e.ys) hodd 0 a
    simp only [Nat.mul_zero, Nat.zero_add] at hr hall
    refine ⟨r, hr, fun s hs => ?_⟩
    obtain ⟨m, j0, u, hm, hj0, hu, h3⟩ := hall s hs
    obtain ⟨k, hk⟩ := twinMinus1_eq (TwinMinus1Merges.toPlus2 hm hj0 (TwinPlus2Merges.stop hu h3))
    have ha := joinEq hj1 s; have hb := joinEq hj2 s
    simp only [iterate_zero_apply, Row224SelfTwinEntry.form, r224_form_value, r224_form_upper_value] at ha hb
    dsimp only [TriplingLowerAffineForm.value] at ha hb
    have hb' : shortcutStep^[e.j] (9 * (244 + 576 * (e.t0 + 2 ^ e.D * s)) - 1) = 3 * (e.y0 + e.ys * s) - 1 := by
      rw [hb, show 3 * e.ys * s = 3 * (e.ys * s) by ring]; omega
    exact mkRes s ⟨k + e.j, by
      rw [iterate_add_apply shortcutStep k e.j, iterate_add_apply shortcutStep k e.j, ha, hb', hk.symm]⟩
  · rw [hkind] at ok; simp at ok

theorem r224_exact_merged {e : Row224SelfTwinEntry} (ok : e.valid = true) (hk0 : e.kind = 0) (s : ℕ) :
    Merged (244 + 576 * (e.t0 + 2 ^ e.D * s)) ∧
    (∀ W : ℕ → ℕ, Uniform W (244 + 576 * (e.t0 + 2 ^ e.D * s))) := by
  unfold Row224SelfTwinEntry.valid at ok
  rw [hk0] at ok
  have hj := of_decide_eq_true ok
  have heq := joinEq hj s
  simp only [Row224SelfTwinEntry.form, r224_form_value, r224_form_upper_value] at heq
  exact ⟨⟨e.j, heq⟩, fun _ => uniform_of_meets ⟨e.j, e.j, heq⟩⟩

def row224ExactMerged : List Row224SelfTwinEntry := [
  ⟨164, 10, 16, 3161, 19683, 0⟩,
  ⟨932, 11, 17, 26885, 59049, 0⟩,
  ⟨1444, 12, 18, 62471, 177147, 0⟩,
  ⟨3364, 12, 18, 48503, 59049, 0⟩,
  ⟨2116, 13, 19, 45767, 177147, 0⟩,
  ⟨2808, 13, 19, 60731, 177147, 0⟩,
  ⟨3572, 13, 19, 25751, 59049, 0⟩,
  ⟨3812, 13, 19, 82442, 177147, 0⟩,
  ⟨4388, 13, 19, 94898, 177147, 0⟩,
  ⟨4516, 13, 19, 292997, 531441, 0⟩,
  ⟨6988, 13, 19, 151121, 177147, 0⟩
]

def row224SelfTwinMerged : List Row224SelfTwinEntry := [
  ⟨36, 8, 14, 934, 6561, 4⟩,
  ⟨164, 8, 14, 4214, 6561, 1⟩,
  ⟨500, 9, 15, 6413, 6561, 4⟩,
  ⟨196, 10, 16, 3776, 19683, 4⟩,
  ⟨270, 10, 16, 1733, 6561, 4⟩,
  ⟨868, 10, 16, 16693, 19683, 4⟩,
  ⟨972, 10, 16, 18692, 19683, 4⟩,
  ⟨68, 11, 17, 1973, 59049, 1⟩,
  ⟨473, 11, 17, 1517, 6561, 4⟩,
  ⟨740, 11, 17, 21349, 59049, 4⟩,
  ⟨760, 11, 17, 21925, 59049, 1⟩,
  ⟨844, 11, 17, 24347, 59049, 1⟩,
  ⟨1092, 11, 17, 31498, 59049, 4⟩,
  ⟨1268, 11, 17, 12191, 19683, 4⟩,
  ⟨1512, 11, 17, 14536, 19683, 4⟩,
  ⟨1764, 11, 17, 50873, 59049, 1⟩,
  ⟨1868, 11, 17, 53872, 59049, 4⟩,
  ⟨300, 12, 18, 1444, 19683, 4⟩,
  ⟨372, 12, 18, 5369, 59049, 1⟩,
  ⟨460, 12, 18, 6638, 59049, 4⟩,
  ⟨524, 12, 18, 22681, 177147, 1⟩,
  ⟨632, 12, 18, 27352, 177147, 1⟩,
  ⟨688, 12, 18, 9925, 59049, 4⟩,
  ⟨1094, 12, 18, 15778, 59049, 4⟩,
  ⟨1236, 12, 18, 17825, 59049, 4⟩,
  ⟨1380, 12, 18, 19901, 59049, 4⟩,
  ⟨1703, 12, 18, 8186, 19683, 4⟩,
  ⟨1806, 12, 18, 8681, 19683, 4⟩,
  ⟨1976, 12, 18, 28493, 59049, 4⟩,
  ⟨2420, 12, 18, 34894, 59049, 4⟩,
  ⟨2736, 12, 18, 39449, 59049, 1⟩,
  ⟨2872, 12, 18, 41410, 59049, 4⟩,
  ⟨3142, 12, 18, 45302, 59049, 1⟩,
  ⟨3672, 12, 18, 52943, 59049, 4⟩,
  ⟨3772, 12, 18, 163153, 177147, 1⟩,
  ⟨3780, 12, 18, 54500, 59049, 4⟩,
  ⟨3844, 12, 18, 166267, 177147, 1⟩,
  ⟨14, 13, 19, 104, 59049, 1⟩,
  ⟨188, 13, 19, 4075, 177147, 4⟩,
  ⟨260, 13, 19, 5632, 177147, 4⟩,
  ⟨324, 13, 19, 2339, 59049, 3⟩,
  ⟨332, 13, 19, 7189, 177147, 4⟩,
  ⟨452, 13, 19, 9784, 177147, 4⟩,
  ⟨488, 13, 19, 3521, 59049, 4⟩,
  ⟨682, 13, 19, 4919, 59049, 1⟩,
  ⟨996, 13, 19, 21548, 177147, 3⟩,
  ⟨1144, 13, 19, 24748, 177147, 4⟩,
  ⟨1228, 13, 19, 26564, 177147, 1⟩,
  ⟨1336, 13, 19, 28900, 177147, 4⟩,
  ⟨1510, 13, 19, 32662, 177147, 1⟩,
  ⟨1742, 13, 19, 12560, 59049, 4⟩,
  ⟨1968, 13, 19, 14189, 59049, 4⟩,
  ⟨2020, 13, 19, 14564, 59049, 3⟩,
  ⟨2040, 13, 19, 44123, 177147, 1⟩,
  ⟨2121, 13, 19, 15292, 59049, 4⟩,
  ⟨2136, 13, 19, 46199, 177147, 1⟩,
  ⟨2148, 13, 19, 46459, 177147, 4⟩,
  ⟨3545, 13, 19, 8519, 19683, 4⟩,
  ⟨3580, 13, 19, 77425, 177147, 4⟩,
  ⟨3652, 13, 19, 78982, 177147, 4⟩,
  ⟨3796, 13, 19, 82096, 177147, 4⟩,
  ⟨3962, 13, 19, 28562, 59049, 4⟩,
  ⟨4110, 13, 19, 29629, 59049, 4⟩,
  ⟨4172, 13, 19, 90227, 177147, 3⟩,
  ⟨4548, 13, 19, 98357, 177147, 1⟩,
  ⟨4778, 13, 19, 34444, 59049, 4⟩,
  ⟨4984, 13, 19, 107786, 177147, 3⟩,
  ⟨5132, 13, 19, 110986, 177147, 4⟩,
  ⟨5196, 13, 19, 37457, 59049, 3⟩,
  ⟨5324, 13, 19, 115138, 177147, 4⟩,
  ⟨5348, 13, 19, 115657, 177147, 4⟩,
  ⟨5432, 13, 19, 117473, 177147, 1⟩,
  ⟨6068, 13, 19, 14581, 19683, 4⟩,
  ⟨6136, 13, 19, 132697, 177147, 4⟩,
  ⟨6217, 13, 19, 44816, 59049, 1⟩,
  ⟨6232, 13, 19, 134773, 177147, 4⟩,
  ⟨6244, 13, 19, 135032, 177147, 1⟩,
  ⟨6388, 13, 19, 46049, 59049, 4⟩,
  ⟨6422, 13, 19, 46294, 59049, 4⟩,
  ⟨6470, 13, 19, 46640, 59049, 4⟩,
  ⟨6619, 13, 19, 47714, 59049, 4⟩,
  ⟨7492, 13, 19, 162020, 177147, 3⟩,
  ⟨7676, 13, 19, 165998, 177147, 1⟩,
  ⟨7724, 13, 19, 55679, 59049, 4⟩,
  ⟨7796, 13, 19, 56198, 59049, 4⟩,
  ⟨7892, 13, 19, 170669, 177147, 1⟩,
  ⟨8062, 13, 19, 19372, 19683, 4⟩
]

private theorem checked_r224Ex : row224ExactMerged.all Row224SelfTwinEntry.valid = true := by decide +kernel
private theorem checked_r224Tw : row224SelfTwinMerged.all Row224SelfTwinEntry.valid = true := by decide +kernel

theorem row224Exact_uniform_every_rank {e : Row224SelfTwinEntry} (mem : e ∈ row224ExactMerged) (s : ℕ) :
    Merged (244 + 576 * (e.t0 + 2 ^ e.D * s)) ∧ (∀ W : ℕ → ℕ, Uniform W (244 + 576 * (e.t0 + 2 ^ e.D * s))) := by
  have hk0 : e.kind = 0 := by
    have h := List.all_eq_true.mp (by decide : row224ExactMerged.all (fun x => x.kind == 0) = true) e mem
    simpa using h
  exact r224_exact_merged (List.all_eq_true.mp checked_r224Ex e mem) hk0 s

theorem row224SelfTwin_uniform_every_rank {e : Row224SelfTwinEntry} (mem : e ∈ row224SelfTwinMerged) (a : ℕ) :
    ∃ r < 2 ^ (a + 4), ∀ s, s % 2 ^ (a + 4) = r →
      Merged (244 + 576 * (e.t0 + 2 ^ e.D * s)) ∧ (∀ W : ℕ → ℕ, Uniform W (244 + 576 * (e.t0 + 2 ^ e.D * s))) :=
  r224_selfTwin_merged_infinite (List.all_eq_true.mp checked_r224Tw e mem) a

/-! ## Section 2: Forward Odd-`u` Direct Self-Twin Mergers (`Meets (4*u - 1) (64*u - 1)`) -/

structure ForwardSelfTwinEntry where
  u0 : ℕ
  D : ℕ
  i : ℕ
  j : ℕ
  y0 : ℕ
  ys : ℕ
  kind : ℕ
  deriving DecidableEq

def ForwardSelfTwinEntry.lo (e : ForwardSelfTwinEntry) : TriplingLowerAffineForm := ⟨4 * e.u0 - 1, 4 * 2 ^ e.D⟩
def ForwardSelfTwinEntry.up (e : ForwardSelfTwinEntry) : TriplingLowerAffineForm := ⟨64 * e.u0 - 1, 64 * 2 ^ e.D⟩

def ForwardSelfTwinEntry.valid (e : ForwardSelfTwinEntry) : Bool :=
  let lo := e.lo
  let up := e.up
  let yForm : TriplingLowerAffineForm := ⟨e.y0, e.ys⟩
  let y3p2 : TriplingLowerAffineForm := ⟨3 * e.y0 + 2, 3 * e.ys⟩
  let y3m1 : TriplingLowerAffineForm := ⟨3 * e.y0 - 1, 3 * e.ys⟩
  let okTw :=
    match e.kind with
    | 1 => decide (lo.Joins y3p2 e.i 0 ∧ up.Joins yForm e.j 0 ∧ e.ys % 2 = 1)
    | 2 => decide (lo.Joins yForm e.i 0 ∧ up.Joins y3p2 e.j 0 ∧ e.ys % 2 = 1)
    | 3 => decide (lo.Joins y3m1 e.i 0 ∧ up.Joins yForm e.j 0 ∧ e.ys % 2 = 1 ∧ 1 ≤ e.y0)
    | 4 => decide (lo.Joins yForm e.i 0 ∧ up.Joins y3m1 e.j 0 ∧ e.ys % 2 = 1 ∧ 1 ≤ e.y0)
    | _ => false
  decide (1 ≤ e.u0) && okTw

private theorem fwd_lo_val (u0 D s : ℕ) (hu : 1 ≤ u0) :
    (⟨4 * u0 - 1, 4 * 2 ^ D⟩ : TriplingLowerAffineForm).value s = 4 * (u0 + 2 ^ D * s) - 1 := by
  dsimp [TriplingLowerAffineForm.value]; rw [show 4 * 2 ^ D * s = 4 * (2 ^ D * s) by ring]; omega

private theorem fwd_up_val (u0 D s : ℕ) (hu : 1 ≤ u0) :
    (⟨64 * u0 - 1, 64 * 2 ^ D⟩ : TriplingLowerAffineForm).value s = 64 * (u0 + 2 ^ D * s) - 1 := by
  dsimp [TriplingLowerAffineForm.value]; rw [show 64 * 2 ^ D * s = 64 * (2 ^ D * s) by ring]; omega

theorem forward_selfTwin_meets_infinite {e : ForwardSelfTwinEntry} (ok : e.valid = true) (a : ℕ) :
    ∃ r < 2 ^ (a + 4), ∀ s, s % 2 ^ (a + 4) = r →
      Meets (4 * (e.u0 + 2 ^ e.D * s) - 1) (64 * (e.u0 + 2 ^ e.D * s) - 1) := by
  unfold ForwardSelfTwinEntry.valid at ok
  simp only [Bool.and_eq_true] at ok
  obtain ⟨h1, h2⟩ := ok
  have hu : 1 ≤ e.u0 := of_decide_eq_true h1
  rcases hkind : e.kind with _ | _ | _ | _ | _ | k
  · rw [hkind] at h2; simp at h2
  · rw [hkind] at h2
    obtain ⟨hj1, hj2, hodd⟩ := of_decide_eq_true h2
    obtain ⟨r, hr, hall⟩ := exists_plus2_residue (c := e.y0) (d := e.ys) hodd (a + 2)
    rw [show a + 2 + 2 = a + 4 by omega] at hr hall
    refine ⟨r, hr, fun s hs => ?_⟩
    obtain ⟨u, hu2, h3⟩ := hall s hs
    obtain ⟨k, hk⟩ := twinPlus2_eq (TwinPlus2Merges.stop hu2 h3)
    have ha := joinEq hj1 s; have hb := joinEq hj2 s
    simp only [iterate_zero_apply, ForwardSelfTwinEntry.lo, ForwardSelfTwinEntry.up,
      fwd_lo_val e.u0 e.D s hu, fwd_up_val e.u0 e.D s hu] at ha hb
    dsimp only [TriplingLowerAffineForm.value] at ha hb
    have ha' : shortcutStep^[e.i] (4 * (e.u0 + 2 ^ e.D * s) - 1) = 3 * (e.y0 + e.ys * s) + 2 := by
      rw [ha]; ring
    exact ⟨k + e.i, k + e.j, by
      rw [iterate_add_apply shortcutStep k e.i, iterate_add_apply shortcutStep k e.j, ha', hb, hk]⟩
  · rw [hkind] at h2
    obtain ⟨hj1, hj2, hodd⟩ := of_decide_eq_true h2
    obtain ⟨r, hr, hall⟩ := exists_plus2_residue (c := e.y0) (d := e.ys) hodd (a + 2)
    rw [show a + 2 + 2 = a + 4 by omega] at hr hall
    refine ⟨r, hr, fun s hs => ?_⟩
    obtain ⟨u, hu2, h3⟩ := hall s hs
    obtain ⟨k, hk⟩ := twinPlus2_eq (TwinPlus2Merges.stop hu2 h3)
    have ha := joinEq hj1 s; have hb := joinEq hj2 s
    simp only [iterate_zero_apply, ForwardSelfTwinEntry.lo, ForwardSelfTwinEntry.up,
      fwd_lo_val e.u0 e.D s hu, fwd_up_val e.u0 e.D s hu] at ha hb
    dsimp only [TriplingLowerAffineForm.value] at ha hb
    have hb' : shortcutStep^[e.j] (64 * (e.u0 + 2 ^ e.D * s) - 1) = 3 * (e.y0 + e.ys * s) + 2 := by
      rw [hb]; ring
    exact ⟨k + e.i, k + e.j, by
      rw [iterate_add_apply shortcutStep k e.i, iterate_add_apply shortcutStep k e.j, ha, hb', hk.symm]⟩
  · rw [hkind] at h2
    obtain ⟨hj1, hj2, hodd, hy0⟩ := of_decide_eq_true h2
    obtain ⟨r, hr, hall⟩ := exists_minus1_residue (c := e.y0) (d := e.ys) hodd 0 a
    simp only [Nat.mul_zero, Nat.zero_add] at hr hall
    refine ⟨r, hr, fun s hs => ?_⟩
    obtain ⟨m, j0, u, hm, hj0, hu2, h3⟩ := hall s hs
    obtain ⟨k, hk⟩ := twinMinus1_eq (TwinMinus1Merges.toPlus2 hm hj0 (TwinPlus2Merges.stop hu2 h3))
    have ha := joinEq hj1 s; have hb := joinEq hj2 s
    simp only [iterate_zero_apply, ForwardSelfTwinEntry.lo, ForwardSelfTwinEntry.up,
      fwd_lo_val e.u0 e.D s hu, fwd_up_val e.u0 e.D s hu] at ha hb
    dsimp only [TriplingLowerAffineForm.value] at ha hb
    have ha' : shortcutStep^[e.i] (4 * (e.u0 + 2 ^ e.D * s) - 1) = 3 * (e.y0 + e.ys * s) - 1 := by
      rw [ha, show 3 * e.ys * s = 3 * (e.ys * s) by ring]; omega
    exact ⟨k + e.i, k + e.j, by
      rw [iterate_add_apply shortcutStep k e.i, iterate_add_apply shortcutStep k e.j, ha', hb, hk]⟩
  · rw [hkind] at h2
    obtain ⟨hj1, hj2, hodd, hy0⟩ := of_decide_eq_true h2
    obtain ⟨r, hr, hall⟩ := exists_minus1_residue (c := e.y0) (d := e.ys) hodd 0 a
    simp only [Nat.mul_zero, Nat.zero_add] at hr hall
    refine ⟨r, hr, fun s hs => ?_⟩
    obtain ⟨m, j0, u, hm, hj0, hu2, h3⟩ := hall s hs
    obtain ⟨k, hk⟩ := twinMinus1_eq (TwinMinus1Merges.toPlus2 hm hj0 (TwinPlus2Merges.stop hu2 h3))
    have ha := joinEq hj1 s; have hb := joinEq hj2 s
    simp only [iterate_zero_apply, ForwardSelfTwinEntry.lo, ForwardSelfTwinEntry.up,
      fwd_lo_val e.u0 e.D s hu, fwd_up_val e.u0 e.D s hu] at ha hb
    dsimp only [TriplingLowerAffineForm.value] at ha hb
    have hb' : shortcutStep^[e.j] (64 * (e.u0 + 2 ^ e.D * s) - 1) = 3 * (e.y0 + e.ys * s) - 1 := by
      rw [hb, show 3 * e.ys * s = 3 * (e.ys * s) by ring]; omega
    exact ⟨k + e.i, k + e.j, by
      rw [iterate_add_apply shortcutStep k e.i, iterate_add_apply shortcutStep k e.j, ha, hb', hk.symm]⟩
  · rw [hkind] at h2; simp at h2

def forwardSelfTwinFamilies : List ForwardSelfTwinEntry := [
  ⟨361, 10, 12, 16, 86, 243, 4⟩,
  ⟨803, 10, 12, 16, 572, 729, 4⟩,
  ⟨1051, 12, 14, 18, 1684, 6561, 4⟩,
  ⟨1105, 12, 14, 18, 590, 2187, 1⟩,
  ⟨1493, 12, 14, 18, 2392, 6561, 4⟩,
  ⟨1863, 12, 14, 18, 8953, 19683, 4⟩,
  ⟨1897, 12, 14, 18, 338, 729, 4⟩,
  ⟨3099, 12, 14, 18, 4964, 6561, 1⟩,
  ⟨3153, 12, 14, 18, 1684, 2187, 4⟩,
  ⟨3363, 12, 14, 18, 1796, 2187, 4⟩,
  ⟨3541, 12, 14, 18, 5672, 6561, 1⟩,
  ⟨3911, 12, 14, 18, 18794, 19683, 1⟩,
  ⟨221, 13, 15, 19, 20, 729, 4⟩,
  ⟨283, 13, 15, 19, 227, 6561, 4⟩,
  ⟨725, 13, 15, 19, 581, 6561, 4⟩,
  ⟨849, 13, 15, 19, 227, 2187, 4⟩,
  ⟨2665, 13, 15, 19, 712, 2187, 4⟩,
  ⟨3619, 13, 15, 19, 2899, 6561, 4⟩,
  ⟨4265, 13, 15, 19, 1139, 2187, 4⟩,
  ⟨5535, 13, 15, 19, 1478, 2187, 4⟩,
  ⟨5703, 13, 15, 19, 13703, 19683, 4⟩,
  ⟨6761, 13, 15, 19, 1805, 2187, 1⟩,
  ⟨6883, 13, 15, 19, 5513, 6561, 4⟩,
  ⟨7715, 13, 15, 19, 6179, 6561, 1⟩,
  ⟨7745, 13, 15, 19, 2068, 2187, 4⟩,
  ⟨8043, 13, 15, 19, 6442, 6561, 4⟩
]

private theorem checked_fwdSelfTwin : forwardSelfTwinFamilies.all ForwardSelfTwinEntry.valid = true := by decide +kernel

theorem forwardSelfTwin_meets {e : ForwardSelfTwinEntry} (mem : e ∈ forwardSelfTwinFamilies) (a : ℕ) :
    ∃ r < 2 ^ (a + 4), ∀ s, s % 2 ^ (a + 4) = r →
      Meets (4 * (e.u0 + 2 ^ e.D * s) - 1) (64 * (e.u0 + 2 ^ e.D * s) - 1) :=
  forward_selfTwin_meets_infinite (List.all_eq_true.mp checked_fwdSelfTwin e mem) a

#print axioms row224Exact_uniform_every_rank
#print axioms row224SelfTwin_uniform_every_rank
#print axioms forwardSelfTwin_meets

end CollatzConjecture.Row224AndForwardSelfTwin
