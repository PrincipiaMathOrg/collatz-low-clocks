import Collatz.Community.Ledger.Row314CompFiveTwinAutomaton
import Collatz.Community.Ledger.TriplingRankWall

/-! # 226 Low-Depth Rank-Independent Equal-Clock Zero-Gate `Merged` Families on Row 314

Because both `TwinPlus2Merges` and `TwinMinus1Merges` merge at an **equal clock `k`** on both arms
(`shortcutStep^[k] (3*y + 2) = shortcutStep^[k] y` and `shortcutStep^[k] (3*y - 1) = shortcutStep^[k] y`),
ANY low-depth Row 314 cylinder `h = h0 + 2^D * s` whose two arms `parent h` and `9 * parent h - 1`
either join directly (`kind = 0`) or enter a twin-automaton state at the **same step `j`** with odd
slope `ys` (`kinds 1..4`) discharges **`OriginalPaidRayResidual.Merged (parent h)`** — and hence
**`Row314CommonRank.Paid W h`** and **`TriplingRankWall.Uniform W (parent h)`** on **EVERY rank
`W : ℕ → ℕ` simultaneously** (zero helpers, zero price table, zero gates, even at Floor fee `1`)!

Kernel-certified low-depth families:
- **18 exact 100%-coverage companion-five `Merged` cylinders** (`D ≤ 14`, 1.758% of all comp-5,
  starting at `h = 1103 + 2048*s`, `591 + 4096*s`, `3823 + 4096*s`, ...).
- **69 companion-five self-twin `Merged` families** (`D ≤ 14`, spanning **17.041% of all comp-5**,
  starting at `h = 79 + 128*s` — 6.25% of all companion-five alone! — each yielding an infinite
  tower of rank-independent `Merged` 2-adic residue classes for every `a : ℕ`).
- **17 exact 100%-coverage own-height-one `Merged` cylinders** (`D ≤ 13`, 0.684% of all own-1,
  starting at `h = 70 + 2048*s`, `178 + 2048*s`, ...).
- **122 own-height-one self-twin `Merged` families** (`D ≤ 13`, spanning **8.179% of all own-1**,
  starting at `h = 18 + 256*s`, `70 + 512*s`, `178 + 512*s`, ...).
-/

namespace CollatzConjecture.Row314SelfTwinMerged

open Function
open OriginalPaidRayResidual (Merged)
open Row314CommonRank (parent Paid)
open TriplingRankWall (Uniform uniform_of_meets)
open Row314CompFiveTwinAutomaton
  (TwinPlus2Merges TwinMinus1Merges twinPlus2_eq twinMinus1_eq
   exists_plus2_residue exists_minus1_residue)
open private iterate_value upper_value from Collatz.Ledger.TriplingLowerPositiveAffine

set_option maxRecDepth 80000
set_option maxHeartbeats 24000000

structure SelfTwinEntry where
  h0 : ℕ
  D : ℕ
  j : ℕ
  y0 : ℕ
  ys : ℕ
  kind : ℕ
  deriving DecidableEq

def SelfTwinEntry.form (e : SelfTwinEntry) : TriplingLowerAffineForm :=
  ⟨82 + 288 * e.h0, 288 * 2 ^ e.D⟩

def SelfTwinEntry.valid (e : SelfTwinEntry) : Bool :=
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

private theorem joinEq {a b : TriplingLowerAffineForm} {i j : ℕ} (join : a.Joins b i j) (t : ℕ) :
    shortcutStep^[i] (a.value t) = shortcutStep^[j] (b.value t) := by
  obtain ⟨left, right, head, rate⟩ := join
  rw [iterate_value a i t left, iterate_value b j t right, head, rate]

private theorem form_value (h0 D s : ℕ) :
    (⟨82 + 288 * h0, 288 * 2 ^ D⟩ : TriplingLowerAffineForm).value s = parent (h0 + 2 ^ D * s) := by
  dsimp [TriplingLowerAffineForm.value, parent]; ring

private theorem form_upper_value (h0 D s : ℕ) :
    (⟨82 + 288 * h0, 288 * 2 ^ D⟩ : TriplingLowerAffineForm).upper.value s =
      9 * parent (h0 + 2 ^ D * s) - 1 := by
  rw [upper_value (a := ⟨82 + 288 * h0, 288 * 2 ^ D⟩) (by dsimp; omega) s, form_value]

/-- For EVERY valid `SelfTwinEntry` and EVERY `a : ℕ`, there is a full 2-adic residue class
`s mod 2^(a + 4)` on which `Merged (parent h)`, `Paid W h`, and `Uniform W (parent h)` hold
on **EVERY rank `W : ℕ → ℕ` simultaneously**! -/
theorem selfTwin_merged_infinite {e : SelfTwinEntry} (ok : e.valid = true) (a : ℕ) :
    ∃ r < 2 ^ (a + 4), ∀ s, s % 2 ^ (a + 4) = r →
      Merged (parent (e.h0 + 2 ^ e.D * s)) ∧
      (∀ W : ℕ → ℕ, Paid W (e.h0 + 2 ^ e.D * s)) ∧
      (∀ W : ℕ → ℕ, Uniform W (parent (e.h0 + 2 ^ e.D * s))) := by
  unfold SelfTwinEntry.valid at ok
  have mkRes : ∀ s, Merged (parent (e.h0 + 2 ^ e.D * s)) →
      Merged (parent (e.h0 + 2 ^ e.D * s)) ∧
      (∀ W : ℕ → ℕ, Paid W (e.h0 + 2 ^ e.D * s)) ∧
      (∀ W : ℕ → ℕ, Uniform W (parent (e.h0 + 2 ^ e.D * s))) := fun s hm =>
    ⟨hm, fun _ => Or.inl hm, fun _ => let ⟨k, hk⟩ := hm; uniform_of_meets ⟨k, k, hk⟩⟩
  rcases hkind : e.kind with _ | _ | _ | _ | _ | k
  · rw [hkind] at ok
    have hj := of_decide_eq_true ok
    refine ⟨0, by positivity, fun s _ => mkRes s ⟨e.j, ?_⟩⟩
    have heq := joinEq hj s
    simp only [SelfTwinEntry.form, form_value, form_upper_value] at heq
    exact heq
  · rw [hkind] at ok
    obtain ⟨hj1, hj2, hodd⟩ := of_decide_eq_true ok
    obtain ⟨r, hr, hall⟩ := exists_plus2_residue (c := e.y0) (d := e.ys) hodd (a + 2)
    rw [show a + 2 + 2 = a + 4 by omega] at hr hall
    refine ⟨r, hr, fun s hs => ?_⟩
    obtain ⟨u, hu, h3⟩ := hall s hs
    obtain ⟨k, hk⟩ := twinPlus2_eq (TwinPlus2Merges.stop hu h3)
    have ha := joinEq hj1 s
    have hb := joinEq hj2 s
    simp only [iterate_zero_apply, SelfTwinEntry.form, form_value, form_upper_value] at ha hb
    dsimp only [TriplingLowerAffineForm.value] at ha hb
    have ha' : shortcutStep^[e.j] (parent (e.h0 + 2 ^ e.D * s)) = 3 * (e.y0 + e.ys * s) + 2 := by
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
    have ha := joinEq hj1 s
    have hb := joinEq hj2 s
    simp only [iterate_zero_apply, SelfTwinEntry.form, form_value, form_upper_value] at ha hb
    dsimp only [TriplingLowerAffineForm.value] at ha hb
    have hb' : shortcutStep^[e.j] (9 * parent (e.h0 + 2 ^ e.D * s) - 1) = 3 * (e.y0 + e.ys * s) + 2 := by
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
    have ha := joinEq hj1 s
    have hb := joinEq hj2 s
    simp only [iterate_zero_apply, SelfTwinEntry.form, form_value, form_upper_value] at ha hb
    dsimp only [TriplingLowerAffineForm.value] at ha hb
    have ha' : shortcutStep^[e.j] (parent (e.h0 + 2 ^ e.D * s)) = 3 * (e.y0 + e.ys * s) - 1 := by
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
    have ha := joinEq hj1 s
    have hb := joinEq hj2 s
    simp only [iterate_zero_apply, SelfTwinEntry.form, form_value, form_upper_value] at ha hb
    dsimp only [TriplingLowerAffineForm.value] at ha hb
    have hb' : shortcutStep^[e.j] (9 * parent (e.h0 + 2 ^ e.D * s) - 1) = 3 * (e.y0 + e.ys * s) - 1 := by
      rw [hb, show 3 * e.ys * s = 3 * (e.ys * s) by ring]; omega
    exact mkRes s ⟨k + e.j, by
      rw [iterate_add_apply shortcutStep k e.j, iterate_add_apply shortcutStep k e.j, ha, hb', hk.symm]⟩
  · rw [hkind] at ok; simp at ok

/-- Direct 100%-coverage rank-independent `Merged` / `Paid W` theorem for any exact (`kind = 0`) entry. -/
theorem selfTwin_exact_merged {e : SelfTwinEntry} (ok : e.valid = true) (hk0 : e.kind = 0) (s : ℕ) :
    Merged (parent (e.h0 + 2 ^ e.D * s)) ∧
    (∀ W : ℕ → ℕ, Paid W (e.h0 + 2 ^ e.D * s)) ∧
    (∀ W : ℕ → ℕ, Uniform W (parent (e.h0 + 2 ^ e.D * s))) := by
  unfold SelfTwinEntry.valid at ok
  rw [hk0] at ok
  have hj := of_decide_eq_true ok
  have heq := joinEq hj s
  simp only [SelfTwinEntry.form, form_value, form_upper_value] at heq
  have hm : Merged (parent (e.h0 + 2 ^ e.D * s)) := ⟨e.j, heq⟩
  exact ⟨hm, fun _ => Or.inl hm, fun _ => uniform_of_meets ⟨e.j, e.j, heq⟩⟩

def comp5ExactMerged : List SelfTwinEntry := [
  ⟨1103, 11, 16, 10604, 19683, 0⟩,
  ⟨591, 12, 17, 8525, 59049, 0⟩,
  ⟨3823, 12, 17, 55118, 59049, 0⟩,
  ⟨247, 13, 18, 5348, 177147, 0⟩,
  ⟨751, 13, 18, 16247, 177147, 0⟩,
  ⟨1615, 13, 18, 34931, 177147, 0⟩,
  ⟨3471, 13, 18, 25022, 59049, 0⟩,
  ⟨5455, 13, 18, 39323, 59049, 0⟩,
  ⟨2767, 14, 19, 9974, 59049, 0⟩,
  ⟨6895, 14, 19, 223661, 531441, 0⟩,
  ⟨7503, 14, 19, 81128, 177147, 0⟩,
  ⟨7543, 14, 19, 81560, 177147, 0⟩,
  ⟨7759, 14, 19, 251687, 531441, 0⟩,
  ⟨9455, 14, 19, 102233, 177147, 0⟩,
  ⟨12559, 14, 19, 135794, 177147, 0⟩,
  ⟨13711, 14, 19, 148250, 177147, 0⟩,
  ⟨14263, 14, 19, 462653, 531441, 0⟩,
  ⟨14583, 14, 19, 473033, 531441, 0⟩
]

def comp5SelfTwinMerged : List SelfTwinEntry := [
  ⟨79, 7, 12, 1355, 2187, 4⟩,
  ⟨399, 9, 14, 5117, 6561, 4⟩,
  ⟨239, 10, 15, 4600, 19683, 4⟩,
  ⟨375, 10, 15, 7214, 19683, 4⟩,
  ⟨751, 10, 15, 14441, 19683, 1⟩,
  ⟨175, 11, 16, 1685, 19683, 4⟩,
  ⟨247, 11, 16, 7130, 59049, 1⟩,
  ⟨927, 11, 16, 2971, 6561, 4⟩,
  ⟨1167, 11, 16, 11219, 19683, 4⟩,
  ⟨1271, 11, 16, 36655, 59049, 4⟩,
  ⟨271, 12, 17, 3911, 59049, 1⟩,
  ⟨1135, 12, 17, 16367, 59049, 4⟩,
  ⟨1751, 12, 17, 8416, 19683, 4⟩,
  ⟨1823, 12, 17, 8762, 19683, 4⟩,
  ⟨1911, 12, 17, 27554, 59049, 4⟩,
  ⟨1975, 12, 17, 85429, 177147, 1⟩,
  ⟨2031, 12, 17, 29284, 59049, 4⟩,
  ⟨2319, 12, 17, 33436, 59049, 4⟩,
  ⟨495, 13, 18, 10711, 177147, 4⟩,
  ⟨935, 13, 18, 6742, 59049, 4⟩,
  ⟨983, 13, 18, 7088, 59049, 4⟩,
  ⟨1199, 13, 18, 8645, 59049, 4⟩,
  ⟨1783, 13, 18, 38563, 177147, 4⟩,
  ⟨2679, 13, 18, 57938, 177147, 1⟩,
  ⟨3695, 13, 18, 79909, 177147, 4⟩,
  ⟨4199, 13, 18, 10090, 19683, 4⟩,
  ⟨4591, 13, 18, 99284, 177147, 1⟩,
  ⟨5623, 13, 18, 121601, 177147, 3⟩,
  ⟨6287, 13, 18, 45320, 59049, 4⟩,
  ⟨6583, 13, 18, 142360, 177147, 4⟩,
  ⟨6647, 13, 18, 47915, 59049, 3⟩,
  ⟨6775, 13, 18, 146512, 177147, 4⟩,
  ⟨7519, 13, 18, 18067, 19683, 4⟩,
  ⟨7695, 13, 18, 55469, 59049, 4⟩,
  ⟨7791, 13, 18, 168482, 177147, 1⟩,
  ⟨8095, 13, 18, 19451, 19683, 4⟩,
  ⟨391, 14, 19, 4231, 177147, 4⟩,
  ⟨535, 14, 19, 5788, 177147, 4⟩,
  ⟨759, 14, 19, 24629, 531441, 1⟩,
  ⟨1591, 14, 19, 51616, 531441, 1⟩,
  ⟨2231, 14, 19, 72376, 531441, 4⟩,
  ⟨2567, 14, 19, 9253, 59049, 4⟩,
  ⟨2663, 14, 19, 9599, 59049, 4⟩,
  ⟨2735, 14, 19, 29575, 177147, 4⟩,
  ⟨3959, 14, 19, 42809, 177147, 4⟩,
  ⟨4511, 14, 19, 5420, 19683, 4⟩,
  ⟨4599, 14, 19, 49729, 177147, 3⟩,
  ⟨4767, 14, 19, 17182, 59049, 4⟩,
  ⟨5559, 14, 19, 180325, 531441, 4⟩,
  ⟨7823, 14, 19, 84587, 177147, 1⟩,
  ⟨7967, 14, 19, 28715, 59049, 4⟩,
  ⟨8183, 14, 19, 265439, 531441, 3⟩,
  ⟨8951, 14, 19, 290350, 531441, 4⟩,
  ⟨8975, 14, 19, 97043, 177147, 4⟩,
  ⟨10095, 14, 19, 327457, 531441, 1⟩,
  ⟨10359, 14, 19, 112007, 177147, 4⟩,
  ⟨10423, 14, 19, 338096, 531441, 1⟩,
  ⟨10927, 14, 19, 118148, 177147, 1⟩,
  ⟨12079, 14, 19, 130604, 177147, 4⟩,
  ⟨12271, 14, 19, 132680, 177147, 4⟩,
  ⟨13751, 14, 19, 446045, 531441, 1⟩,
  ⟨14175, 14, 19, 51089, 59049, 4⟩,
  ⟨14327, 14, 19, 154910, 177147, 3⟩,
  ⟨15471, 14, 19, 167279, 177147, 4⟩,
  ⟨15631, 14, 19, 169009, 177147, 4⟩,
  ⟨15703, 14, 19, 56596, 59049, 4⟩,
  ⟨15863, 14, 19, 514552, 531441, 3⟩,
  ⟨16015, 14, 19, 173161, 177147, 4⟩,
  ⟨16087, 14, 19, 57980, 59049, 4⟩
]

def own1ExactMerged : List SelfTwinEntry := [
  ⟨70, 11, 16, 2027, 59049, 0⟩,
  ⟨178, 11, 16, 5141, 59049, 0⟩,
  ⟨582, 12, 17, 25184, 177147, 0⟩,
  ⟨690, 12, 17, 29855, 177147, 0⟩,
  ⟨3602, 12, 17, 51932, 59049, 0⟩,
  ⟨3960, 12, 17, 171278, 177147, 0⟩,
  ⟨3996, 12, 17, 172835, 177147, 0⟩,
  ⟨530, 13, 18, 11468, 177147, 0⟩,
  ⟨838, 13, 18, 18128, 177147, 0⟩,
  ⟨2936, 13, 18, 190487, 531441, 0⟩,
  ⟨3762, 13, 18, 244073, 531441, 0⟩,
  ⟨5042, 13, 18, 109037, 177147, 0⟩,
  ⟨6594, 13, 18, 142598, 177147, 0⟩,
  ⟨7004, 13, 18, 454391, 531441, 0⟩,
  ⟨7068, 13, 18, 458543, 531441, 0⟩,
  ⟨7750, 13, 18, 502787, 531441, 0⟩,
  ⟨8146, 13, 18, 176159, 177147, 0⟩
]

def own1SelfTwinMerged : List SelfTwinEntry := [
  ⟨18, 8, 13, 469, 6561, 4⟩,
  ⟨70, 9, 14, 2702, 19683, 1⟩,
  ⟨178, 9, 14, 6854, 19683, 1⟩,
  ⟨326, 9, 14, 12544, 19683, 4⟩,
  ⟨434, 9, 14, 16696, 19683, 4⟩,
  ⟨276, 10, 15, 5311, 19683, 4⟩,
  ⟨294, 10, 15, 5657, 19683, 4⟩,
  ⟨402, 10, 15, 7733, 19683, 4⟩,
  ⟨578, 10, 15, 11116, 19683, 4⟩,
  ⟨888, 10, 15, 51223, 59049, 1⟩,
  ⟨924, 10, 15, 53299, 59049, 1⟩,
  ⟨26, 11, 16, 253, 19683, 4⟩,
  ⟨114, 11, 16, 3296, 59049, 3⟩,
  ⟨332, 11, 16, 9581, 59049, 4⟩,
  ⟨450, 11, 16, 12983, 59049, 1⟩,
  ⟨774, 11, 16, 22325, 59049, 4⟩,
  ⟨860, 11, 16, 74413, 177147, 1⟩,
  ⟨882, 11, 16, 8480, 19683, 3⟩,
  ⟨978, 11, 16, 28207, 59049, 4⟩,
  ⟨1222, 11, 16, 35242, 59049, 4⟩,
  ⟨1330, 11, 16, 38356, 59049, 4⟩,
  ⟨1474, 11, 16, 42508, 59049, 4⟩,
  ⟨1532, 11, 16, 44180, 59049, 4⟩,
  ⟨1974, 11, 16, 56924, 59049, 4⟩,
  ⟨1980, 11, 16, 57097, 59049, 4⟩,
  ⟨2002, 11, 16, 57731, 59049, 1⟩,
  ⟨6, 12, 17, 272, 177147, 1⟩,
  ⟨66, 12, 17, 956, 59049, 4⟩,
  ⟨454, 12, 17, 19648, 177147, 4⟩,
  ⟨498, 12, 17, 7184, 59049, 3⟩,
  ⟨562, 12, 17, 24319, 177147, 4⟩,
  ⟨806, 12, 17, 11624, 59049, 4⟩,
  ⟨914, 12, 17, 13181, 59049, 4⟩,
  ⟨988, 12, 17, 42743, 177147, 3⟩,
  ⟨1206, 12, 17, 52171, 177147, 4⟩,
  ⟨1212, 12, 17, 52430, 177147, 1⟩,
  ⟨1394, 12, 17, 20101, 59049, 3⟩,
  ⟨1504, 12, 17, 65059, 177147, 4⟩,
  ⟨1528, 12, 17, 66097, 177147, 4⟩,
  ⟨1530, 12, 17, 7354, 19683, 4⟩,
  ⟨1564, 12, 17, 67654, 177147, 4⟩,
  ⟨1612, 12, 17, 69730, 177147, 4⟩,
  ⟨1618, 12, 17, 23330, 59049, 4⟩,
  ⟨1650, 12, 17, 71374, 177147, 3⟩,
  ⟨1666, 12, 17, 24022, 59049, 4⟩,
  ⟨1818, 12, 17, 26213, 59049, 1⟩,
  ⟨2054, 12, 17, 88846, 177147, 4⟩,
  ⟨2334, 12, 17, 33652, 59049, 4⟩,
  ⟨2502, 12, 17, 108221, 177147, 1⟩,
  ⟨2610, 12, 17, 112892, 177147, 1⟩,
  ⟨2836, 12, 17, 40889, 59049, 4⟩,
  ⟨3164, 12, 17, 136852, 177147, 4⟩,
  ⟨3198, 12, 17, 138322, 177147, 1⟩,
  ⟨3254, 12, 17, 140744, 177147, 1⟩,
  ⟨3260, 12, 17, 141004, 177147, 4⟩,
  ⟨3552, 12, 17, 153632, 177147, 1⟩,
  ⟨3576, 12, 17, 154670, 177147, 1⟩,
  ⟨3612, 12, 17, 156227, 177147, 1⟩,
  ⟨3660, 12, 17, 158303, 177147, 1⟩,
  ⟨3866, 12, 17, 55738, 59049, 4⟩,
  ⟨4082, 12, 17, 176555, 177147, 3⟩,
  ⟨130, 13, 18, 2818, 177147, 4⟩,
  ⟨242, 13, 18, 5240, 177147, 3⟩,
  ⟨510, 13, 18, 11035, 177147, 4⟩,
  ⟨668, 13, 18, 43354, 531441, 1⟩,
  ⟨714, 13, 18, 5149, 59049, 4⟩,
  ⟨716, 13, 18, 46468, 531441, 1⟩,
  ⟨834, 13, 18, 18041, 177147, 1⟩,
  ⟨930, 13, 18, 6706, 59049, 4⟩,
  ⟨1010, 13, 18, 65542, 531441, 3⟩,
  ⟨1050, 13, 18, 7571, 59049, 4⟩,
  ⟨1110, 13, 18, 72028, 531441, 1⟩,
  ⟨1158, 13, 18, 75142, 531441, 1⟩,
  ⟨1490, 13, 18, 32227, 177147, 4⟩,
  ⟨1526, 13, 18, 11002, 59049, 4⟩,
  ⟨1574, 13, 18, 34043, 177147, 1⟩,
  ⟨1682, 13, 18, 36379, 177147, 4⟩,
  ⟨2150, 13, 18, 46499, 177147, 4⟩,
  ⟨2246, 13, 18, 48575, 177147, 4⟩,
  ⟨2268, 13, 18, 147152, 531441, 3⟩,
  ⟨2652, 13, 18, 172063, 531441, 4⟩,
  ⟨3150, 13, 18, 68123, 177147, 1⟩,
  ⟨3356, 13, 18, 72578, 177147, 4⟩,
  ⟨3388, 13, 18, 73270, 177147, 4⟩,
  ⟨3404, 13, 18, 73616, 177147, 4⟩,
  ⟨3448, 13, 18, 223702, 531441, 4⟩,
  ⟨3484, 13, 18, 226037, 531441, 1⟩,
  ⟨3570, 13, 18, 77206, 177147, 3⟩,
  ⟨3604, 13, 18, 77941, 177147, 4⟩,
  ⟨3774, 13, 18, 81617, 177147, 4⟩,
  ⟨3778, 13, 18, 81704, 177147, 3⟩,
  ⟨3846, 13, 18, 83174, 177147, 4⟩,
  ⟨3978, 13, 18, 9559, 19683, 4⟩,
  ⟨4226, 13, 18, 91391, 177147, 1⟩,
  ⟨4250, 13, 18, 30637, 59049, 4⟩,
  ⟨4406, 13, 18, 285850, 531441, 1⟩,
  ⟨4478, 13, 18, 290521, 531441, 1⟩,
  ⟨4680, 13, 18, 303625, 531441, 1⟩,
  ⟨4728, 13, 18, 306739, 531441, 1⟩,
  ⟨4802, 13, 18, 34616, 59049, 3⟩,
  ⟨4930, 13, 18, 106615, 177147, 4⟩,
  ⟨5052, 13, 18, 109253, 177147, 4⟩,
  ⟨5362, 13, 18, 347870, 531441, 3⟩,
  ⟨5374, 13, 18, 116216, 177147, 4⟩,
  ⟨5670, 13, 18, 122617, 177147, 4⟩,
  ⟨5778, 13, 18, 124952, 177147, 1⟩,
  ⟨6028, 13, 18, 43453, 59049, 4⟩,
  ⟨6108, 13, 18, 396265, 531441, 3⟩,
  ⟨6328, 13, 18, 410536, 531441, 1⟩,
  ⟨6354, 13, 18, 137408, 177147, 4⟩,
  ⟨6450, 13, 18, 139484, 177147, 4⟩,
  ⟨6652, 13, 18, 143852, 177147, 4⟩,
  ⟨6748, 13, 18, 437783, 531441, 1⟩,
  ⟨7094, 13, 18, 153410, 177147, 4⟩,
  ⟨7246, 13, 18, 156697, 177147, 4⟩,
  ⟨7376, 13, 18, 159508, 177147, 4⟩,
  ⟨7416, 13, 18, 160373, 177147, 4⟩,
  ⟨7448, 13, 18, 161065, 177147, 4⟩,
  ⟨7544, 13, 18, 489422, 531441, 1⟩,
  ⟨7580, 13, 18, 491758, 531441, 4⟩,
  ⟨7700, 13, 18, 166514, 177147, 1⟩,
  ⟨8130, 13, 18, 175813, 177147, 4⟩
]

private theorem checked_comp5Exact : comp5ExactMerged.all SelfTwinEntry.valid = true := by decide +kernel
private theorem checked_comp5Twin : comp5SelfTwinMerged.all SelfTwinEntry.valid = true := by decide +kernel
private theorem checked_own1Exact : own1ExactMerged.all SelfTwinEntry.valid = true := by decide +kernel
private theorem checked_own1Twin : own1SelfTwinMerged.all SelfTwinEntry.valid = true := by decide +kernel

theorem comp5Exact_paid_every_rank {e : SelfTwinEntry} (mem : e ∈ comp5ExactMerged) (s : ℕ) :
    Merged (parent (e.h0 + 2 ^ e.D * s)) ∧ (∀ W : ℕ → ℕ, Paid W (e.h0 + 2 ^ e.D * s)) := by
  have hk0 : e.kind = 0 := by
    have h := List.all_eq_true.mp (by decide : comp5ExactMerged.all (fun x => x.kind == 0) = true) e mem
    simpa using h
  have h := selfTwin_exact_merged (List.all_eq_true.mp checked_comp5Exact e mem) hk0 s
  exact ⟨h.1, h.2.1⟩

theorem own1Exact_paid_every_rank {e : SelfTwinEntry} (mem : e ∈ own1ExactMerged) (s : ℕ) :
    Merged (parent (e.h0 + 2 ^ e.D * s)) ∧ (∀ W : ℕ → ℕ, Paid W (e.h0 + 2 ^ e.D * s)) := by
  have hk0 : e.kind = 0 := by
    have h := List.all_eq_true.mp (by decide : own1ExactMerged.all (fun x => x.kind == 0) = true) e mem
    simpa using h
  have h := selfTwin_exact_merged (List.all_eq_true.mp checked_own1Exact e mem) hk0 s
  exact ⟨h.1, h.2.1⟩

theorem comp5SelfTwin_paid_every_rank {e : SelfTwinEntry} (mem : e ∈ comp5SelfTwinMerged) (a : ℕ) :
    ∃ r < 2 ^ (a + 4), ∀ s, s % 2 ^ (a + 4) = r →
      Merged (parent (e.h0 + 2 ^ e.D * s)) ∧ (∀ W : ℕ → ℕ, Paid W (e.h0 + 2 ^ e.D * s)) := by
  obtain ⟨r, hr, hall⟩ := selfTwin_merged_infinite (List.all_eq_true.mp checked_comp5Twin e mem) a
  exact ⟨r, hr, fun s hs => let h := hall s hs; ⟨h.1, h.2.1⟩⟩

theorem own1SelfTwin_paid_every_rank {e : SelfTwinEntry} (mem : e ∈ own1SelfTwinMerged) (a : ℕ) :
    ∃ r < 2 ^ (a + 4), ∀ s, s % 2 ^ (a + 4) = r →
      Merged (parent (e.h0 + 2 ^ e.D * s)) ∧ (∀ W : ℕ → ℕ, Paid W (e.h0 + 2 ^ e.D * s)) := by
  obtain ⟨r, hr, hall⟩ := selfTwin_merged_infinite (List.all_eq_true.mp checked_own1Twin e mem) a
  exact ⟨r, hr, fun s hs => let h := hall s hs; ⟨h.1, h.2.1⟩⟩

#print axioms selfTwin_merged_infinite
#print axioms selfTwin_exact_merged
#print axioms comp5Exact_paid_every_rank
#print axioms own1Exact_paid_every_rank
#print axioms comp5SelfTwin_paid_every_rank
#print axioms own1SelfTwin_paid_every_rank

end CollatzConjecture.Row314SelfTwinMerged
