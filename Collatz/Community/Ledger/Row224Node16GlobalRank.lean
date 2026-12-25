import Collatz.Community.Ledger.Row224HeightThreeMerged
import Collatz.Community.Ledger.Row314CycleRepair1234

/-!
# Global single-rank elimination of Node 16 (`3700 + 1990656 * j`) on `ThreeLevelFunctionRank`

Resolves the global numeric-weight question left open in `n-e1d91dfd0a` and `n-2b0195f241`
(`Row314CycleRepair1234`): replaces the `EEven` leaf on `cycleB j = 1234 + 663552 * j` by
`Row314CycleRepair1234.leaf` (all helpers in row 224 height 4), re-hosts the exact 11-progression
affine closure of Node 16 (`Row224HeightThreePageA`, `u = 16 * j`) at levels 3 and 4, places
`cycleC j = 3700 + 1990656 * j` at level 5, and shifts all remaining nonzero levels of
`Row314Closed` up by `+5` (`top = 10`).

Every prior payment of `Row314Closed`, `Row314LevelRemainder` (including `4^11 ∣ 3b - 278`),
`Row224InsertedLevels` (re-validated against `CycleC`-excluding menus), and
`Row224HeightThreeMerged` (all 154 gate-free leaves) is preserved at the single numeric weight
`weight = ThreeLevelFunctionRank.W levels budget` (`budget = 2^34`), while `3700 + 1990656 * j`
(density `1/3456` of row 224 height 3, disjoint from all 154 `mergedLeaves`, including `3700`
itself) is strictly removed from `Rest`.
-/

namespace CollatzConjecture.Row224Node16GlobalRank

open TriplingNineStackedThree
open ThreeLowPairRank (Q)
open ThreeCompanionSevenRank (Cheap7)
open ThreeHeightSixGateCertificates (Form Gate value Safe safe_at Height6)
open ThreeFourLevelRank (Open budget)
open ThreeLevelFunctionRank (Levels W)
open MenuGateCertificates (Cls Leaf Other Buy mine_at)
open Row314Row224RankCycleObstruction (cycleB cycleC)
open private invariant raised from Collatz.Community.Ledger.Row224InsertedLevels
open private old_floor from Collatz.Community.Ledger.ThreeLevelFunctionRank

set_option maxRecDepth 80000
set_option maxHeartbeats 24000000

/-- Layer-1 progressions (level 3): `cycleB` (`1234 + 663552*j`) plus the eight other
    depth-1/depth-2 internal closure progressions whose helpers all lie at level ≤ 2. -/
def Layer1 (b : ℕ) : Prop :=
  b % 663552 = 1234 ∨
  b % 679477248 = 1263538 ∨
  b % 38654705664 = 71848882 ∨
  b % 2473901162496 = 4598328754 ∨
  b % 16698832846848 = 31038719410 ∨
  b % 231928233984 = 431093170 ∨
  b % 169075682574336 = 314408778004 ∨
  b % 15850845241344 = 29475821332 ∨
  b % 557256278016 = 1036246258

instance (b : ℕ) : Decidable (Layer1 b) := by unfold Layer1; infer_instance

/-- Layer-2 progressions (level 4): the two Node-16 helpers (`e2`, `e3`) whose leaves
    call Layer-1 helpers (`h6a`, `h6b`, `j2a`) in addition to level-≤-2 row-224 exits. -/
def Layer2 (b : ℕ) : Prop :=
  b % 5435817984 = 10108306 ∨
  b % 1811939328 = 3369394

instance (b : ℕ) : Decidable (Layer2 b) := by unfold Layer2; infer_instance

/-- The repaired Node-16 progression `cycleC j = 3700 + 1990656 * j` (level 5). -/
def CycleC (b : ℕ) : Prop := b % 1990656 = 3700

instance (b : ℕ) : Decidable (CycleC b) := by unfold CycleC; infer_instance

/-- Row-224 height-3 menu excluding `CycleC`. -/
def menu3' : List Cls := [⟨576, 244, 1990656, 3700⟩]

/-- Row-224 heights 3 and 4 excluding `CycleC`. -/
def menu34' : List Cls := [⟨576, 244, 1990656, 3700⟩, ⟨1152, 1108, 1152, 1109⟩]

/-- Row-224 heights 3, 4, 5, 7 excluding `CycleC` (all sit at level ≤ 2). -/
def menuL1 : List Cls := [
  ⟨576, 244, 1990656, 3700⟩,
  ⟨1152, 1108, 1152, 1109⟩,
  ⟨2304, 1684, 2304, 1685⟩,
  ⟨9216, 532, 9216, 533⟩]

/-- Menu for Layer-2 leaves: `menuL1` plus the three Layer-1 targets `h6a`, `h6b`, `j2a`. -/
def menuL2 : List Cls := menuL1 ++ [
  ⟨169075682574336, 314408778004, 2, 3⟩,
  ⟨15850845241344, 29475821332, 2, 3⟩,
  ⟨557256278016, 1036246258, 2, 3⟩]

/-- Menu for Node 16 on `CycleC`: the eight Node-16 helper progressions (`e0..e7`). -/
def menuC : List Cls := [
  ⟨663552, 1234, 2, 3⟩,
  ⟨679477248, 1263538, 2, 3⟩,
  ⟨5435817984, 10108306, 2, 3⟩,
  ⟨1811939328, 3369394, 2, 3⟩,
  ⟨38654705664, 71848882, 2, 3⟩,
  ⟨2473901162496, 4598328754, 2, 3⟩,
  ⟨16698832846848, 31038719410, 2, 3⟩,
  ⟨231928233984, 431093170, 2, 3⟩]

/-- Rebased leaf `e1` (from `Row314ThreeClassBooks.I3.l0`) for `1263538 + 679477248 * j`. -/
def leaf_e1 : Leaf := ⟨1263538, 679477248, 0, 1, 12, [
    ⟨⟨121299796, 65229815808⟩, 17, false⟩,
    ⟨⟨3881593396, 2087354105856⟩, 22, false⟩,
    ⟨⟨39301133140, 21134460321792⟩, 19, true⟩]⟩

/-- Rebased leaf `e4` (from `Row314ThreeClassBooks.I3.l8`) for `71848882 + 38654705664 * j`. -/
def leaf_e4 : Leaf := ⟨71848882, 38654705664, 0, 1, 14, [
    ⟨⟨6897492820, 3710851743744⟩, 19, false⟩,
    ⟨⟨220719770164, 118747255799808⟩, 24, false⟩,
    ⟨⟨2234787672916, 1202315964973056⟩, 21, true⟩,
    ⟨⟨5173119604, 2783138807808⟩, 17, false⟩,
    ⟨⟨11048449780, 5944066965504⟩, 7, true⟩,
    ⟨⟨4364819668, 2348273369088⟩, 12, true⟩]⟩

/-- Rebased leaf `e5` (from `Row314ThreeClassBooks.I3.l3`) for `4598328754 + 2473901162496 * j`. -/
def leaf_e5 : Leaf := ⟨4598328754, 2473901162496, 0, 1, 13, [
    ⟨⟨2586559924, 1391569403904⟩, 9, false⟩,
    ⟨⟨1177172160724, 633318697598976⟩, 21, false⟩,
    ⟨⟨2979717031828, 1603087953297408⟩, 16, false⟩,
    ⟨⟨28252131857236, 15199648742375424⟩, 24, true⟩,
    ⟨⟨3352181660884, 1803473947459584⟩, 13, false⟩,
    ⟨⟨127134593360884, 68398419340689408⟩, 23, true⟩,
    ⟨⟨2648637361684, 1424967069597696⟩, 19, true⟩,
    ⟨⟨10594549446868, 5699868278390784⟩, 21, true⟩]⟩

/-- Rebased leaf `e6` (from `Row314ThreeClassBooks.I3.l22`) for `31038719410 + 16698832846848 * j`. -/
def leaf_e6 : Leaf := ⟨31038719410, 16698832846848, 0, 1, 15, [
    ⟨⟨17459279668, 9393093476352⟩, 11, false⟩,
    ⟨⟨7945912168660, 4274901208793088⟩, 23, false⟩,
    ⟨⟨286052838072436, 153896443516551168⟩, 25, true⟩,
    ⟨⟨1716317028435412, 923378661099307008⟩, 26, true⟩,
    ⟨⟨15891824337364, 8549802417586176⟩, 24, true⟩]⟩

/-- Rebased leaf `e7` (from `Row314ThreeClassBooks.I3.l28`) for `431093170 + 231928233984 * j`. -/
def leaf_e7 : Leaf := ⟨431093170, 231928233984, 0, 1, 16, [
    ⟨⟨82769890132, 44530220924928⟩, 22, false⟩,
    ⟨⟨3972954724660, 2137450604396544⟩, 26, false⟩,
    ⟨⟨372464505460, 200385994162176⟩, 21, true⟩]⟩

/-- Rebased leaf `h6a` (from `Row224HeightSixOwnRow.h6_20`) for `314408778004 + 169075682574336 * j`. -/
def leaf_h6a : Leaf := ⟨314408778004, 169075682574336, 0, 1, 15, [
    ⟨⟨58951645876, 31701690482688⟩, 11, false⟩,
    ⟨⟨33956148024532, 18260173718028288⟩, 17, false⟩,
    ⟨⟨160977294338356, 86566749478060032⟩, 24, true⟩]⟩

/-- Rebased leaf `h6b` (from `Row224HeightSixOwnRow.h6_82`) for `29475821332 + 15850845241344 * j`. -/
def leaf_h6b : Leaf := ⟨29475821332, 15850845241344, 0, 1, 17, [
    ⟨⟨5526716500, 2972033482752⟩, 13, false⟩,
    ⟨⟨10198346331988, 5484237660094464⟩, 8, false⟩,
    ⟨⟨1547126910215668, 831979165027663872⟩, 20, true⟩,
    ⟨⟨724397785121620, 389550372651270144⟩, 30, true⟩]⟩

/-- Rebased leaf `j2a` (from `Row314OwnRowBooks.J2.l6`) for `1036246258 + 557256278016 * j`. -/
def leaf_j2a : Leaf := ⟨1036246258, 557256278016, 0, 1, 13, [
    ⟨⟨3183348512980, 1711891286065152⟩, 23, false⟩,
    ⟨⟨397918564084, 213986410758144⟩, 20, false⟩,
    ⟨⟨1790633538388, 962938848411648⟩, 19, true⟩,
    ⟨⟨1967248756, 1057916215296⟩, 6, false⟩]⟩

/-- Rebased leaf `e2` (from `Row314OwnRowBooks.EOdd.l6`) for `10108306 + 5435817984 * j`. -/
def leaf_e2 : Leaf := ⟨10108306, 5435817984, 0, 1, 13, [
    ⟨⟨1293863284, 695784701952⟩, 20, false⟩,
    ⟨⟨314408778004, 169075682574336⟩, 20, false⟩,
    ⟨⟨93158156404, 50096498540544⟩, 23, true⟩,
    ⟨⟨10350905716, 5566277615616⟩, 23, false⟩,
    ⟨⟨46579075732, 25048249270272⟩, 22, true⟩,
    ⟨⟨331228983124, 178120883699712⟩, 28, true⟩,
    ⟨⟨29475821332, 15850845241344⟩, 15, false⟩,
    ⟨⟨62105434228, 33397665693696⟩, 24, true⟩,
    ⟨⟨3881589652, 2087354105856⟩, 20, true⟩,
    ⟨⟨10350905428, 5566277615616⟩, 23, false⟩,
    ⟨⟨419211669844, 225434243432448⟩, 22, true⟩]⟩

/-- Rebased leaf `e3` (from `Row314ThreeClassBooks.I3.l17`) for `3369394 + 1811939328 * j`. -/
def leaf_e3 : Leaf := ⟨3369394, 1811939328, 0, 1, 14, [
    ⟨⟨1895284, 1019215872⟩, 10, false⟩,
    ⟨⟨862564564, 463856467968⟩, 22, false⟩,
    ⟨⟨31052324980, 16698832846848⟩, 24, true⟩,
    ⟨⟨1036246258, 557256278016⟩, 8, false⟩,
    ⟨⟨41403099988, 22265110462464⟩, 26, true⟩,
    ⟨⟨7763081428, 4174708211712⟩, 22, true⟩]⟩

/-- Node 16 of `Row224HeightThreePageA` rebased to `u = 16 * j` (`3700 + 1990656 * j`). -/
def node16Leaf : Leaf := ⟨244, 576, 6, 3456, 9, [
    ⟨⟨1234, 663552⟩, 9, false⟩,
    ⟨⟨1263538, 679477248⟩, 19, false⟩,
    ⟨⟨10108306, 5435817984⟩, 22, false⟩,
    ⟨⟨3369394, 1811939328⟩, 22, false⟩,
    ⟨⟨71848882, 38654705664⟩, 28, false⟩,
    ⟨⟨4598328754, 2473901162496⟩, 34, true⟩,
    ⟨⟨31038719410, 16698832846848⟩, 32, false⟩,
    ⟨⟨431093170, 231928233984⟩, 29, true⟩]⟩

theorem inserted_valid :
    Row224InsertedLevels.four.Valid menu3' ∧
    Row224InsertedLevels.five.Valid menu34' ∧
    Row224InsertedLevels.seven.Valid menu34' := by
  decide +kernel

theorem valid_e1 : leaf_e1.Valid menuL1 := by decide +kernel
theorem valid_e4 : leaf_e4.Valid menuL1 := by decide +kernel
theorem valid_e5 : leaf_e5.Valid menuL1 := by decide +kernel
theorem valid_e6 : leaf_e6.Valid menuL1 := by decide +kernel
theorem valid_e7 : leaf_e7.Valid menuL1 := by decide +kernel
theorem valid_h6a : leaf_h6a.Valid menuL1 := by decide +kernel
theorem valid_h6b : leaf_h6b.Valid menuL1 := by decide +kernel
theorem valid_j2a : leaf_j2a.Valid menuL1 := by decide +kernel

theorem valid_e2 : leaf_e2.Valid menuL2 := by decide +kernel
theorem valid_e3 : leaf_e3.Valid menuL2 := by decide +kernel

theorem valid_node16 : node16Leaf.Valid menuC := by decide +kernel

/-- Every progression in `Layer1 ∪ Layer2 ∪ CycleC` is `Safe`, hence `Cheap7 ∧ ¬Height6`. -/
private def specialForms : List Form := [
  ⟨1234, 663552⟩,
  ⟨1263538, 679477248⟩,
  ⟨71848882, 38654705664⟩,
  ⟨4598328754, 2473901162496⟩,
  ⟨31038719410, 16698832846848⟩,
  ⟨431093170, 231928233984⟩,
  ⟨314408778004, 169075682574336⟩,
  ⟨29475821332, 15850845241344⟩,
  ⟨1036246258, 557256278016⟩,
  ⟨10108306, 5435817984⟩,
  ⟨3369394, 1811939328⟩,
  ⟨3700, 1990656⟩]

private theorem specialForms_safe : ∀ f ∈ specialForms, Safe f := by
  have h : specialForms.all (fun f => decide (Safe f)) = true := by decide +kernel
  intro f hf; exact of_decide_eq_true (List.all_eq_true.mp h f hf)

private theorem safe_of_mod {A B b : ℕ} (hf : ⟨A, B⟩ ∈ specialForms)
    (hmod : b % B = A) : Cheap7 b ∧ ¬Height6 b := by
  have hb : value ⟨A, B⟩ (b / B) = b := by
    unfold value; dsimp only; rw [← hmod, Nat.mod_add_div]
  have hs := safe_at (specialForms_safe ⟨A, B⟩ hf) (b / B)
  rw [hb] at hs
  exact ⟨hs.1, hs.2.1⟩

private theorem special_cheap {b : ℕ} (h : Layer1 b ∨ Layer2 b ∨ CycleC b) :
    Cheap7 b ∧ ¬Height6 b := by
  rcases h with h1 | h2 | hC
  · unfold Layer1 at h1
    rcases h1 with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8
    · exact safe_of_mod (by simp [specialForms]) h0
    · exact safe_of_mod (by simp [specialForms]) h1
    · exact safe_of_mod (by simp [specialForms]) h2
    · exact safe_of_mod (by simp [specialForms]) h3
    · exact safe_of_mod (by simp [specialForms]) h4
    · exact safe_of_mod (by simp [specialForms]) h5
    · exact safe_of_mod (by simp [specialForms]) h6
    · exact safe_of_mod (by simp [specialForms]) h7
    · exact safe_of_mod (by simp [specialForms]) h8
  · unfold Layer2 at h2
    rcases h2 with h0 | h1
    · exact safe_of_mod (by simp [specialForms]) h0
    · exact safe_of_mod (by simp [specialForms]) h1
  · exact safe_of_mod (by simp [specialForms]) hC

private theorem not_layer1_of_224_non6 {b : ℕ}
    (h : b % 576 = 244 ∨ b % 1152 = 1108 ∨ b % 2304 = 1684 ∨ b % 9216 = 532) :
    ¬Layer1 b := by
  unfold Layer1
  rintro (hb | hb | hb | hb | hb | hb | hb | hb | hb) <;> omega

private theorem not_layer2_of_224_non6 {b : ℕ}
    (h : b % 576 = 244 ∨ b % 1152 = 1108 ∨ b % 2304 = 1684 ∨ b % 9216 = 532) :
    ¬Layer2 b := by
  unfold Layer2
  rintro (hb | hb) <;> omega

private theorem not_layer1_of_layer2 {b : ℕ} (h : Layer2 b) : ¬Layer1 b := by
  unfold Layer2 at h; unfold Layer1
  rcases h with h | h <;> rintro (hb | hb | hb | hb | hb | hb | hb | hb | hb) <;> omega

/-- Global level assignment (`top = 10`) unifying `Row224HeightThreeMerged`,
    `Row314CycleRepair1234`, and Node 16 on `3700 + 1990656 * j`. -/
noncomputable def level (b : ℕ) : ℕ :=
  if Layer1 b then 3
  else if Layer2 b then 4
  else if CycleC b then 5
  else if Row314Closed.level b = 0 then Row224InsertedLevels.insert b
  else 5 + Row314Closed.level b

theorem increase (b : ℕ) : level b ≤ 5 + Row314Closed.level b := by
  unfold level Row224InsertedLevels.insert
  split_ifs <;> omega

noncomputable def levels : Levels where
  top := 10
  lvl := level
  le_top := fun b => (increase b).trans (Nat.add_le_add_left (Row314Closed.levels.le_top b) 5)
  full := by
    intro b h
    have nh1 : ¬Layer1 b := fun x => h.elim (fun nc => nc (special_cheap (.inl x)).1) (special_cheap (.inl x)).2
    have nh2 : ¬Layer2 b := fun x => h.elim (fun nc => nc (special_cheap (.inr (.inl x))).1) (special_cheap (.inr (.inl x))).2
    have nhC : ¬CycleC b := fun x => h.elim (fun nc => nc (special_cheap (.inr (.inr x))).1) (special_cheap (.inr (.inr x))).2
    have high : Row314Closed.level b = 5 := Row314Closed.levels.full b h
    unfold level
    rw [ite_eq_right nh1, ite_eq_right nh2, ite_eq_right nhC, high]
    rfl

noncomputable abbrev weight := W levels budget

theorem level_layer1 {b : ℕ} (h : Layer1 b) : level b = 3 := by
  unfold level; exact ite_eq_left h

theorem level_layer2 {b : ℕ} (h : Layer2 b) : level b = 4 := by
  unfold level; rw [ite_eq_right (not_layer1_of_layer2 h), ite_eq_left h]

theorem level_cycleC {b : ℕ} (h : CycleC b) : level b = 5 := by
  have hr : b % 576 = 244 := by unfold CycleC at h; omega
  unfold level
  rw [ite_eq_right (not_layer1_of_224_non6 (.inl hr)), ite_eq_right (not_layer2_of_224_non6 (.inl hr)), ite_eq_left h]

theorem level_rest224_off {b : ℕ} (r : Row314LevelRemainder.Rest b) (nc : ¬CycleC b) :
    level b = Row224InsertedLevels.insert b := by
  have nh1 := not_layer1_of_224_non6 r
  have nh2 := not_layer2_of_224_non6 r
  have hbase : Row314Closed.level b = 0 := by
    have hb := Row224InsertedLevels.bottom r
    unfold Row224InsertedLevels.level at hb
    by_contra hne
    rw [ite_eq_right hne] at hb
    unfold Row224InsertedLevels.insert at hb
    split_ifs at hb <;> omega
  unfold level
  rw [ite_eq_right nh1, ite_eq_right nh2, ite_eq_right nc, ite_eq_left hbase]

private theorem lower_menu3' {c : ℕ} (h : Other menu3' c) : level c < 1 := by
  simp [Other, menu3', Cls.Has] at h
  rw [level_rest224_off (.inl h.1) h.2]
  unfold Row224InsertedLevels.insert; split_ifs <;> omega

private theorem lower_menu34' {c : ℕ} (h : Other menu34' c) : level c < 2 := by
  simp [Other, menu34', Cls.Has] at h
  rcases h with ⟨a, nc⟩ | ⟨a, _⟩
  · rw [level_rest224_off (.inl a) nc]
    unfold Row224InsertedLevels.insert; split_ifs <;> omega
  · have nc : ¬CycleC c := by unfold CycleC; omega
    rw [level_rest224_off (.inr (.inl a)) nc]
    unfold Row224InsertedLevels.insert; split_ifs <;> omega

private theorem lower_menuL1 {c : ℕ} (h : Other menuL1 c) : level c < 3 := by
  simp [Other, menuL1, Cls.Has] at h
  rcases h with ⟨a, nc⟩ | ⟨a, _⟩ | ⟨a, _⟩ | ⟨a, _⟩
  · rw [level_rest224_off (.inl a) nc]; unfold Row224InsertedLevels.insert; split_ifs <;> omega
  · rw [level_rest224_off (.inr (.inl a)) (by unfold CycleC; omega)]; unfold Row224InsertedLevels.insert; split_ifs <;> omega
  · rw [level_rest224_off (.inr (.inr (.inl a))) (by unfold CycleC; omega)]; unfold Row224InsertedLevels.insert; split_ifs <;> omega
  · rw [level_rest224_off (.inr (.inr (.inr a))) (by unfold CycleC; omega)]; unfold Row224InsertedLevels.insert; split_ifs <;> omega

private theorem lower_menuL2 {c : ℕ} (h : Other menuL2 c) : level c < 4 := by
  unfold menuL2 at h
  obtain ⟨x, hx, hhas⟩ := h
  rw [List.mem_append] at hx
  rcases hx with hm | hm
  · exact (lower_menuL1 ⟨x, hm, hhas⟩).trans (by decide)
  · simp [Cls.Has] at hm hhas
    rcases hm with rfl | rfl | rfl
    · dsimp only at hhas; rw [level_layer1 (by unfold Layer1; omega)]; decide
    · dsimp only at hhas; rw [level_layer1 (by unfold Layer1; omega)]; decide
    · dsimp only at hhas; rw [level_layer1 (by unfold Layer1; omega)]; decide

private theorem lower_menuC {c : ℕ} (h : Other menuC c) : level c < 5 := by
  simp [Other, menuC, Cls.Has] at h
  rcases h with ⟨h0, _⟩ | ⟨h1, _⟩ | ⟨h2, _⟩ | ⟨h3, _⟩ | ⟨h4, _⟩ | ⟨h5, _⟩ | ⟨h6, _⟩ | ⟨h7, _⟩
  · rw [level_layer1 (by unfold Layer1; omega)]; decide
  · rw [level_layer1 (by unfold Layer1; omega)]; decide
  · rw [level_layer2 (by unfold Layer2; omega)]; decide
  · rw [level_layer2 (by unfold Layer2; omega)]; decide
  · rw [level_layer1 (by unfold Layer1; omega)]; decide
  · rw [level_layer1 (by unfold Layer1; omega)]; decide
  · rw [level_layer1 (by unfold Layer1; omega)]; decide
  · rw [level_layer1 (by unfold Layer1; omega)]; decide

private theorem fresh {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    {b : ℕ} (hb : Bottom b) (bp : 0 < b) (below : TriplingAgreementBelowWith weight P b)
    {l : Leaf} {menu : List Cls} (ok : l.Valid menu) (k : ℕ)
    (addr : l.base + l.step * (l.seed + l.period * k) = b)
    {n : ℕ} (low : ∀ {c}, Other menu c → level c < n) (up : level b = n) : Q P b := by
  have fund : Buy P menu b := by
    intro c cheap six oth pos phase size
    have lt : level c < level b := by rw [up]; exact low oth
    exact ThreeLevelFunctionRank.buy levels hb bp lt cheap six pos phase size below
  have h := Leaf.pays inv ok k (by rw [addr]; exact fund)
  rw [addr] at h
  exact h

theorem layer1_pay {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    {b : ℕ} (h : Layer1 b) (below : TriplingAgreementBelowWith weight P b) : Q P b := by
  have up : level b = 3 := level_layer1 h
  unfold Layer1 at h
  rcases h with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8
  · have heq : 1234 + 663552 * (b / 663552) = b := by omega
    rw [← heq] at below up ⊢
    apply Row314CycleRepair1234.pay inv (b / 663552)
    intro c cheap six oth pos phase size
    have oth' : Other menuL1 c := by
      simp [Other, Row314CycleRepair1234.menu, menuL1, Cls.Has] at oth ⊢
      exact Or.inr (Or.inl oth)
    have lt : level c < level (1234 + 663552 * (b / 663552)) := by
      rw [up]; exact lower_menuL1 oth'
    exact ThreeLevelFunctionRank.buy levels (.inr (.inr (by omega))) (by omega)
      lt cheap six pos phase size below
  · refine fresh inv (.inr (.inr (by omega))) (by omega) below valid_e1 (b / 679477248) ?_ lower_menuL1 up
    change 1263538 + 679477248 * (0 + 1 * (b / 679477248)) = b; omega
  · refine fresh inv (.inr (.inr (by omega))) (by omega) below valid_e4 (b / 38654705664) ?_ lower_menuL1 up
    change 71848882 + 38654705664 * (0 + 1 * (b / 38654705664)) = b; omega
  · refine fresh inv (.inr (.inr (by omega))) (by omega) below valid_e5 (b / 2473901162496) ?_ lower_menuL1 up
    change 4598328754 + 2473901162496 * (0 + 1 * (b / 2473901162496)) = b; omega
  · refine fresh inv (.inr (.inr (by omega))) (by omega) below valid_e6 (b / 16698832846848) ?_ lower_menuL1 up
    change 31038719410 + 16698832846848 * (0 + 1 * (b / 16698832846848)) = b; omega
  · refine fresh inv (.inr (.inr (by omega))) (by omega) below valid_e7 (b / 231928233984) ?_ lower_menuL1 up
    change 431093170 + 231928233984 * (0 + 1 * (b / 231928233984)) = b; omega
  · refine fresh inv (.inl (by omega)) (by omega) below valid_h6a (b / 169075682574336) ?_ lower_menuL1 up
    change 314408778004 + 169075682574336 * (0 + 1 * (b / 169075682574336)) = b; omega
  · refine fresh inv (.inl (by omega)) (by omega) below valid_h6b (b / 15850845241344) ?_ lower_menuL1 up
    change 29475821332 + 15850845241344 * (0 + 1 * (b / 15850845241344)) = b; omega
  · refine fresh inv (.inr (.inr (by omega))) (by omega) below valid_j2a (b / 557256278016) ?_ lower_menuL1 up
    change 1036246258 + 557256278016 * (0 + 1 * (b / 557256278016)) = b; omega

theorem layer2_pay {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    {b : ℕ} (h : Layer2 b) (below : TriplingAgreementBelowWith weight P b) : Q P b := by
  have up : level b = 4 := level_layer2 h
  unfold Layer2 at h
  rcases h with h0 | h1
  · refine fresh inv (.inr (.inr (by omega))) (by omega) below valid_e2 (b / 5435817984) ?_ lower_menuL2 up
    change 10108306 + 5435817984 * (0 + 1 * (b / 5435817984)) = b; omega
  · refine fresh inv (.inr (.inr (by omega))) (by omega) below valid_e3 (b / 1811939328) ?_ lower_menuL2 up
    change 3369394 + 1811939328 * (0 + 1 * (b / 1811939328)) = b; omega

theorem cycleC_pay {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    {b : ℕ} (h : CycleC b) (below : TriplingAgreementBelowWith weight P b) : Q P b := by
  have up : level b = 5 := level_cycleC h
  refine fresh inv (.inl (by unfold CycleC at h; omega)) (by unfold CycleC at h; omega)
    below valid_node16 (b / 1990656) ?_ lower_menuC up
  change 244 + 576 * (6 + 3456 * (b / 1990656)) = b
  unfold CycleC at h; omega

theorem added_pay {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    {b : ℕ} (h : Row224InsertedLevels.Added b) (below : TriplingAgreementBelowWith weight P b) : Q P b := by
  have r : Row314LevelRemainder.Rest b := by
    unfold Row314LevelRemainder.Rest; unfold Row224InsertedLevels.Added at h; omega
  have nc : ¬CycleC b := by unfold CycleC; unfold Row224InsertedLevels.Added at h; omega
  rcases h with h | h | h
  · refine fresh inv (.inl (by omega)) (by omega) below inserted_valid.1 (b / 62208) ?_ lower_menu3' ?_
    · change 1108 + 1152 * (15 + 54 * (b / 62208)) = b; omega
    · rw [level_rest224_off r nc]; unfold Row224InsertedLevels.insert; rw [ite_eq_left h]
  · refine fresh inv (.inl (by omega)) (by omega) below inserted_valid.2.1 (b / 20736) ?_ lower_menu34' ?_
    · change 1684 + 2304 * (7 + 9 * (b / 20736)) = b; omega
    · rw [level_rest224_off r nc]; unfold Row224InsertedLevels.insert; split_ifs <;> omega
  · refine fresh inv (.inl (by omega)) (by omega) below inserted_valid.2.2 (b / 27648) ?_ lower_menu34' ?_
    · change 532 + 9216 * (2 + 3 * (b / 27648)) = b; omega
    · rw [level_rest224_off r nc]; unfold Row224InsertedLevels.insert; split_ifs <;> omega

theorem retained {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (b : ℕ) (op : Open b) (cut : Row314LevelRemainder.Paid b)
    (nh1 : ¬Layer1 b) (nh2 : ¬Layer2 b)
    (below : TriplingAgreementBelowWith weight P b) : Q P b := by
  have hnz : Row314Closed.level b ≠ 0 := raised op cut
  have nc : ¬CycleC b := by
    intro hc
    have hr : Row314LevelRemainder.Rest b := .inl (by unfold CycleC at hc; omega)
    exact (Row314LevelRemainder.rest_iff.mpr hr).2 cut
  apply Row314LevelRemainder.pay inv b op cut
  refine Row224InsertedLevels.transport_below (L := Row314Closed.levels) (M := levels) (d := 5)
    (fun c => increase c) ?_ below
  change level b = 5 + Row314Closed.level b
  unfold level
  rw [ite_eq_right nh1, ite_eq_right nh2, ite_eq_right nc, ite_eq_right hnz]

def Paid (b : ℕ) : Prop := Row224HeightThreeMerged.Paid b ∨ CycleC b

def Rest (b : ℕ) : Prop := Row224HeightThreeMerged.Rest b ∧ ¬CycleC b

theorem pay {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (b : ℕ) (op : Open b) (h : Paid b) (below : TriplingAgreementBelowWith weight P b) : Q P b := by
  by_cases h1 : Layer1 b
  · exact layer1_pay inv h1 below
  by_cases h2 : Layer2 b
  · exact layer2_pay inv h2 below
  rcases h with (old | direct) | hc
  · rcases old with rem | add
    · exact retained inv b op rem h1 h2 below
    · exact added_pay inv add below
  · exact Row224HeightThreeMerged.direct_merged_pay inv direct
  · exact cycleC_pay inv hc below

theorem rest_iff {b : ℕ} : (Open b ∧ ¬Paid b) ↔ Rest b := by
  rw [Paid, not_or, ← and_assoc, Row224HeightThreeMerged.rest_iff, Rest]

theorem rest_shape {b : ℕ} (op : Open b) (out : ¬Paid b) : Rest b :=
  rest_iff.mp ⟨op, out⟩

theorem collatz_iff_rest :
    (∀ n : ℕ, 0 < n → ReachesOne n) ↔
    (∀ b, Rest b → TriplingAgreementBelowWith weight ReachesOne b → Q ReachesOne b) := by
  rw [ThreeLevelFunctionRank.collatz_iff_rest levels budget Paid (pay invariant)]
  exact ⟨fun f b r => f b (rest_iff.mpr r).1 (rest_iff.mpr r).2,
    fun f b op out => f b (rest_shape op out)⟩

theorem open_steps_iff_rest :
    (NoNontrivialCycle ∧ NoDivergentOrbit) ↔
    (∀ b, Rest b → TriplingAgreementBelowWith weight ReachesOne b → Q ReachesOne b) := by
  rw [ThreeLevelFunctionRank.open_steps_iff_rest levels budget Paid (pay invariant)]
  exact ⟨fun f b r => f b (rest_iff.mpr r).1 (rest_iff.mpr r).2,
    fun f b op out => f b (rest_shape op out)⟩

/-- Strict reduction witness: `3700` was open in `Row224HeightThreeMerged.Rest` and is now paid. -/
theorem strict_at_3700 :
    Row224HeightThreeMerged.Rest 3700 ∧ ¬Rest 3700 ∧ Paid 3700 := by
  have hC : CycleC 3700 := by decide
  have hnd : ¬Row224HeightThreeMerged.DirectMerged 3700 := by
    rintro ⟨_, l, hl, hmod⟩
    have hcheck : Row224HeightThreeMerged.mergedLeaves.all
        (fun l => decide ((3700 / 576) % 2 ^ l.m ≠ l.t0)) = true := by decide +kernel
    exact of_decide_eq_true (List.all_eq_true.mp hcheck l hl) hmod
  exact ⟨Or.inl ⟨by decide, hnd⟩, fun hr => hr.2 hC, Or.inr hC⟩

/-- Helper inequality: `ThreeLevelFunctionRank.W` strictly decreases across any lower-level
    `Cheap7 ∧ ¬Height6` helper within budget `2^34`. -/
private theorem weight_lt_of_level {b c : ℕ} (hb : Bottom b) (bp : 0 < b)
    (lower : level c < level b) (cheap : Cheap7 c) (six : ¬Height6 c)
    (pos : 0 < c) (unit : c % 9 = 1) (size : c ≤ budget * b) :
    weight c < weight b := by
  have fee := ThreeHeightSixCallerWalletRank.tariff c cheap six pos unit
  have sp : 0 < ThreeLowPairRank.step budget := Nat.succ_pos _
  have gap : ThreeLowPairRank.tariff * budget < ThreeLowPairRank.step budget := Nat.lt_succ_self _
  have lp : 0 < ThreeLowPairRank.step budget ^ level c := pow_pos sp _
  have upper : ThreeLowPairRank.step budget ^ level c * ThreeLowPairRank.step budget ≤
      ThreeLowPairRank.step budget ^ level b := by
    rw [← pow_succ]; exact Nat.pow_le_pow_right sp lower
  have floor : b ≤ ThreeHeightSixRank.W b := old_floor b hb
  calc weight c ≤ ThreeLowPairRank.step budget ^ level c * (ThreeLowPairRank.tariff * c) :=
        Nat.mul_le_mul le_rfl fee
    _ ≤ ThreeLowPairRank.step budget ^ level c * (ThreeLowPairRank.tariff * (budget * b)) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ size)
    _ = ThreeLowPairRank.step budget ^ level c * ((ThreeLowPairRank.tariff * budget) * b) := by
        rw [Nat.mul_assoc ThreeLowPairRank.tariff]
    _ < ThreeLowPairRank.step budget ^ level c * (ThreeLowPairRank.step budget * b) :=
        Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_pos_right gap bp) lp
    _ = (ThreeLowPairRank.step budget ^ level c * ThreeLowPairRank.step budget) * b :=
        (Nat.mul_assoc ..).symm
    _ ≤ weight b := Nat.mul_le_mul upper floor

/-- Resolves the global numeric-weight strictness question of `n-e1d91dfd0a` / `n-2b0195f241`:
    at the single global rank `weight = ThreeLevelFunctionRank.W levels budget`, for EVERY `j : ℕ`,
    all three height-4 helpers of `Row314CycleRepair1234.leaf` are strictly cheaper than `cycleB j`,
    and all eight Node-16 helpers (including `cycleB j`) are strictly cheaper than `cycleC j`. -/
theorem global_rank_strict_on_repaired_cycle (j : ℕ) :
    (∀ f ∈ Row314CycleRepair1234.leaf.gates.map Gate.form, weight (value f j) < weight (cycleB j)) ∧
    (∀ g ∈ node16Leaf.gates, weight (value g.form j) < weight (cycleC j)) ∧
    weight (cycleB j) < weight (cycleC j) := by
  have hB_l1 : Layer1 (cycleB j) := by
    unfold Layer1 cycleB value Row314Row224RankCycleObstruction.formB; dsimp only; omega
  have hC_is : CycleC (cycleC j) := by
    unfold CycleC cycleC value Row314Row224RankCycleObstruction.formC; dsimp only; omega
  have hB_lvl : level (cycleB j) = 3 := level_layer1 hB_l1
  have hC_lvl : level (cycleC j) = 5 := level_cycleC hC_is
  have h1 : ∀ f ∈ Row314CycleRepair1234.leaf.gates.map Gate.form,
      weight (value f j) < weight (cycleB j) := by
    intro f hf
    rw [Row314CycleRepair1234.leaf_helpers] at hf
    have hok := List.all_eq_true.mp Row314CycleRepair1234.valid.2.2.1
    have hsrc : Row314CycleRepair1234.leaf.source = Row314Row224RankCycleObstruction.formB :=
      Row314CycleRepair1234.leaf_source
    have aux : ∀ g ∈ Row314CycleRepair1234.leaf.gates, weight (value g.form j) < weight (cycleB j) := by
      intro g hg
      obtain ⟨⟨pos, _, safe, base, slope⟩, mine⟩ := of_decide_eq_true (hok g hg)
      obtain ⟨cheap, six, unit⟩ := safe_at safe j
      have oth := mine_at mine j
      have oth' : Other menuL1 (value g.form j) := by
        simp [Other, Row314CycleRepair1234.menu, menuL1, Cls.Has] at oth ⊢; exact Or.inr (Or.inl oth)
      have hsz : value g.form j ≤ budget * cycleB j := by
        rw [hsrc] at base slope
        calc value g.form j = g.form.constant + g.form.slope * j := rfl
          _ ≤ 2 ^ 34 * Row314Row224RankCycleObstruction.formB.constant +
              (2 ^ 34 * Row314Row224RankCycleObstruction.formB.slope) * j :=
              Nat.add_le_add base (Nat.mul_le_mul_right j slope)
          _ = budget * cycleB j := by unfold budget cycleB value; ring
      exact weight_lt_of_level (.inr (.inr (by unfold cycleB value Row314Row224RankCycleObstruction.formB; dsimp only; omega)))
        (by unfold cycleB value Row314Row224RankCycleObstruction.formB; dsimp only; omega)
        (by rw [hB_lvl]; exact lower_menuL1 oth') cheap six
        (Nat.lt_of_lt_of_le pos (Nat.le_add_right _ _)) unit hsz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact aux ⟨Row314CycleRepair1234.h1, 26, false⟩ (by simp [Row314CycleRepair1234.leaf])
    · exact aux ⟨Row314CycleRepair1234.h2, 28, true⟩ (by simp [Row314CycleRepair1234.leaf])
    · exact aux ⟨Row314CycleRepair1234.h3, 30, true⟩ (by simp [Row314CycleRepair1234.leaf])
  have h2 : ∀ g ∈ node16Leaf.gates, weight (value g.form j) < weight (cycleC j) := by
    intro g hg
    have hok := List.all_eq_true.mp valid_node16.2.2.1 g hg
    obtain ⟨⟨pos, _, safe, base, slope⟩, mine⟩ := of_decide_eq_true hok
    obtain ⟨cheap, six, unit⟩ := safe_at safe j
    have hsrc : node16Leaf.source = Row314Row224RankCycleObstruction.formC := by decide
    rw [hsrc] at base slope
    have hsz : value g.form j ≤ budget * cycleC j := calc
      value g.form j = g.form.constant + g.form.slope * j := rfl
      _ ≤ 2 ^ 34 * Row314Row224RankCycleObstruction.formC.constant +
          (2 ^ 34 * Row314Row224RankCycleObstruction.formC.slope) * j :=
          Nat.add_le_add base (Nat.mul_le_mul_right j slope)
      _ = budget * cycleC j := by unfold budget cycleC value; ring
    exact weight_lt_of_level (.inl (by unfold cycleC value Row314Row224RankCycleObstruction.formC; dsimp only; omega))
      (by unfold cycleC value Row314Row224RankCycleObstruction.formC; dsimp only; omega)
      (by rw [hC_lvl]; exact lower_menuC (mine_at mine j)) cheap six
      (Nat.lt_of_lt_of_le pos (Nat.le_add_right _ _)) unit hsz
  refine ⟨h1, h2, ?_⟩
  have he0 : ⟨⟨1234, 663552⟩, 9, false⟩ ∈ node16Leaf.gates := by simp [node16Leaf]
  exact h2 ⟨⟨1234, 663552⟩, 9, false⟩ he0

#print axioms inserted_valid
#print axioms valid_node16
#print axioms rest_iff
#print axioms collatz_iff_rest
#print axioms open_steps_iff_rest
#print axioms strict_at_3700
#print axioms global_rank_strict_on_repaired_cycle

end CollatzConjecture.Row224Node16GlobalRank
