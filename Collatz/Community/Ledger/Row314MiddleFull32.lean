import Collatz.Community.Ledger.Row314MiddleFourParallel
import Collatz.Community.Ledger.Row314MiddleFull19Cut
import Collatz.Community.Ledger.Row314Floor127OpenRisk

/-!
# Whole crossed cell 32 at the unchanged Middle and ShieldFloor ranks

Formalizes the two-helper witness of `n-ad856e0d59` for the unique remaining cell-32 `Kept`
progression `q = 48768888 + 129140163*m` (`Cell32Form0`), combines it with the three parallel
progressions already landed in `Row314MiddleFourParallel.Cell32Form1/2/3` and the complement
exclusion `Row314CrossedH2Kept.crossed_not_kept_off_32`, and proves `Q P (Original54Crossed.B 32 q)`
for **every** `q : ℕ` at both `Row314MiddleFootprints.weight L` and `Row314ShieldFloor.joint L`.

Key features:
- `Cell32Form0`: two `Shield` helpers `D m` (`b243_195[35]` + `tickets729_14[4]`) and `E m`
  (`b81_69[0]` + `tickets729_14[1]`) meeting `B m` via `T^7 B = T^60 D`, `T^10 (9B-1) = T^60 E`,
  and `T^97 (9D-1) = T^94 (9E-1)`. Uses **only** original `Below` at `B m` (no size order
  between `D m` and `E m`).
- `cell32_paid` / `cell32_paid_joint`: unconditional whole-cell payment for every `q : ℕ` at
  `Row314MiddleFootprints.weight L` and `Row314ShieldFloor.joint L`.
- Removes the entire cell 32 (`Covered32`) cleanly from:
  1. `Row314MiddleFootprints.open_steps_iff_remaining` (`open_steps_iff_remaining_off32`),
  2. `Row314MiddleFull19Cut.open_steps_iff_remaining` (`open_steps_iff_remaining19_off32`),
  3. `Row314ShieldFloor.open_steps_iff_remaining'` (`open_steps_iff_remaining'_off32`), and
  4. `Row314Floor127OpenRisk.open_steps_iff_suite_joint` (`open_steps_iff_suite_joint_off32`).
-/

namespace CollatzConjecture.Row314MiddleFull32

section Helpers
open ThreeLowPairRank (Q)

private theorem inv_iter {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) :
    ∀ k n, P n ↔ P (shortcutStep^[k] n)
  | 0, _ => Iff.rfl
  | k + 1, n => by rw [Function.iterate_succ_apply']; exact (inv_iter inv k n).trans (inv _)

private theorem label_of_meet {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    {x y i j : ℕ} (h : shortcutStep^[i] x = shortcutStep^[j] y) : P x ↔ P y := by
  have hx := inv_iter inv i x
  have hy := inv_iter inv j y
  rw [h] at hx
  exact hx.trans hy.symm

/-- Two-helper purchase at the original caller `B`: requires only `W D < W B` and `W E < W B`,
with **no** size comparison between `D` and `E`. -/
theorem buy2 {W : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    {B D E i1 j1 i2 j2 i3 j3 : ℕ}
    (dpos : 0 < D) (dmod : D % 9 = 1) (dlt : W D < W B)
    (epos : 0 < E) (emod : E % 9 = 1) (elt : W E < W B)
    (h1 : shortcutStep^[i1] B = shortcutStep^[j1] D)
    (h2 : shortcutStep^[i2] (9 * B - 1) = shortcutStep^[j2] E)
    (h3 : shortcutStep^[i3] (9 * D - 1) = shortcutStep^[j3] (9 * E - 1))
    (below : TriplingAgreementBelowWith W P B) : Q P B := by
  have p1 : P B ↔ P D := label_of_meet inv h1
  have p2 : P (9 * B - 1) ↔ P E := label_of_meet inv h2
  have p3 : P (9 * D - 1) ↔ P (9 * E - 1) := label_of_meet inv h3
  have qD : P D ↔ P (9 * D - 1) := below D dpos dmod dlt
  have qE : P E ↔ P (9 * E - 1) := below E epos emod elt
  exact p1.trans (qD.trans (p3.trans (qE.symm.trans p2.symm)))

end Helpers

namespace Cell32Form0
open ThreeLowPairRank (Q)
open ThreeHeightSixGateCertificates (value)
open Original54HeightOneBook (pair)
open Row314TwoFamilyIndependentFootprints (Shield CheapSix)
open Row314LocalizedFootprints (LowDonors)
open private lift from Collatz.Community.Ledger.Original54HeightOneBook
set_option exponentiation.threshold 2048
set_option maxRecDepth 100000
set_option maxHeartbeats 40000000

def b (m : ℕ) : ℕ := 7721562275657638820146 + 20446719959719867318272 * m
def d (m : ℕ) : ℕ := 1615678229585469300065347700242 + 4278320775770274230051373318144 * m
def e (m : ℕ) : ℕ := 67319926232727887502722827282 + 178263365657094759585473888256 * m

theorem b_eq (m : ℕ) : b m = Original54Crossed.B 32 (48768888 + 129140163 * m) := by
  show _ = 117780056455474 + 158329674399744 * (48768888 + 129140163 * m)
  dsimp only [b]; ring

private theorem pair1 :
    pair 7 60 7721562275657638820146 1615678229585469300065347700242
      20446719959719867318272 4278320775770274230051373318144 := by decide +kernel

private theorem pair2 :
    pair 10 60 (9 * 7721562275657638820146 - 1) 67319926232727887502722827282
      (9 * 20446719959719867318272) 178263365657094759585473888256 := by decide +kernel

private theorem pair3 :
    pair 97 94 (9 * 1615678229585469300065347700242 - 1) (9 * 67319926232727887502722827282 - 1)
      (9 * 4278320775770274230051373318144) (9 * 178263365657094759585473888256) := by
  decide +kernel

theorem contacts (m : ℕ) :
    shortcutStep^[7] (b m) = shortcutStep^[60] (d m) ∧
    shortcutStep^[10] (9 * b m - 1) = shortcutStep^[60] (e m) ∧
    shortcutStep^[97] (9 * d m - 1) = shortcutStep^[94] (9 * e m - 1) := by
  have lin (a c : ℕ) (non : 0 < a) : 9 * (a + c * m) - 1 = (9 * a - 1) + (9 * c) * m := by
    rw [Nat.mul_add, ← Nat.mul_assoc]; omega
  dsimp only [b, d, e]
  rw [lin 7721562275657638820146 20446719959719867318272 (by norm_num),
    lin 1615678229585469300065347700242 4278320775770274230051373318144 (by norm_num),
    lin 67319926232727887502722827282 178263365657094759585473888256 (by norm_num)]
  exact ⟨lift pair1 m, lift pair2 m, lift pair3 m⟩

/-- Companion-six source for `d m` (`b243_195[35]` + `tickets729_14[4]`). -/
def srcD (m : ℕ) : ℕ := 998458378573783976023049650 + 2643920767497194005082406912 * m

private theorem gateD_mem : (Row314FootRank.b243_195[35]'(by decide)) ∈ Row314FootRank.b243_195 :=
  List.getElem_mem _
private theorem gateD_form :
    (Row314FootRank.b243_195[35]'(by decide)).form = ⟨3267495442, 1811939328⟩ := by decide +kernel
private theorem ticketD_mem :
    (Row314JointOwnOne.tickets729_14[4]'(by decide)) ∈ Row314JointOwnOne.tickets729_14 :=
  List.getElem_mem _
private theorem ticketD_form :
    (Row314JointOwnOne.tickets729_14[4]'(by decide)).gate.form = ⟨1385317810, 1358954496⟩ := by
  decide +kernel

theorem srcD_cheap (m : ℕ) : CheapSix (srcD m) := by
  refine Or.inl ⟨by dsimp only [srcD]; omega, _, .btickets729_14, _, ticketD_mem,
    734725394788924540 + 1945555039024054272 * m, ?_⟩
  rw [ticketD_form]; dsimp only [srcD, value]; ring

theorem edgeD (m : ℕ) : Row314CarrySix.Edge (srcD m) (d m) := by
  refine ⟨⟨2019250, 1119744⟩, _, .b243_195, _, gateD_mem,
    891684508757165902225 + 2361183241434822606848 * m, ?_, ?_⟩
  · dsimp only [srcD, value]; ring
  · rw [gateD_form]; dsimp only [d, value]; ring

theorem legacyD (m : ℕ) : Row314RebookCompSix.LegacyH1 (d m) := by
  refine ⟨by dsimp only [d]; omega, _, .of243_195, by decide +kernel, _, gateD_mem, ?_⟩
  rw [gateD_form]; dsimp only [d]; omega

theorem shieldD (m : ℕ) : Shield (d m) :=
  .seed (.seed (Or.inl (legacyD m))) (Or.inr ⟨srcD m, srcD_cheap m, edgeD m⟩)

/-- Companion-six source for `e m` (`b81_69[0]` + `tickets729_14[1]`). -/
def srcE (m : ℕ) : ℕ := 5325111352393514538789598642 + 14100910759985034693772836864 * m

private theorem gateE_mem : (Row314FootRank.b81_69[0]'(by decide)) ∈ Row314FootRank.b81_69 :=
  List.getElem_mem _
private theorem gateE_form :
    (Row314FootRank.b81_69[0]'(by decide)).form = ⟨8750098, 4718592⟩ := by decide +kernel
private theorem ticketE_mem :
    (Row314JointOwnOne.tickets729_14[1]'(by decide)) ∈ Row314JointOwnOne.tickets729_14 :=
  List.getElem_mem _
private theorem ticketE_form :
    (Row314JointOwnOne.tickets729_14[1]'(by decide)).gate.form = ⟨7388362162, 7247757312⟩ := by
  decide +kernel

theorem srcE_cheap (m : ℕ) : CheapSix (srcE m) := by
  refine Or.inl ⟨by dsimp only [srcE]; omega, _, .btickets729_14, _, ticketE_mem,
    734725394788924540 + 1945555039024054272 * m, ?_⟩
  rw [ticketE_form]; dsimp only [srcE, value]; ring

theorem edgeE (m : ℕ) : Row314CarrySix.Edge (srcE m) (e m) := by
  refine ⟨⟨692146, 373248⟩, _, .b81_69, _, gateE_mem,
    14266952140114654435627 + 37778931862957161709568 * m, ?_, ?_⟩
  · dsimp only [srcE, value]; ring
  · rw [gateE_form]; dsimp only [e, value]; ring

theorem legacyE (m : ℕ) : Row314RebookCompSix.LegacyH1 (e m) := by
  refine ⟨by dsimp only [e]; omega, _, .of81_69, by decide +kernel, _, gateE_mem, ?_⟩
  rw [gateE_form]; dsimp only [e]; omega

theorem shieldE (m : ℕ) : Shield (e m) :=
  .seed (.seed (Or.inl (legacyE m))) (Or.inr ⟨srcE m, srcE_cheap m, edgeE m⟩)

theorem paid {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (L m : ℕ) :
    (TriplingAgreementBelowWith (Row314MiddleFootprints.weight L) P (b m) → Q P (b m)) ∧
    (TriplingAgreementBelowWith (Row314ShieldFloor.joint L) P (b m) → Q P (b m)) := by
  have five : b m % 2304 = 2098 := by dsimp only [b]; omega
  have nr : ¬Row314OwnThreeFourFive.Raised (b m) := by
    rw [b_eq]; exact Row314MiddleCrossed2533.not_raised 32 _ (by rw [← b_eq]; exact five)
  have nf : ¬Row314StratifiedPrice.Floor LowDonors (b m) := by
    rw [b_eq]; exact Row314MiddleFourParallel.Cell32Form1.noFloor _
  have lb : ThreeRow224Price.Live (b m) := by
    rw [show b m = 2098 + 2304 * (b m / 2304) by omega]; exact Original54CrossedRank.h2live _
  have oneD : d m % 576 = 82 := by dsimp only [d]; omega
  have oneE : e m % 576 = 82 := by dsimp only [e]; omega
  have sizeD : 1073741824 * d m < 36893488147419103232 * b m := by dsimp only [d, b]; omega
  have sizeE : 1073741824 * e m < 36893488147419103232 * b m := by dsimp only [e, b]; omega
  have dpos : 0 < d m := by dsimp only [d]; omega
  have dmod : d m % 9 = 1 := by dsimp only [d]; omega
  have epos : 0 < e m := by dsimp only [e]; omega
  have emod : e m % 9 = 1 := by dsimp only [e]; omega
  obtain ⟨h1, h2, h3⟩ := contacts m
  have scD := shieldD m
  have scE := shieldE m
  constructor
  · refine buy2 inv dpos dmod ?_ epos emod ?_ h1 h2 h3
    · change ThreeRow314Price.weight L _ _ (d m) < ThreeRow314Price.weight L _ _ (b m)
      exact Row314MiddleFull19.wlt lb (by omega) (Row314MiddleFull19.live_one oneD) (by omega)
        (Row314MiddleCrossed2533.helper_fee oneD scD)
        (Row314MiddleCrossed2533.caller_fee five nr nf) sizeD
    · change ThreeRow314Price.weight L _ _ (e m) < ThreeRow314Price.weight L _ _ (b m)
      exact Row314MiddleFull19.wlt lb (by omega) (Row314MiddleFull19.live_one oneE) (by omega)
        (Row314MiddleCrossed2533.helper_fee oneE scE)
        (Row314MiddleCrossed2533.caller_fee five nr nf) sizeE
  · refine buy2 inv dpos dmod ?_ epos emod ?_ h1 h2 h3
    · change ThreeRow314Price.weight L _ _ (d m) < ThreeRow314Price.weight L _ _ (b m)
      exact Row314MiddleFull19.wlt lb (by omega) (Row314MiddleFull19.live_one oneD) (by omega)
        (Row314MiddleFull19.joint_helper_fee oneD scD)
        (Row314MiddleFull19.joint_caller_fee five nr nf) sizeD
    · change ThreeRow314Price.weight L _ _ (e m) < ThreeRow314Price.weight L _ _ (b m)
      exact Row314MiddleFull19.wlt lb (by omega) (Row314MiddleFull19.live_one oneE) (by omega)
        (Row314MiddleFull19.joint_helper_fee oneE scE)
        (Row314MiddleFull19.joint_caller_fee five nr nf) sizeE

theorem full32_0 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (L m : ℕ) :
    let x := Original54Crossed.B 32 (48768888 + 129140163 * m)
    (TriplingAgreementBelowWith (Row314MiddleFootprints.weight L) P x → Q P x) ∧
    (TriplingAgreementBelowWith (Row314ShieldFloor.joint L) P x → Q P x) := by
  dsimp only
  rw [← b_eq]
  exact paid inv L m

end Cell32Form0

/-! ## Whole-cell 32 payment for every `q : ℕ` -/

open Original54Crossed (B)
open Row314MiddleFootprints (Kept weight Allowed)
open Row314TwoFamilyIndependentFootprints (Shield Checked)
open Row314TariffBottom (parent Goal Sparse)
open ThreeLowPairRank (Q)

private theorem paid_of_not_kept_joint {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (L q : ℕ) (free : ¬Kept (B 32 q))
    (below : TriplingAgreementBelowWith (Row314ShieldFloor.joint L) P (B 32 q)) :
    Q P (B 32 q) := by
  have res : B 32 q % 2304 = 2098 := by
    change (117780056455474 + 158329674399744 * q) % 2304 = 2098; omega
  generalize B 32 q = b at res free below ⊢
  have live : ThreeRow224Price.Live b := by
    rw [show b = 2098 + 2304 * (b / 2304) by omega]
    exact Original54CrossedRank.h2live _
  obtain ⟨h, rfl, cls⟩ : ∃ h : ℕ, b = 82 + 288 * h ∧ h % 8 = 7 :=
    ⟨b / 288, by omega, by omega⟩
  exact Row314ShieldFloor.comp_five (E := Allowed) (L := L) (h := h) inv cls
    (fun k => free (Row314ShieldFloor.kept_subset k)) live below

/-- **Whole cell 32 at the unchanged Middle weight:** `Q P (Original54Crossed.B 32 q)` holds for
every `q : ℕ` from original `Below` alone. -/
theorem cell32_paid {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (L q : ℕ)
    (below : TriplingAgreementBelowWith (weight L) P (B 32 q)) : Q P (B 32 q) := by
  by_cases h0 : q % 129140163 = 48768888
  · rw [show q = 48768888 + 129140163 * (q / 129140163) by omega] at below ⊢
    exact (Cell32Form0.full32_0 inv L (q / 129140163)).1 below
  by_cases h1 : q % 3486784401 = 1704207603
  · rw [show q = 1704207603 + 3486784401 * (q / 3486784401) by omega] at below ⊢
    exact (Row314MiddleFourParallel.Cell32Form1.full32 inv L (q / 3486784401)).1 below
  by_cases h2 : q % 3486784401 = 2091628092
  · rw [show q = 2091628092 + 3486784401 * (q / 3486784401) by omega] at below ⊢
    exact (Row314MiddleFourParallel.Cell32Form2.full32 inv L (q / 3486784401)).1 below
  by_cases h3 : q % 3486784401 = 2866469070
  · rw [show q = 2866469070 + 3486784401 * (q / 3486784401) by omega] at below ⊢
    exact (Row314MiddleFourParallel.Cell32Form3.full32 inv L (q / 3486784401)).1 below
  have nk : ¬Kept (B 32 q) := Row314CrossedH2Kept.crossed_not_kept_off_32 q (by omega)
  exact CrossedKept2629.paid_of_not_kept inv L 32 q (by decide) nk below

/-- **Whole cell 32 at the ShieldFloor joint weight:** `Q P (Original54Crossed.B 32 q)` holds for
every `q : ℕ` from `Row314ShieldFloor.joint L` `Below` alone. -/
theorem cell32_paid_joint {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (L q : ℕ)
    (below : TriplingAgreementBelowWith (Row314ShieldFloor.joint L) P (B 32 q)) : Q P (B 32 q) := by
  by_cases h0 : q % 129140163 = 48768888
  · rw [show q = 48768888 + 129140163 * (q / 129140163) by omega] at below ⊢
    exact (Cell32Form0.full32_0 inv L (q / 129140163)).2 below
  by_cases h1 : q % 3486784401 = 1704207603
  · rw [show q = 1704207603 + 3486784401 * (q / 3486784401) by omega] at below ⊢
    exact (Row314MiddleFourParallel.Cell32Form1.full32 inv L (q / 3486784401)).2 below
  by_cases h2 : q % 3486784401 = 2091628092
  · rw [show q = 2091628092 + 3486784401 * (q / 3486784401) by omega] at below ⊢
    exact (Row314MiddleFourParallel.Cell32Form2.full32 inv L (q / 3486784401)).2 below
  by_cases h3 : q % 3486784401 = 2866469070
  · rw [show q = 2866469070 + 3486784401 * (q / 3486784401) by omega] at below ⊢
    exact (Row314MiddleFourParallel.Cell32Form3.full32 inv L (q / 3486784401)).2 below
  have nk : ¬Kept (B 32 q) := Row314CrossedH2Kept.crossed_not_kept_off_32 q (by omega)
  exact paid_of_not_kept_joint inv L q nk below

/-! ## Removing the entire cell 32 from the common criteria -/

/-- The entire crossed cell 32. -/
def Covered32 (b : ℕ) : Prop := ∃ q, b = B 32 q

def RestMiddle32 (b : ℕ) : Prop := Kept b ∧ ¬Covered32 b
def Rest19And32 (b : ℕ) : Prop := Row314MiddleFull19Cut.Rest b ∧ ¬Covered32 b

abbrev RemainingOff32 (L : ℕ) (P : ℕ → Prop) :=
  Row314CrossedCallbackReduction.SparseCallback (weight L) Shield RestMiddle32
    Row314CompSixCuts.Six Checked P

abbrev Remaining19Off32 (L : ℕ) (P : ℕ → Prop) :=
  Row314CrossedCallbackReduction.SparseCallback (weight L) Shield Rest19And32
    Row314CompSixCuts.Six Checked P

private theorem reaches_inv (x : ℕ) : ReachesOne x ↔ ReachesOne (shortcutStep x) := by
  rw [reachesOne_iff_shortcut x, reachesOne_iff_shortcut (shortcutStep x)]
  exact (shortcutReachesOne_step_iff x).symm

theorem remaining_iff_off32 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (L : ℕ) :
    Row314MiddleFootprints.Remaining L P ↔ RemainingOff32 L P := by
  constructor
  · intro old h mask
    apply old h
    rcases mask with one | ⟨five, kept, _⟩
    · exact .inl one
    · exact .inr ⟨five, kept⟩
  · intro rest h mask sp six old checked below
    by_cases hit : Covered32 (parent h)
    · obtain ⟨q, eq⟩ := hit
      have e2 : 82 + 288 * h = B 32 q := eq
      change Q P (82 + 288 * h)
      change TriplingAgreementBelowWith (weight L) P (82 + 288 * h) at below
      rw [e2] at below ⊢
      exact cell32_paid inv L q below
    refine rest h ?_ sp six old checked below
    rcases mask with one | ⟨five, kept⟩
    · exact .inl one
    · exact .inr ⟨five, kept, hit⟩

theorem open_steps_iff_remaining_off32 {L : ℕ} (big : 2^77 < L) :
    (NoNontrivialCycle ∧ NoDivergentOrbit) ↔ RemainingOff32 L ReachesOne :=
  (Row314MiddleFootprints.open_steps_iff_remaining big).trans (remaining_iff_off32 reaches_inv L)

theorem remaining19_iff_off32 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (L : ℕ) :
    Row314MiddleFull19Cut.Remaining L P ↔ Remaining19Off32 L P := by
  constructor
  · intro old h mask
    apply old h
    rcases mask with one | ⟨five, r19, _⟩
    · exact .inl one
    · exact .inr ⟨five, r19⟩
  · intro rest h mask sp six old checked below
    by_cases hit : Covered32 (parent h)
    · obtain ⟨q, eq⟩ := hit
      have e2 : 82 + 288 * h = B 32 q := eq
      change Q P (82 + 288 * h)
      change TriplingAgreementBelowWith (weight L) P (82 + 288 * h) at below
      rw [e2] at below ⊢
      exact cell32_paid inv L q below
    refine rest h ?_ sp six old checked below
    rcases mask with one | ⟨five, r19⟩
    · exact .inl one
    · exact .inr ⟨five, r19, hit⟩

/-- Stacking whole cells 26, 29, 33, class 19, and the entire cell 32 at the unchanged Middle rank. -/
theorem open_steps_iff_remaining19_off32 {L : ℕ} (big : 2^77 < L) :
    (NoNontrivialCycle ∧ NoDivergentOrbit) ↔ Remaining19Off32 L ReachesOne :=
  (Row314MiddleFull19Cut.open_steps_iff_remaining big).trans (remaining19_iff_off32 reaches_inv L)

theorem sparse_joint_iff_off32 {F K Extra P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (L : ℕ) :
    Sparse (Row314ShieldFloor.joint L) F K Extra P ↔
      Sparse (Row314ShieldFloor.joint L) F K (fun h => Extra h ∨ Covered32 (parent h)) P := by
  constructor
  · intro sp h t s x p ne
    exact sp h t s x p (fun hE => ne (Or.inl hE))
  · intro sp h t s x p ne
    by_cases hit : Covered32 (parent h)
    · obtain ⟨q, eq⟩ := hit
      intro below
      have e2 : 82 + 288 * h = B 32 q := eq
      change Q P (82 + 288 * h)
      change TriplingAgreementBelowWith (Row314ShieldFloor.joint L) P (82 + 288 * h) at below
      rw [e2] at below ⊢
      exact cell32_paid_joint inv L q below
    · exact sp h t s x p (fun hEC => hEC.elim ne hit)

/-- Removing the entire cell 32 from `Row314ShieldFloor.open_steps_iff_remaining'`. -/
theorem open_steps_iff_remaining'_off32 {L : ℕ} (big : 2^77 < L) :
    (NoNontrivialCycle ∧ NoDivergentOrbit) ↔
      Sparse (Row314ShieldFloor.joint L) Shield Row314ShieldFloor.Kept'
        (fun h => Checked h ∨ Covered32 (parent h)) ReachesOne :=
  (Row314ShieldFloor.open_steps_iff_remaining' big).trans (sparse_joint_iff_off32 reaches_inv L)

/-- Unified `Row314ShieldFloor` theorem removing `Suite`, `FusedMinimal` (all 11 drift-zero
families), `RenewalCut` (127-image `Window` + `PairRenewal.Good`), and the entire cell 32. -/
theorem open_steps_iff_suite_joint_off32 {L : ℕ} (big : 2^77 < L) :
    (NoNontrivialCycle ∧ NoDivergentOrbit) ↔
      Sparse (Row314ShieldFloor.joint L) Shield Row314ShieldFloor.Kept'
        (fun h => ((Row314ShieldFloorCuts.Suite L h ∨ Row314DriftZeroSiblings.FusedMinimal h) ∨
          Row314Floor127OpenRisk.RenewalCut h) ∨ Covered32 (parent h)) ReachesOne :=
  (Row314Floor127OpenRisk.open_steps_iff_suite_joint big).trans
    (sparse_joint_iff_off32 reaches_inv L)

#print axioms buy2
#print axioms Cell32Form0.full32_0
#print axioms cell32_paid
#print axioms cell32_paid_joint
#print axioms open_steps_iff_remaining_off32
#print axioms open_steps_iff_remaining19_off32
#print axioms open_steps_iff_remaining'_off32
#print axioms open_steps_iff_suite_joint_off32

end CollatzConjecture.Row314MiddleFull32
