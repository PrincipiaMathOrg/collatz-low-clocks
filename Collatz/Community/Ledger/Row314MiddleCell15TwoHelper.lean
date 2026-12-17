import Collatz.Community.Ledger.Row314MiddleFull32

/-!
# Cell-15 two-helper witnesses of `n-ad856e0d59` at the Middle and ShieldFloor ranks

Formalizes both cell-15 two-helper witnesses from `@kelvinleung`'s `n-ad856e0d59`:
1. `Cell15Form1`: `q = 13506085517 + 33059881728*m`, helpers `D` (`b243_240[11]` + `replace243_119[0]`)
   and `E` (`b2187_2058[3]` + `replace729_338[11]`), contacts `T^16 B = T^62 D`,
   `T^22 (9B-1) = T^43 E`, `T^76 (9D-1) = T^51 (9E-1)`.
2. `Cell15Form4`: `q = 223429532045 + 892616806656*m`, helpers `D` (`b243_22[0]` + `replace2187_1881[0]`)
   and `E` (`b81_19[0]` + `replace2187_2059[0]`), contacts `T^10 B = T^60 (9D-1)`,
   `T^10 (9B-1) = T^49 (9E-1)`, `T^80 D = T^69 E`.

Combines both with `Row314MiddleFourParallel.Cell15Form2.full15` (`q ≡ 818507403149 mod 892616806656`)
and `Row314CrossedH2Kept.crossed_not_kept_off_15` to discharge every cell-15 caller outside the last
two surviving `Kept` classes (`q ≡ 322609177229 mod 892616806656` and `q ≡ 699858423 mod 967458816`)
at both `Row314MiddleFootprints.weight L` and `Row314ShieldFloor.joint L`, using only original `Below`
(no size comparison between `D` and `E`), and narrows both `Row314MiddleFull32.open_steps_iff_remaining19_off32`
and `Row314MiddleFull32.open_steps_iff_suite_joint_off32`.
-/

namespace CollatzConjecture.Row314MiddleCell15TwoHelper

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

/-- Dual two-helper purchase at the original caller `B`: contacts into `9*D - 1` and `9*E - 1`
with `D` and `E` meeting in the middle. Uses only original `Below` at `B`. -/
theorem buy2_rev {W : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    {B D E i1 j1 i2 j2 i3 j3 : ℕ}
    (dpos : 0 < D) (dmod : D % 9 = 1) (dlt : W D < W B)
    (epos : 0 < E) (emod : E % 9 = 1) (elt : W E < W B)
    (h1 : shortcutStep^[i1] B = shortcutStep^[j1] (9 * D - 1))
    (h2 : shortcutStep^[i2] (9 * B - 1) = shortcutStep^[j2] (9 * E - 1))
    (h3 : shortcutStep^[i3] D = shortcutStep^[j3] E)
    (below : TriplingAgreementBelowWith W P B) : Q P B := by
  have p1 : P B ↔ P (9 * D - 1) := label_of_meet inv h1
  have p2 : P (9 * B - 1) ↔ P (9 * E - 1) := label_of_meet inv h2
  have p3 : P D ↔ P E := label_of_meet inv h3
  have qD : P D ↔ P (9 * D - 1) := below D dpos dmod dlt
  have qE : P E ↔ P (9 * E - 1) := below E epos emod elt
  exact p1.trans (qD.symm.trans (p3.trans (qE.trans p2.symm)))

end Helpers

namespace Cell15Form1
open ThreeLowPairRank (Q)
open ThreeHeightSixGateCertificates (value)
open Original54HeightOneBook (pair)
open Row314TwoFamilyIndependentFootprints (Shield CheapSix)
open Row314LocalizedFootprints (LowDonors)
open private lift from Collatz.Community.Ledger.Original54HeightOneBook
set_option exponentiation.threshold 2048
set_option maxRecDepth 100000
set_option maxHeartbeats 40000000

def b (m : ℕ) : ℕ := 509837656601811250 + 1247968747541495808 * m
def d (m : ℕ) : ℕ := 67508219406392363799676306 + 165245047968574625317650432 * m
def e (m : ℕ) : ℕ := 223544635396508242 + 547187354725515264 * m

theorem b_eq (m : ℕ) : b m = Original54Crossed.B 15 (13506085517 + 33059881728 * m) := by
  show _ = 27154738 + 37748736 * (13506085517 + 33059881728 * m)
  dsimp only [b]; ring

private theorem pair1 :
    pair 16 62 509837656601811250 67508219406392363799676306
      1247968747541495808 165245047968574625317650432 := by decide +kernel

private theorem pair2 :
    pair 22 43 (9 * 509837656601811250 - 1) 223544635396508242
      (9 * 1247968747541495808) 547187354725515264 := by decide +kernel

private theorem pair3 :
    pair 76 51 (9 * 67508219406392363799676306 - 1) (9 * 223544635396508242 - 1)
      (9 * 165245047968574625317650432) (9 * 547187354725515264) := by decide +kernel

theorem contacts (m : ℕ) :
    shortcutStep^[16] (b m) = shortcutStep^[62] (d m) ∧
    shortcutStep^[22] (9 * b m - 1) = shortcutStep^[43] (e m) ∧
    shortcutStep^[76] (9 * d m - 1) = shortcutStep^[51] (9 * e m - 1) := by
  have lin (a c : ℕ) (non : 0 < a) : 9 * (a + c * m) - 1 = (9 * a - 1) + (9 * c) * m := by
    rw [Nat.mul_add, ← Nat.mul_assoc]; omega
  dsimp only [b, d, e]
  rw [lin 509837656601811250 1247968747541495808 (by norm_num),
    lin 67508219406392363799676306 165245047968574625317650432 (by norm_num),
    lin 223544635396508242 547187354725515264 (by norm_num)]
  exact ⟨lift pair1 m, lift pair2 m, lift pair3 m⟩

def srcD (m : ℕ) : ℕ := 41718794036237956754866 + 102118292888294560628736 * m

private theorem gateD_mem : (Row314FootRank.b243_240[11]'(by decide)) ∈ Row314FootRank.b243_240 :=
  List.getElem_mem _
private theorem gateD_form :
    (Row314FootRank.b243_240[11]'(by decide)).form = ⟨3603039634, 1811939328⟩ := by decide +kernel
private theorem ticketD_mem :
    (Row314IndependentOwnOne.replace243_119[0]'(by decide)) ∈ Row314IndependentOwnOne.replace243_119 :=
  List.getElem_mem _
private theorem ticketD_form :
    (Row314IndependentOwnOne.replace243_119[0]'(by decide)).gate.form = ⟨1977778, 1327104⟩ := by
  decide +kernel

theorem srcD_cheap (m : ℕ) : CheapSix (srcD m) := by
  refine Or.inl ⟨by dsimp only [srcD]; omega, _, .breplace243_119, _, ticketD_mem,
    31435964352633972 + 76948221758275584 * m, ?_⟩
  rw [ticketD_form]; dsimp only [srcD, value]; ring

theorem edgeD (m : ℕ) : Row314CarrySix.Edge (srcD m) (d m) := by
  refine ⟨⟨2226610, 1119744⟩, _, .b243_240, _, gateD_mem,
    37257439232751374 + 91197892454252544 * m, ?_, ?_⟩
  · dsimp only [srcD, value]; ring
  · rw [gateD_form]; dsimp only [d, value]; ring

theorem legacyD (m : ℕ) : Row314RebookCompSix.LegacyH1 (d m) := by
  refine ⟨by dsimp only [d]; omega, _, .of243_240, by decide +kernel, _, gateD_mem, ?_⟩
  rw [gateD_form]; dsimp only [d]; omega

theorem shieldD (m : ℕ) : Shield (d m) :=
  .seed (.seed (Or.inl (legacyD m))) (Or.inr ⟨srcD m, srcD_cheap m, edgeD m⟩)

def srcE (m : ℕ) : ℕ := 4317072741298 + 10567230160896 * m

private theorem gateE_mem : (Row314FootRank.b2187_2058[3]'(by decide)) ∈ Row314FootRank.b2187_2058 :=
  List.getElem_mem _
private theorem gateE_form :
    (Row314FootRank.b2187_2058[3]'(by decide)).form = ⟨1012945439314, 521838526464⟩ := by
  decide +kernel
private theorem ticketE_mem :
    (Row314IndependentOwnOne.replace729_338[11]'(by decide)) ∈ Row314IndependentOwnOne.replace729_338 :=
  List.getElem_mem _
private theorem ticketE_form :
    (Row314IndependentOwnOne.replace729_338[11]'(by decide)).gate.form = ⟨11904897970, 4831838208⟩ := by
  decide +kernel

theorem srcE_cheap (m : ℕ) : CheapSix (srcE m) := by
  refine Or.inl ⟨by dsimp only [srcE]; omega, _, .breplace729_338, _, ticketE_mem,
    891 + 2187 * m, ?_⟩
  rw [ticketE_form]; dsimp only [srcE, value]; ring

theorem edgeE (m : ℕ) : Row314CarrySix.Edge (srcE m) (e m) := by
  refine ⟨⟨19561906, 10077696⟩, _, .b2187_2058, _, gateE_mem,
    428377 + 1048576 * m, ?_, ?_⟩
  · dsimp only [srcE, value]; ring
  · rw [gateE_form]; dsimp only [e, value]; ring

theorem legacyE (m : ℕ) : Row314RebookCompSix.LegacyH1 (e m) := by
  refine ⟨by dsimp only [e]; omega, _, .of2187_2058, by decide +kernel, _, gateE_mem, ?_⟩
  rw [gateE_form]; dsimp only [e]; omega

theorem shieldE (m : ℕ) : Shield (e m) :=
  .seed (.seed (Or.inl (legacyE m))) (Or.inr ⟨srcE m, srcE_cheap m, edgeE m⟩)

theorem paid {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (L m : ℕ) :
    (TriplingAgreementBelowWith (Row314MiddleFootprints.weight L) P (b m) → Q P (b m)) ∧
    (TriplingAgreementBelowWith (Row314ShieldFloor.joint L) P (b m) → Q P (b m)) := by
  have five : b m % 2304 = 2098 := by dsimp only [b]; omega
  have nr : ¬Row314OwnThreeFourFive.Raised (b m) := by
    rw [b_eq]; exact Row314MiddleCrossed2533.not_raised 15 _ (by rw [← b_eq]; exact five)
  have nf : ¬Row314StratifiedPrice.Floor LowDonors (b m) := by
    rw [b_eq]; exact Row314MiddleFourParallel.Cell15Form2.noFloor _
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
  · refine Row314MiddleFull32.buy2 inv dpos dmod ?_ epos emod ?_ h1 h2 h3
    · change ThreeRow314Price.weight L _ _ (d m) < ThreeRow314Price.weight L _ _ (b m)
      exact Row314MiddleFull19.wlt lb (by omega) (Row314MiddleFull19.live_one oneD) (by omega)
        (Row314MiddleCrossed2533.helper_fee oneD scD)
        (Row314MiddleCrossed2533.caller_fee five nr nf) sizeD
    · change ThreeRow314Price.weight L _ _ (e m) < ThreeRow314Price.weight L _ _ (b m)
      exact Row314MiddleFull19.wlt lb (by omega) (Row314MiddleFull19.live_one oneE) (by omega)
        (Row314MiddleCrossed2533.helper_fee oneE scE)
        (Row314MiddleCrossed2533.caller_fee five nr nf) sizeE
  · refine Row314MiddleFull32.buy2 inv dpos dmod ?_ epos emod ?_ h1 h2 h3
    · change ThreeRow314Price.weight L _ _ (d m) < ThreeRow314Price.weight L _ _ (b m)
      exact Row314MiddleFull19.wlt lb (by omega) (Row314MiddleFull19.live_one oneD) (by omega)
        (Row314MiddleFull19.joint_helper_fee oneD scD)
        (Row314MiddleFull19.joint_caller_fee five nr nf) sizeD
    · change ThreeRow314Price.weight L _ _ (e m) < ThreeRow314Price.weight L _ _ (b m)
      exact Row314MiddleFull19.wlt lb (by omega) (Row314MiddleFull19.live_one oneE) (by omega)
        (Row314MiddleFull19.joint_helper_fee oneE scE)
        (Row314MiddleFull19.joint_caller_fee five nr nf) sizeE

theorem full15_1 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (L m : ℕ) :
    let x := Original54Crossed.B 15 (13506085517 + 33059881728 * m)
    (TriplingAgreementBelowWith (Row314MiddleFootprints.weight L) P x → Q P x) ∧
    (TriplingAgreementBelowWith (Row314ShieldFloor.joint L) P x → Q P x) := by
  dsimp only
  rw [← b_eq]
  exact paid inv L m

end Cell15Form1

namespace Cell15Form4
open ThreeLowPairRank (Q)
open ThreeHeightSixGateCertificates (value)
open Original54HeightOneBook (pair)
open Row314TwoFamilyIndependentFootprints (Shield CheapSix)
open Row314LocalizedFootprints (LowDonors)
open private lift from Collatz.Community.Ledger.Original54HeightOneBook
set_option exponentiation.threshold 2048
set_option maxRecDepth 100000
set_option maxHeartbeats 40000000

def b (m : ℕ) : ℕ := 8434182419797399858 + 33695156183620386816 * m
def d (m : ℕ) : ℕ := 73532857479385321599378706 + 293768974166354889453600768 * m
def e (m : ℕ) : ℕ := 35904715566106114041490 + 143441881917165473366016 * m

theorem b_eq (m : ℕ) : b m = Original54Crossed.B 15 (223429532045 + 892616806656 * m) := by
  show _ = 27154738 + 37748736 * (223429532045 + 892616806656 * m)
  dsimp only [b]; ring

private theorem pair1 :
    pair 10 60 8434182419797399858 (9 * 73532857479385321599378706 - 1)
      33695156183620386816 (9 * 293768974166354889453600768) := by decide +kernel

private theorem pair2 :
    pair 10 49 (9 * 8434182419797399858 - 1) (9 * 35904715566106114041490 - 1)
      (9 * 33695156183620386816) (9 * 143441881917165473366016) := by decide +kernel

private theorem pair3 :
    pair 80 69 73532857479385321599378706 35904715566106114041490
      293768974166354889453600768 143441881917165473366016 := by decide +kernel

theorem contacts (m : ℕ) :
    shortcutStep^[10] (b m) = shortcutStep^[60] (9 * d m - 1) ∧
    shortcutStep^[10] (9 * b m - 1) = shortcutStep^[49] (9 * e m - 1) ∧
    shortcutStep^[80] (d m) = shortcutStep^[69] (e m) := by
  have lin (a c : ℕ) (non : 0 < a) : 9 * (a + c * m) - 1 = (9 * a - 1) + (9 * c) * m := by
    rw [Nat.mul_add, ← Nat.mul_assoc]; omega
  dsimp only [b, d, e]
  rw [lin 8434182419797399858 33695156183620386816 (by norm_num),
    lin 73532857479385321599378706 293768974166354889453600768 (by norm_num),
    lin 35904715566106114041490 143441881917165473366016 (by norm_num)]
  exact ⟨lift pair1 m, lift pair2 m, lift pair3 m⟩

def srcD (m : ℕ) : ℕ := 69798767060510285736910258 + 278851018446969680223535104 * m

private theorem gateD_mem : (Row314FootRank.b243_22[0]'(by decide)) ∈ Row314FootRank.b243_22 :=
  List.getElem_mem _
private theorem gateD_form :
    (Row314FootRank.b243_22[0]'(by decide)).form = ⟨1287442, 1179648⟩ := by decide +kernel
private theorem ticketD_mem :
    (Row314IndependentOwnOne.replace2187_1881[0]'(by decide)) ∈
      Row314IndependentOwnOne.replace2187_1881 :=
  List.getElem_mem _
private theorem ticketD_form :
    (Row314IndependentOwnOne.replace2187_1881[0]'(by decide)).gate.form = ⟨1123491250, 603979776⟩ := by
  decide +kernel

theorem srcD_cheap (m : ℕ) : CheapSix (srcD m) := by
  refine Or.inl ⟨by dsimp only [srcD]; omega, _, .breplace2187_1881, _, ticketD_mem,
    115564742122276433 + 461689330549653504 * m, ?_⟩
  rw [ticketD_form]; dsimp only [srcD, value]; ring

theorem edgeD (m : ℕ) : Row314CarrySix.Edge (srcD m) (d m) := by
  refine ⟨⟨1222066, 1119744⟩, _, .b243_22, _, gateD_mem,
    62334575635600892468 + 249031044995078946816 * m, ?_, ?_⟩
  · dsimp only [srcD, value]; ring
  · rw [gateD_form]; dsimp only [d, value]; ring

theorem legacyD (m : ℕ) : Row314RebookCompSix.LegacyH1 (d m) := by
  refine ⟨by dsimp only [d]; omega, _, .of243_22, by decide +kernel, _, gateD_mem, ?_⟩
  rw [gateD_form]; dsimp only [d]; omega

theorem shieldD (m : ℕ) : Shield (d m) :=
  .seed (.seed (Or.inl (legacyD m))) (Or.inr ⟨srcD m, srcD_cheap m, edgeD m⟩)

def srcE (m : ℕ) : ℕ := 20196402505934689148338 + 80686058578405578768384 * m

private theorem gateE_mem : (Row314FootRank.b81_19[0]'(by decide)) ∈ Row314FootRank.b81_19 :=
  List.getElem_mem _
private theorem gateE_form :
    (Row314FootRank.b81_19[0]'(by decide)).form = ⟨820882, 663552⟩ := by decide +kernel
private theorem ticketE_mem :
    (Row314IndependentOwnOne.replace2187_2059[0]'(by decide)) ∈
      Row314IndependentOwnOne.replace2187_2059 :=
  List.getElem_mem _
private theorem ticketE_form :
    (Row314IndependentOwnOne.replace2187_2059[0]'(by decide)).gate.form = ⟨124919218, 42467328⟩ := by
  decide +kernel

theorem srcE_cheap (m : ℕ) : CheapSix (srcE m) := by
  refine Or.inl ⟨by dsimp only [srcE]; omega, _, .breplace2187_2059, _, ticketE_mem,
    475575070462040 + 1899956092796928 * m, ?_⟩
  rw [ticketE_form]; dsimp only [srcE, value]; ring

theorem edgeE (m : ℕ) : Row314CarrySix.Edge (srcE m) (e m) := by
  refine ⟨⟨461746, 373248⟩, _, .b81_19, _, gateE_mem,
    54109874683681329 + 216172782113783808 * m, ?_, ?_⟩
  · dsimp only [srcE, value]; ring
  · rw [gateE_form]; dsimp only [e, value]; ring

theorem legacyE (m : ℕ) : Row314RebookCompSix.LegacyH1 (e m) := by
  refine ⟨by dsimp only [e]; omega, _, .of81_19, by decide +kernel, _, gateE_mem, ?_⟩
  rw [gateE_form]; dsimp only [e]; omega

theorem shieldE (m : ℕ) : Shield (e m) :=
  .seed (.seed (Or.inl (legacyE m))) (Or.inr ⟨srcE m, srcE_cheap m, edgeE m⟩)

theorem paid {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (L m : ℕ) :
    (TriplingAgreementBelowWith (Row314MiddleFootprints.weight L) P (b m) → Q P (b m)) ∧
    (TriplingAgreementBelowWith (Row314ShieldFloor.joint L) P (b m) → Q P (b m)) := by
  have five : b m % 2304 = 2098 := by dsimp only [b]; omega
  have nr : ¬Row314OwnThreeFourFive.Raised (b m) := by
    rw [b_eq]; exact Row314MiddleCrossed2533.not_raised 15 _ (by rw [← b_eq]; exact five)
  have nf : ¬Row314StratifiedPrice.Floor LowDonors (b m) := by
    rw [b_eq]; exact Row314MiddleFourParallel.Cell15Form2.noFloor _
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
  · refine buy2_rev inv dpos dmod ?_ epos emod ?_ h1 h2 h3
    · change ThreeRow314Price.weight L _ _ (d m) < ThreeRow314Price.weight L _ _ (b m)
      exact Row314MiddleFull19.wlt lb (by omega) (Row314MiddleFull19.live_one oneD) (by omega)
        (Row314MiddleCrossed2533.helper_fee oneD scD)
        (Row314MiddleCrossed2533.caller_fee five nr nf) sizeD
    · change ThreeRow314Price.weight L _ _ (e m) < ThreeRow314Price.weight L _ _ (b m)
      exact Row314MiddleFull19.wlt lb (by omega) (Row314MiddleFull19.live_one oneE) (by omega)
        (Row314MiddleCrossed2533.helper_fee oneE scE)
        (Row314MiddleCrossed2533.caller_fee five nr nf) sizeE
  · refine buy2_rev inv dpos dmod ?_ epos emod ?_ h1 h2 h3
    · change ThreeRow314Price.weight L _ _ (d m) < ThreeRow314Price.weight L _ _ (b m)
      exact Row314MiddleFull19.wlt lb (by omega) (Row314MiddleFull19.live_one oneD) (by omega)
        (Row314MiddleFull19.joint_helper_fee oneD scD)
        (Row314MiddleFull19.joint_caller_fee five nr nf) sizeD
    · change ThreeRow314Price.weight L _ _ (e m) < ThreeRow314Price.weight L _ _ (b m)
      exact Row314MiddleFull19.wlt lb (by omega) (Row314MiddleFull19.live_one oneE) (by omega)
        (Row314MiddleFull19.joint_helper_fee oneE scE)
        (Row314MiddleFull19.joint_caller_fee five nr nf) sizeE

theorem full15_4 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (L m : ℕ) :
    let x := Original54Crossed.B 15 (223429532045 + 892616806656 * m)
    (TriplingAgreementBelowWith (Row314MiddleFootprints.weight L) P x → Q P x) ∧
    (TriplingAgreementBelowWith (Row314ShieldFloor.joint L) P x → Q P x) := by
  dsimp only
  rw [← b_eq]
  exact paid inv L m

end Cell15Form4

/-! ## Cell 15 outside its last two surviving `Kept` classes -/

open Original54Crossed (B)
open Row314MiddleFootprints (Kept weight Allowed)
open Row314TwoFamilyIndependentFootprints (Shield Checked)
open Row314TariffBottom (parent Goal Sparse)
open ThreeLowPairRank (Q)

private theorem paid_of_not_kept_15_joint {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (L q : ℕ) (free : ¬Kept (B 15 q))
    (below : TriplingAgreementBelowWith (Row314ShieldFloor.joint L) P (B 15 q)) :
    Q P (B 15 q) := by
  have res : B 15 q % 2304 = 2098 := by
    change (27154738 + 37748736 * q) % 2304 = 2098; omega
  generalize B 15 q = b at res free below ⊢
  have live : ThreeRow224Price.Live b := by
    rw [show b = 2098 + 2304 * (b / 2304) by omega]
    exact Original54CrossedRank.h2live _
  obtain ⟨h, rfl, cls⟩ : ∃ h : ℕ, b = 82 + 288 * h ∧ h % 8 = 7 :=
    ⟨b / 288, by omega, by omega⟩
  exact Row314ShieldFloor.comp_five (E := Allowed) (L := L) (h := h) inv cls
    (fun k => free (Row314ShieldFloor.kept_subset k)) live below

/-- Every cell-15 caller outside the last two `Kept` classes (`322609177229 mod 892616806656`
and `699858423 mod 967458816`) is paid at the unchanged Middle weight. -/
theorem cell15_paid_off_two {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (L q : ℕ)
    (off1 : q % 892616806656 ≠ 322609177229) (off2 : q % 967458816 ≠ 699858423)
    (below : TriplingAgreementBelowWith (weight L) P (B 15 q)) : Q P (B 15 q) := by
  by_cases h1 : q % 33059881728 = 13506085517
  · rw [show q = 13506085517 + 33059881728 * (q / 33059881728) by omega] at below ⊢
    exact (Cell15Form1.full15_1 inv L (q / 33059881728)).1 below
  by_cases h4 : q % 892616806656 = 223429532045
  · rw [show q = 223429532045 + 892616806656 * (q / 892616806656) by omega] at below ⊢
    exact (Cell15Form4.full15_4 inv L (q / 892616806656)).1 below
  by_cases h2 : q % 892616806656 = 818507403149
  · rw [show q = 818507403149 + 892616806656 * (q / 892616806656) by omega] at below ⊢
    exact (Row314MiddleFourParallel.Cell15Form2.full15 inv L (q / 892616806656)).1 below
  have nk : ¬Kept (B 15 q) := Row314CrossedH2Kept.crossed_not_kept_off_15 q (by omega)
  exact CrossedKept2629.paid_of_not_kept inv L 15 q (by decide) nk below

/-- Every cell-15 caller outside the last two `Kept` classes is paid at `Row314ShieldFloor.joint L`. -/
theorem cell15_paid_off_two_joint {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (L q : ℕ)
    (off1 : q % 892616806656 ≠ 322609177229) (off2 : q % 967458816 ≠ 699858423)
    (below : TriplingAgreementBelowWith (Row314ShieldFloor.joint L) P (B 15 q)) : Q P (B 15 q) := by
  by_cases h1 : q % 33059881728 = 13506085517
  · rw [show q = 13506085517 + 33059881728 * (q / 33059881728) by omega] at below ⊢
    exact (Cell15Form1.full15_1 inv L (q / 33059881728)).2 below
  by_cases h4 : q % 892616806656 = 223429532045
  · rw [show q = 223429532045 + 892616806656 * (q / 892616806656) by omega] at below ⊢
    exact (Cell15Form4.full15_4 inv L (q / 892616806656)).2 below
  by_cases h2 : q % 892616806656 = 818507403149
  · rw [show q = 818507403149 + 892616806656 * (q / 892616806656) by omega] at below ⊢
    exact (Row314MiddleFourParallel.Cell15Form2.full15 inv L (q / 892616806656)).2 below
  have nk : ¬Kept (B 15 q) := Row314CrossedH2Kept.crossed_not_kept_off_15 q (by omega)
  exact paid_of_not_kept_15_joint inv L q nk below

/-! ## Removing `Covered15OffTwo` from the Middle and ShieldFloor criteria -/

/-- All of crossed cell 15 outside its last two surviving `Kept` classes. -/
def Covered15OffTwo (b : ℕ) : Prop :=
  ∃ q, b = B 15 q ∧ q % 892616806656 ≠ 322609177229 ∧ q % 967458816 ≠ 699858423

def Rest19And32And15 (b : ℕ) : Prop :=
  Row314MiddleFull32.Rest19And32 b ∧ ¬Covered15OffTwo b

abbrev Remaining19Off32And15 (L : ℕ) (P : ℕ → Prop) :=
  Row314CrossedCallbackReduction.SparseCallback (weight L) Shield Rest19And32And15
    Row314CompSixCuts.Six Checked P

private theorem reaches_inv (x : ℕ) : ReachesOne x ↔ ReachesOne (shortcutStep x) := by
  rw [reachesOne_iff_shortcut x, reachesOne_iff_shortcut (shortcutStep x)]
  exact (shortcutReachesOne_step_iff x).symm

theorem remaining_iff_off32_15 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (L : ℕ) :
    Row314MiddleFull32.Remaining19Off32 L P ↔ Remaining19Off32And15 L P := by
  constructor
  · intro old h mask
    apply old h
    rcases mask with one | ⟨five, r, _⟩
    · exact .inl one
    · exact .inr ⟨five, r⟩
  · intro rest h mask sp six old checked below
    by_cases hit : Covered15OffTwo (parent h)
    · obtain ⟨q, eq, o1, o2⟩ := hit
      have e2 : 82 + 288 * h = B 15 q := eq
      change Q P (82 + 288 * h)
      change TriplingAgreementBelowWith (weight L) P (82 + 288 * h) at below
      rw [e2] at below ⊢
      exact cell15_paid_off_two inv L q o1 o2 below
    refine rest h ?_ sp six old checked below
    rcases mask with one | ⟨five, r⟩
    · exact .inl one
    · exact .inr ⟨five, r, hit⟩

/-- Stacking whole cells 26, 29, 33, class 19, all of cell 32, and all of cell 15 off its last 2
`Kept` classes at the unchanged Middle weight. -/
theorem open_steps_iff_remaining_off32_15 {L : ℕ} (big : 2^77 < L) :
    (NoNontrivialCycle ∧ NoDivergentOrbit) ↔ Remaining19Off32And15 L ReachesOne :=
  (Row314MiddleFull32.open_steps_iff_remaining19_off32 big).trans
    (remaining_iff_off32_15 reaches_inv L)

theorem sparse_joint_iff_off15 {F K Extra P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (L : ℕ) :
    Sparse (Row314ShieldFloor.joint L) F K Extra P ↔
      Sparse (Row314ShieldFloor.joint L) F K
        (fun h => Extra h ∨ Covered15OffTwo (parent h)) P := by
  constructor
  · intro sp h t s x p ne
    exact sp h t s x p (fun hE => ne (Or.inl hE))
  · intro sp h t s x p ne
    by_cases hit : Covered15OffTwo (parent h)
    · obtain ⟨q, eq, o1, o2⟩ := hit
      intro below
      have e2 : 82 + 288 * h = B 15 q := eq
      change Q P (82 + 288 * h)
      change TriplingAgreementBelowWith (Row314ShieldFloor.joint L) P (82 + 288 * h) at below
      rw [e2] at below ⊢
      exact cell15_paid_off_two_joint inv L q o1 o2 below
    · exact sp h t s x p (fun hEC => hEC.elim ne hit)

/-- Unified `Row314ShieldFloor` theorem removing `Suite`, `FusedMinimal`, `RenewalCut`, all of
cell 32, and all of cell 15 off its last two `Kept` classes. -/
theorem open_steps_iff_suite_joint_off32_15 {L : ℕ} (big : 2^77 < L) :
    (NoNontrivialCycle ∧ NoDivergentOrbit) ↔
      Sparse (Row314ShieldFloor.joint L) Shield Row314ShieldFloor.Kept'
        (fun h => (((Row314ShieldFloorCuts.Suite L h ∨ Row314DriftZeroSiblings.FusedMinimal h) ∨
          Row314Floor127OpenRisk.RenewalCut h) ∨ Row314MiddleFull32.Covered32 (parent h)) ∨
          Covered15OffTwo (parent h)) ReachesOne :=
  (Row314MiddleFull32.open_steps_iff_suite_joint_off32 big).trans
    (sparse_joint_iff_off15 reaches_inv L)

#print axioms buy2_rev
#print axioms Cell15Form1.full15_1
#print axioms Cell15Form4.full15_4
#print axioms cell15_paid_off_two
#print axioms cell15_paid_off_two_joint
#print axioms open_steps_iff_remaining_off32_15
#print axioms open_steps_iff_suite_joint_off32_15

end CollatzConjecture.Row314MiddleCell15TwoHelper
