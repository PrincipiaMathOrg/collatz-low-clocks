import Collatz.Community.Ledger.Row314MiddleFull19
import Collatz.Community.Ledger.Row314CrossedH2All

namespace CollatzConjecture.Row314MiddleFourParallel.Cell32Form1
open ThreeLowPairRank (Q)
open ThreeHeightSixGateCertificates (value)
open Original54CrossedRank (Swapped)
open Original54HeightOneBook (pair)
open Row314TwoFamilyIndependentFootprints (Shield CheapSix)
open Row314LocalizedFootprints (LowDonors)
open private lift from Collatz.Community.Ledger.Original54HeightOneBook
set_option exponentiation.threshold 2048
set_option maxRecDepth 100000
set_option maxHeartbeats 40000000

def b (m : ℕ) : ℕ := 269826635010338242509106 + 552061438912436417593344*m
def d (m : ℕ) : ℕ := 3411141657414646423816018 + 6979147079584381377970176*m

theorem b_eq (m : ℕ) : b m = Original54Crossed.B 32 (1704207603 + 3486784401*m) := by
  show _ = 117780056455474 + 158329674399744*(1704207603 + 3486784401*m)
  unfold b; ring

private theorem pairs :
    pair 44 54 269826635010338242509106 3411141657414646423816018
      552061438912436417593344 6979147079584381377970176 ∧
    pair 44 54 (9*269826635010338242509106-1) (9*3411141657414646423816018-1)
      (9*552061438912436417593344) (9*6979147079584381377970176) := by decide +kernel

theorem contacts (m : ℕ) :
    shortcutStep^[44] (b m) = shortcutStep^[54] (d m) ∧
    shortcutStep^[44] (9*b m-1) = shortcutStep^[54] (9*d m-1) := by
  have e (a c : ℕ) (non : 0<a) : 9*(a+c*m)-1=(9*a-1)+(9*c)*m := by
    rw [Nat.mul_add,←Nat.mul_assoc]; omega
  unfold b d
  rw [e 269826635010338242509106 552061438912436417593344 (by norm_num),
    e 3411141657414646423816018 6979147079584381377970176 (by norm_num)]
  exact ⟨lift pairs.1 m, lift pairs.2 m⟩

/-- The companion-six source of the Edge into `d m`. -/
def src (m : ℕ) : ℕ := 2284768878476673970 + 4674604471815241728*m

private theorem gate9_mem : (Row314FootRank.b59049_6090[10]'(by decide)) ∈ Row314FootRank.b59049_6090 :=
  List.getElem_mem _
private theorem gate9_form : (Row314FootRank.b59049_6090[10]'(by decide)).form = ⟨854378482173778,406239826673664⟩ := by
  decide +kernel
private theorem ticket_mem :
    (Row314IndependentOwnOne.replace729_547[30]'(by decide)) ∈ Row314IndependentOwnOne.replace729_547 :=
  List.getElem_mem _
private theorem ticket_form :
    (Row314IndependentOwnOne.replace729_547[30]'(by decide)).gate.form = ⟨1328050,1769472⟩ := by
  decide +kernel

theorem src_cheap (m : ℕ) : CheapSix (src m) := by
  unfold CheapSix
  refine Or.inl ?_
  unfold Row314TwoFamilyIndependentOne.SixDonor
  refine ⟨by unfold src; omega, _, .breplace729_547, _, ticket_mem,
    1291215050860 + 2641807540224*m, ?_⟩
  rw [ticket_form]; unfold src value; ring

theorem edge (m : ℕ) : Row314CarrySix.Edge (src m) (d m) := by
  unfold Row314CarrySix.Edge
  refine ⟨⟨572259250,272097792⟩, _, .b59049_6090, _, gate9_mem,
    8396866660 + 17179869184*m, ?_, ?_⟩
  · unfold src value; ring
  · rw [gate9_form]; unfold d value; ring

theorem legacy (m : ℕ) : Row314RebookCompSix.LegacyH1 (d m) := by
  unfold Row314RebookCompSix.LegacyH1
  refine ⟨by unfold d; omega, _, .of59049_6090, by decide +kernel, _, gate9_mem, ?_⟩
  rw [gate9_form]; unfold d; dsimp only; omega

theorem shield (m : ℕ) : Shield (d m) :=
  .seed (.seed (Or.inl (legacy m))) (Or.inr ⟨src m, src_cheap m, edge m⟩)

theorem noFloor (q : ℕ) : ¬Row314StratifiedPrice.Floor LowDonors (Original54Crossed.B 32 q) := by
  have h : Original54Crossed.B 32 q = 117780056455474+158329674399744*q := rfl
  rw [h]
  unfold Row314StratifiedPrice.Floor Row314StratifiedPrice.Image
  rintro (low | ⟨t,eq,_⟩ | ⟨t,eq,low⟩)
  · exact Row314CrossedH2Kept.not_lowC (by decide) low
  · simp only [Row314StratifiedPrice.parent, Row314JointPrice.parent] at eq; omega
  · have hsrc : Row314StratifiedPrice.parent (4775 + 8192 * t) = 1375282 + 2359296 * t := by
      simp only [Row314StratifiedPrice.parent, Row314JointPrice.parent];omega
    rw [hsrc] at low
    exact Row314CrossedH2Kept.not_lowC (by decide) low

theorem paid {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (L m : ℕ) :
    (TriplingAgreementBelowWith (Row314MiddleFootprints.weight L) P (b m) → Q P (b m)) ∧
    (TriplingAgreementBelowWith (Row314ShieldFloor.joint L) P (b m) → Q P (b m)) := by
  have five : b m % 2304 = 2098 := by unfold b;omega
  have nr : ¬Row314OwnThreeFourFive.Raised (b m) := by
    rw [b_eq];exact Row314MiddleCrossed2533.not_raised 32 _ (by rw [←b_eq];exact five)
  have nf : ¬Row314StratifiedPrice.Floor LowDonors (b m) := by rw [b_eq];exact noFloor _
  have lb : ThreeRow224Price.Live (b m) := by
    rw [show b m=2098+2304*(b m/2304) by omega];exact Original54CrossedRank.h2live _
  have one : d m%576=82 := by unfold d;omega
  have size : 1073741824*d m<36893488147419103232*b m := by unfold d b;omega
  have dp : 0<d m := by omega
  have dr : d m%9=1 := by omega
  obtain ⟨up,low⟩:=contacts m
  have sc:=shield m
  constructor
  · refine Row314MiddleFull19.buyP inv dp dr ?_ up low
    change ThreeRow314Price.weight L _ _ (d m) < ThreeRow314Price.weight L _ _ (b m)
    exact Row314MiddleFull19.wlt lb (by omega) (Row314MiddleFull19.live_one one) (by omega)
      (Row314MiddleCrossed2533.helper_fee one sc)
      (Row314MiddleCrossed2533.caller_fee five nr nf) size
  · refine Row314MiddleFull19.buyP inv dp dr ?_ up low
    change ThreeRow314Price.weight L _ _ (d m) < ThreeRow314Price.weight L _ _ (b m)
    exact Row314MiddleFull19.wlt lb (by omega) (Row314MiddleFull19.live_one one) (by omega)
      (Row314MiddleFull19.joint_helper_fee one sc)
      (Row314MiddleFull19.joint_caller_fee five nr nf) size

theorem full32 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (L m : ℕ) :
    let x:=Original54Crossed.B 32 (1704207603+3486784401*m)
    (TriplingAgreementBelowWith (Row314MiddleFootprints.weight L) P x → Q P x) ∧
    (TriplingAgreementBelowWith (Row314ShieldFloor.joint L) P x → Q P x) := by
  dsimp only
  rw [←b_eq];exact paid inv L m
#print axioms full32
end CollatzConjecture.Row314MiddleFourParallel.Cell32Form1

namespace CollatzConjecture.Row314MiddleFourParallel.Cell32Form2
open ThreeLowPairRank (Q)
open ThreeHeightSixGateCertificates (value)
open Original54CrossedRank (Swapped)
open Original54HeightOneBook (pair)
open Row314TwoFamilyIndependentFootprints (Shield CheapSix)
open Row314LocalizedFootprints (LowDonors)
open private lift from Collatz.Community.Ledger.Original54HeightOneBook
set_option exponentiation.threshold 2048
set_option maxRecDepth 100000
set_option maxHeartbeats 40000000

def b (m : ℕ) : ℕ := 331166794889497844463922 + 552061438912436417593344*m
def d (m : ℕ) : ℕ := 4186602444035133243590482 + 6979147079584381377970176*m

theorem b_eq (m : ℕ) : b m = Original54Crossed.B 32 (2091628092 + 3486784401*m) := by
  show _ = 117780056455474 + 158329674399744*(2091628092 + 3486784401*m)
  unfold b; ring

private theorem pairs :
    pair 44 54 331166794889497844463922 4186602444035133243590482
      552061438912436417593344 6979147079584381377970176 ∧
    pair 44 54 (9*331166794889497844463922-1) (9*4186602444035133243590482-1)
      (9*552061438912436417593344) (9*6979147079584381377970176) := by decide +kernel

theorem contacts (m : ℕ) :
    shortcutStep^[44] (b m) = shortcutStep^[54] (d m) ∧
    shortcutStep^[44] (9*b m-1) = shortcutStep^[54] (9*d m-1) := by
  have e (a c : ℕ) (non : 0<a) : 9*(a+c*m)-1=(9*a-1)+(9*c)*m := by
    rw [Nat.mul_add,←Nat.mul_assoc]; omega
  unfold b d
  rw [e 331166794889497844463922 552061438912436417593344 (by norm_num),
    e 4186602444035133243590482 6979147079584381377970176 (by norm_num)]
  exact ⟨lift pairs.1 m, lift pairs.2 m⟩

/-- The companion-six source of the Edge into `d m`. -/
def src (m : ℕ) : ℕ := 2804169375345034162 + 4674604471815241728*m

private theorem gate9_mem : (Row314FootRank.b59049_52017[10]'(by decide)) ∈ Row314FootRank.b59049_52017 :=
  List.getElem_mem _
private theorem gate9_form : (Row314FootRank.b59049_52017[10]'(by decide)).form = ⟨1170342791808850,406239826673664⟩ := by
  decide +kernel
private theorem ticket_mem :
    (Row314IndependentOwnOne.replace729_547[30]'(by decide)) ∈ Row314IndependentOwnOne.replace729_547 :=
  List.getElem_mem _
private theorem ticket_form :
    (Row314IndependentOwnOne.replace729_547[30]'(by decide)).gate.form = ⟨1328050,1769472⟩ := by
  decide +kernel

theorem src_cheap (m : ℕ) : CheapSix (src m) := by
  unfold CheapSix
  refine Or.inl ?_
  unfold Row314TwoFamilyIndependentOne.SixDonor
  refine ⟨by unfold src; omega, _, .breplace729_547, _, ticket_mem,
    1584749221996 + 2641807540224*m, ?_⟩
  rw [ticket_form]; unfold src value; ring

theorem edge (m : ℕ) : Row314CarrySix.Edge (src m) (d m) := by
  unfold Row314CarrySix.Edge
  refine ⟨⟨783890866,272097792⟩, _, .b59049_52017, _, gate9_mem,
    10305741013 + 17179869184*m, ?_, ?_⟩
  · unfold src value; ring
  · rw [gate9_form]; unfold d value; ring

theorem legacy (m : ℕ) : Row314RebookCompSix.LegacyH1 (d m) := by
  unfold Row314RebookCompSix.LegacyH1
  refine ⟨by unfold d; omega, _, .of59049_52017, by decide +kernel, _, gate9_mem, ?_⟩
  rw [gate9_form]; unfold d; dsimp only; omega

theorem shield (m : ℕ) : Shield (d m) :=
  .seed (.seed (Or.inl (legacy m))) (Or.inr ⟨src m, src_cheap m, edge m⟩)

theorem noFloor (q : ℕ) : ¬Row314StratifiedPrice.Floor LowDonors (Original54Crossed.B 32 q) := by
  have h : Original54Crossed.B 32 q = 117780056455474+158329674399744*q := rfl
  rw [h]
  unfold Row314StratifiedPrice.Floor Row314StratifiedPrice.Image
  rintro (low | ⟨t,eq,_⟩ | ⟨t,eq,low⟩)
  · exact Row314CrossedH2Kept.not_lowC (by decide) low
  · simp only [Row314StratifiedPrice.parent, Row314JointPrice.parent] at eq; omega
  · have hsrc : Row314StratifiedPrice.parent (4775 + 8192 * t) = 1375282 + 2359296 * t := by
      simp only [Row314StratifiedPrice.parent, Row314JointPrice.parent];omega
    rw [hsrc] at low
    exact Row314CrossedH2Kept.not_lowC (by decide) low

theorem paid {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (L m : ℕ) :
    (TriplingAgreementBelowWith (Row314MiddleFootprints.weight L) P (b m) → Q P (b m)) ∧
    (TriplingAgreementBelowWith (Row314ShieldFloor.joint L) P (b m) → Q P (b m)) := by
  have five : b m % 2304 = 2098 := by unfold b;omega
  have nr : ¬Row314OwnThreeFourFive.Raised (b m) := by
    rw [b_eq];exact Row314MiddleCrossed2533.not_raised 32 _ (by rw [←b_eq];exact five)
  have nf : ¬Row314StratifiedPrice.Floor LowDonors (b m) := by rw [b_eq];exact noFloor _
  have lb : ThreeRow224Price.Live (b m) := by
    rw [show b m=2098+2304*(b m/2304) by omega];exact Original54CrossedRank.h2live _
  have one : d m%576=82 := by unfold d;omega
  have size : 1073741824*d m<36893488147419103232*b m := by unfold d b;omega
  have dp : 0<d m := by omega
  have dr : d m%9=1 := by omega
  obtain ⟨up,low⟩:=contacts m
  have sc:=shield m
  constructor
  · refine Row314MiddleFull19.buyP inv dp dr ?_ up low
    change ThreeRow314Price.weight L _ _ (d m) < ThreeRow314Price.weight L _ _ (b m)
    exact Row314MiddleFull19.wlt lb (by omega) (Row314MiddleFull19.live_one one) (by omega)
      (Row314MiddleCrossed2533.helper_fee one sc)
      (Row314MiddleCrossed2533.caller_fee five nr nf) size
  · refine Row314MiddleFull19.buyP inv dp dr ?_ up low
    change ThreeRow314Price.weight L _ _ (d m) < ThreeRow314Price.weight L _ _ (b m)
    exact Row314MiddleFull19.wlt lb (by omega) (Row314MiddleFull19.live_one one) (by omega)
      (Row314MiddleFull19.joint_helper_fee one sc)
      (Row314MiddleFull19.joint_caller_fee five nr nf) size

theorem full32 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (L m : ℕ) :
    let x:=Original54Crossed.B 32 (2091628092+3486784401*m)
    (TriplingAgreementBelowWith (Row314MiddleFootprints.weight L) P x → Q P x) ∧
    (TriplingAgreementBelowWith (Row314ShieldFloor.joint L) P x → Q P x) := by
  dsimp only
  rw [←b_eq];exact paid inv L m
#print axioms full32
end CollatzConjecture.Row314MiddleFourParallel.Cell32Form2

namespace CollatzConjecture.Row314MiddleFourParallel.Cell32Form3
open ThreeLowPairRank (Q)
open ThreeHeightSixGateCertificates (value)
open Original54CrossedRank (Swapped)
open Original54HeightOneBook (pair)
open Row314TwoFamilyIndependentFootprints (Shield CheapSix)
open Row314LocalizedFootprints (LowDonors)
open private lift from Collatz.Community.Ledger.Original54HeightOneBook
set_option exponentiation.threshold 2048
set_option maxRecDepth 100000
set_option maxHeartbeats 40000000

def b (m : ℕ) : ℕ := 453847114647817048373554 + 552061438912436417593344*m
def d (m : ℕ) : ℕ := 5737524017276106883139410 + 6979147079584381377970176*m

theorem b_eq (m : ℕ) : b m = Original54Crossed.B 32 (2866469070 + 3486784401*m) := by
  show _ = 117780056455474 + 158329674399744*(2866469070 + 3486784401*m)
  unfold b; ring

private theorem pairs :
    pair 44 54 453847114647817048373554 5737524017276106883139410
      552061438912436417593344 6979147079584381377970176 ∧
    pair 44 54 (9*453847114647817048373554-1) (9*5737524017276106883139410-1)
      (9*552061438912436417593344) (9*6979147079584381377970176) := by decide +kernel

theorem contacts (m : ℕ) :
    shortcutStep^[44] (b m) = shortcutStep^[54] (d m) ∧
    shortcutStep^[44] (9*b m-1) = shortcutStep^[54] (9*d m-1) := by
  have e (a c : ℕ) (non : 0<a) : 9*(a+c*m)-1=(9*a-1)+(9*c)*m := by
    rw [Nat.mul_add,←Nat.mul_assoc]; omega
  unfold b d
  rw [e 453847114647817048373554 552061438912436417593344 (by norm_num),
    e 5737524017276106883139410 6979147079584381377970176 (by norm_num)]
  exact ⟨lift pairs.1 m, lift pairs.2 m⟩

/-- The companion-six source of the Edge into `d m`. -/
def src (m : ℕ) : ℕ := 3842970369081754546 + 4674604471815241728*m

private theorem gate9_mem : (Row314FootRank.b59049_25773[10]'(by decide)) ∈ Row314FootRank.b59049_25773 :=
  List.getElem_mem _
private theorem gate9_form : (Row314FootRank.b59049_25773[10]'(by decide)).form = ⟨989791757731666,406239826673664⟩ := by
  decide +kernel
private theorem ticket_mem :
    (Row314IndependentOwnOne.replace729_547[30]'(by decide)) ∈ Row314IndependentOwnOne.replace729_547 :=
  List.getElem_mem _
private theorem ticket_form :
    (Row314IndependentOwnOne.replace729_547[30]'(by decide)).gate.form = ⟨1328050,1769472⟩ := by
  decide +kernel

theorem src_cheap (m : ℕ) : CheapSix (src m) := by
  unfold CheapSix
  refine Or.inl ?_
  unfold Row314TwoFamilyIndependentOne.SixDonor
  refine ⟨by unfold src; omega, _, .breplace729_547, _, ticket_mem,
    2171817564268 + 2641807540224*m, ?_⟩
  rw [ticket_form]; unfold src value; ring

theorem edge (m : ℕ) : Row314CarrySix.Edge (src m) (d m) := by
  unfold Row314CarrySix.Edge
  refine ⟨⟨662958514,272097792⟩, _, .b59049_25773, _, gate9_mem,
    14123489721 + 17179869184*m, ?_, ?_⟩
  · unfold src value; ring
  · rw [gate9_form]; unfold d value; ring

theorem legacy (m : ℕ) : Row314RebookCompSix.LegacyH1 (d m) := by
  unfold Row314RebookCompSix.LegacyH1
  refine ⟨by unfold d; omega, _, .of59049_25773, by decide +kernel, _, gate9_mem, ?_⟩
  rw [gate9_form]; unfold d; dsimp only; omega

theorem shield (m : ℕ) : Shield (d m) :=
  .seed (.seed (Or.inl (legacy m))) (Or.inr ⟨src m, src_cheap m, edge m⟩)

theorem noFloor (q : ℕ) : ¬Row314StratifiedPrice.Floor LowDonors (Original54Crossed.B 32 q) := by
  have h : Original54Crossed.B 32 q = 117780056455474+158329674399744*q := rfl
  rw [h]
  unfold Row314StratifiedPrice.Floor Row314StratifiedPrice.Image
  rintro (low | ⟨t,eq,_⟩ | ⟨t,eq,low⟩)
  · exact Row314CrossedH2Kept.not_lowC (by decide) low
  · simp only [Row314StratifiedPrice.parent, Row314JointPrice.parent] at eq; omega
  · have hsrc : Row314StratifiedPrice.parent (4775 + 8192 * t) = 1375282 + 2359296 * t := by
      simp only [Row314StratifiedPrice.parent, Row314JointPrice.parent];omega
    rw [hsrc] at low
    exact Row314CrossedH2Kept.not_lowC (by decide) low

theorem paid {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (L m : ℕ) :
    (TriplingAgreementBelowWith (Row314MiddleFootprints.weight L) P (b m) → Q P (b m)) ∧
    (TriplingAgreementBelowWith (Row314ShieldFloor.joint L) P (b m) → Q P (b m)) := by
  have five : b m % 2304 = 2098 := by unfold b;omega
  have nr : ¬Row314OwnThreeFourFive.Raised (b m) := by
    rw [b_eq];exact Row314MiddleCrossed2533.not_raised 32 _ (by rw [←b_eq];exact five)
  have nf : ¬Row314StratifiedPrice.Floor LowDonors (b m) := by rw [b_eq];exact noFloor _
  have lb : ThreeRow224Price.Live (b m) := by
    rw [show b m=2098+2304*(b m/2304) by omega];exact Original54CrossedRank.h2live _
  have one : d m%576=82 := by unfold d;omega
  have size : 1073741824*d m<36893488147419103232*b m := by unfold d b;omega
  have dp : 0<d m := by omega
  have dr : d m%9=1 := by omega
  obtain ⟨up,low⟩:=contacts m
  have sc:=shield m
  constructor
  · refine Row314MiddleFull19.buyP inv dp dr ?_ up low
    change ThreeRow314Price.weight L _ _ (d m) < ThreeRow314Price.weight L _ _ (b m)
    exact Row314MiddleFull19.wlt lb (by omega) (Row314MiddleFull19.live_one one) (by omega)
      (Row314MiddleCrossed2533.helper_fee one sc)
      (Row314MiddleCrossed2533.caller_fee five nr nf) size
  · refine Row314MiddleFull19.buyP inv dp dr ?_ up low
    change ThreeRow314Price.weight L _ _ (d m) < ThreeRow314Price.weight L _ _ (b m)
    exact Row314MiddleFull19.wlt lb (by omega) (Row314MiddleFull19.live_one one) (by omega)
      (Row314MiddleFull19.joint_helper_fee one sc)
      (Row314MiddleFull19.joint_caller_fee five nr nf) size

theorem full32 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (L m : ℕ) :
    let x:=Original54Crossed.B 32 (2866469070+3486784401*m)
    (TriplingAgreementBelowWith (Row314MiddleFootprints.weight L) P x → Q P x) ∧
    (TriplingAgreementBelowWith (Row314ShieldFloor.joint L) P x → Q P x) := by
  dsimp only
  rw [←b_eq];exact paid inv L m
#print axioms full32
end CollatzConjecture.Row314MiddleFourParallel.Cell32Form3

namespace CollatzConjecture.Row314MiddleFourParallel.Cell15Form2
open ThreeLowPairRank (Q)
open ThreeHeightSixGateCertificates (value)
open Original54CrossedRank (Swapped)
open Original54HeightOneBook (pair)
open Row314TwoFamilyIndependentFootprints (Shield CheapSix)
open Row314LocalizedFootprints (LowDonors)
open private lift from Collatz.Community.Ledger.Original54HeightOneBook
set_option exponentiation.threshold 2048
set_option maxRecDepth 100000
set_option maxHeartbeats 40000000

def b (m : ℕ) : ℕ := 30897619875544324402 + 33695156183620386816*m
def d (m : ℕ) : ℕ := 159631905337454961697492882 + 174085318024506601157689344*m

theorem b_eq (m : ℕ) : b m = Original54Crossed.B 15 (818507403149 + 892616806656*m) := by
  show _ = 27154738 + 37748736*(818507403149 + 892616806656*m)
  unfold b; ring

private theorem pairs :
    pair 0 54 30897619875544324402 159631905337454961697492882
      33695156183620386816 174085318024506601157689344 ∧
    pair 0 54 (9*30897619875544324402-1) (9*159631905337454961697492882-1)
      (9*33695156183620386816) (9*174085318024506601157689344) := by decide +kernel

theorem contacts (m : ℕ) :
    shortcutStep^[0] (b m) = shortcutStep^[54] (d m) ∧
    shortcutStep^[0] (9*b m-1) = shortcutStep^[54] (9*d m-1) := by
  have e (a c : ℕ) (non : 0<a) : 9*(a+c*m)-1=(9*a-1)+(9*c)*m := by
    rw [Nat.mul_add,←Nat.mul_assoc]; omega
  unfold b d
  rw [e 30897619875544324402 33695156183620386816 (by norm_num),
    e 159631905337454961697492882 174085318024506601157689344 (by norm_num)]
  exact ⟨lift pairs.1 m, lift pairs.2 m⟩

/-- The companion-six source of the Edge into `d m`. -/
def src (m : ℕ) : ℕ := 37881399411134331730948018 + 41311261992143656329412608*m

private theorem gate9_mem : (Row314FootRank.b243_27[0]'(by decide)) ∈ Row314FootRank.b243_27 :=
  List.getElem_mem _
private theorem gate9_form : (Row314FootRank.b243_27[0]'(by decide)).form = ⟨5246866,4718592⟩ := by
  decide +kernel
private theorem ticket_mem :
    (Row314IndependentOwnOne.replace729_578[0]'(by decide)) ∈ Row314IndependentOwnOne.replace729_578 :=
  List.getElem_mem _
private theorem ticket_form :
    (Row314IndependentOwnOne.replace729_578[0]'(by decide)).gate.form = ⟨541487026,301989888⟩ := by
  decide +kernel

theorem src_cheap (m : ℕ) : CheapSix (src m) := by
  unfold CheapSix
  refine Or.inl ?_
  unfold Row314TwoFamilyIndependentOne.SixDonor
  refine ⟨by unfold src; omega, _, .breplace729_578, _, ticket_mem,
    125439297527519634 + 136796838681378816*m, ?_⟩
  rw [ticket_form]; unfold src value; ring

theorem edge (m : ℕ) : Row314CarrySix.Edge (src m) (d m) := by
  unfold Row314CarrySix.Edge
  refine ⟨⟨1245106,1119744⟩, _, .b243_27, _, gate9_mem,
    33830410710961015848 + 36893488147419103232*m, ?_, ?_⟩
  · unfold src value; ring
  · rw [gate9_form]; unfold d value; ring

theorem legacy (m : ℕ) : Row314RebookCompSix.LegacyH1 (d m) := by
  unfold Row314RebookCompSix.LegacyH1
  refine ⟨by unfold d; omega, _, .of243_27, by decide +kernel, _, gate9_mem, ?_⟩
  rw [gate9_form]; unfold d; dsimp only; omega

theorem shield (m : ℕ) : Shield (d m) :=
  .seed (.seed (Or.inl (legacy m))) (Or.inr ⟨src m, src_cheap m, edge m⟩)

theorem noFloor (q : ℕ) : ¬Row314StratifiedPrice.Floor LowDonors (Original54Crossed.B 15 q) := by
  have h : Original54Crossed.B 15 q = 27154738+37748736*q := rfl
  rw [h]
  unfold Row314StratifiedPrice.Floor Row314StratifiedPrice.Image
  rintro (low | ⟨t,eq,_⟩ | ⟨t,eq,low⟩)
  · exact Row314CrossedH2Kept.not_lowC (by decide) low
  · simp only [Row314StratifiedPrice.parent, Row314JointPrice.parent] at eq; omega
  · have hsrc : Row314StratifiedPrice.parent (4775 + 8192 * t) = 1375282 + 2359296 * t := by
      simp only [Row314StratifiedPrice.parent, Row314JointPrice.parent];omega
    rw [hsrc] at low
    exact Row314CrossedH2Kept.not_lowC (by decide) low

theorem paid {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (L m : ℕ) :
    (TriplingAgreementBelowWith (Row314MiddleFootprints.weight L) P (b m) → Q P (b m)) ∧
    (TriplingAgreementBelowWith (Row314ShieldFloor.joint L) P (b m) → Q P (b m)) := by
  have five : b m % 2304 = 2098 := by unfold b;omega
  have nr : ¬Row314OwnThreeFourFive.Raised (b m) := by
    rw [b_eq];exact Row314MiddleCrossed2533.not_raised 15 _ (by rw [←b_eq];exact five)
  have nf : ¬Row314StratifiedPrice.Floor LowDonors (b m) := by rw [b_eq];exact noFloor _
  have lb : ThreeRow224Price.Live (b m) := by
    rw [show b m=2098+2304*(b m/2304) by omega];exact Original54CrossedRank.h2live _
  have one : d m%576=82 := by unfold d;omega
  have size : 1073741824*d m<36893488147419103232*b m := by unfold d b;omega
  have dp : 0<d m := by omega
  have dr : d m%9=1 := by omega
  obtain ⟨up,low⟩:=contacts m
  have sc:=shield m
  constructor
  · refine Row314MiddleFull19.buyP inv dp dr ?_ up low
    change ThreeRow314Price.weight L _ _ (d m) < ThreeRow314Price.weight L _ _ (b m)
    exact Row314MiddleFull19.wlt lb (by omega) (Row314MiddleFull19.live_one one) (by omega)
      (Row314MiddleCrossed2533.helper_fee one sc)
      (Row314MiddleCrossed2533.caller_fee five nr nf) size
  · refine Row314MiddleFull19.buyP inv dp dr ?_ up low
    change ThreeRow314Price.weight L _ _ (d m) < ThreeRow314Price.weight L _ _ (b m)
    exact Row314MiddleFull19.wlt lb (by omega) (Row314MiddleFull19.live_one one) (by omega)
      (Row314MiddleFull19.joint_helper_fee one sc)
      (Row314MiddleFull19.joint_caller_fee five nr nf) size

theorem full15 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (L m : ℕ) :
    let x:=Original54Crossed.B 15 (818507403149+892616806656*m)
    (TriplingAgreementBelowWith (Row314MiddleFootprints.weight L) P x → Q P x) ∧
    (TriplingAgreementBelowWith (Row314ShieldFloor.joint L) P x → Q P x) := by
  dsimp only
  rw [←b_eq];exact paid inv L m
#print axioms full15
end CollatzConjecture.Row314MiddleFourParallel.Cell15Form2
