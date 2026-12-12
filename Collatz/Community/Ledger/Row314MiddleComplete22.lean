import Collatz.Community.Ledger.Row314MiddleFull19
import Collatz.Community.Ledger.Row314CrossedH2All

namespace CollatzConjecture.Row314MiddleComplete22.Part3r0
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

def b (m : ℕ) : ℕ := 3041349011403038002 + 9983749980331966464*m
def d (m : ℕ) : ℕ := 954568753875005830759278226 + 3133535724441118820838408192*m

theorem b_eq (m : ℕ) : b m = Original54Crossed.B 22 (39339958 + 129140163*m) := by
  show _ = 16754793778 + 77309411328*(39339958 + 129140163*m)
  unfold b; ring

private theorem pairs :
    pair 33 85 3041349011403038002 954568753875005830759278226
      9983749980331966464 3133535724441118820838408192 ∧
    pair 20 72 (9*3041349011403038002-1) (9*954568753875005830759278226-1)
      (9*9983749980331966464) (9*3133535724441118820838408192) := by decide +kernel

theorem contacts (m : ℕ) :
    shortcutStep^[33] (b m) = shortcutStep^[85] (d m) ∧
    shortcutStep^[20] (9*b m-1) = shortcutStep^[72] (9*d m-1) := by
  have e (a c : ℕ) (non : 0<a) : 9*(a+c*m)-1=(9*a-1)+(9*c)*m := by
    rw [Nat.mul_add,←Nat.mul_assoc]; omega
  unfold b d
  rw [e 3041349011403038002 9983749980331966464 (by norm_num),
    e 954568753875005830759278226 3133535724441118820838408192 (by norm_num)]
  exact ⟨lift pairs.1 m, lift pairs.2 m⟩

/-- The companion-six source of the Edge into `d m`. -/
def src (m : ℕ) : ℕ := 536944924054690779802094002 + 1762613844998129336721604608*m

private theorem gate9_mem : (Row314FootRank.b81_37[0]'(by decide)) ∈ Row314FootRank.b81_37 :=
  List.getElem_mem _
private theorem gate9_form : (Row314FootRank.b81_37[0]'(by decide)).form = ⟨968338,663552⟩ := by
  decide +kernel
private theorem ticket_mem :
    (Row314JointOwnOne.tickets243_229[0]'(by decide)) ∈ Row314JointOwnOne.tickets243_229 :=
  List.getElem_mem _
private theorem ticket_form :
    (Row314JointOwnOne.tickets243_229[0]'(by decide)).gate.form = ⟨18336178,9437184⟩ := by
  decide +kernel

theorem src_cheap (m : ℕ) : CheapSix (src m) := by
  unfold CheapSix
  refine Or.inl ?_
  unfold Row314TwoFamilyIndependentOne.SixDonor
  refine ⟨by unfold src; omega, _, .btickets243_229, _, ticket_mem,
    56896731488407005711 + 186773283746309210112*m, ?_⟩
  rw [ticket_form]; unfold src value; ring

theorem edge (m : ℕ) : Row314CarrySix.Edge (src m) (d m) := by
  unfold Row314CarrySix.Edge
  refine ⟨⟨544690,373248⟩, _, .b81_37, _, gate9_mem,
    1438574149237747502469 + 4722366482869645213696*m, ?_, ?_⟩
  · unfold src value; ring
  · rw [gate9_form]; unfold d value; ring

theorem legacy (m : ℕ) : Row314RebookCompSix.LegacyH1 (d m) := by
  unfold Row314RebookCompSix.LegacyH1
  refine ⟨by unfold d; omega, _, .of81_37, by decide +kernel, _, gate9_mem, ?_⟩
  rw [gate9_form]; unfold d; dsimp only; omega

theorem shield (m : ℕ) : Shield (d m) :=
  .seed (.seed (Or.inl (legacy m))) (Or.inr ⟨src m, src_cheap m, edge m⟩)

theorem noFloor (q : ℕ) : ¬Row314StratifiedPrice.Floor LowDonors (Original54Crossed.B 22 q) := by
  have h : Original54Crossed.B 22 q = 16754793778+77309411328*q := rfl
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
    rw [b_eq];exact Row314MiddleCrossed2533.not_raised 22 _ (by rw [←b_eq];exact five)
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

theorem full22 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (L m : ℕ) :
    let x:=Original54Crossed.B 22 (39339958+129140163*m)
    (TriplingAgreementBelowWith (Row314MiddleFootprints.weight L) P x → Q P x) ∧
    (TriplingAgreementBelowWith (Row314ShieldFloor.joint L) P x → Q P x) := by
  dsimp only
  rw [←b_eq];exact paid inv L m
#print axioms full22
end CollatzConjecture.Row314MiddleComplete22.Part3r0

namespace CollatzConjecture.Row314MiddleComplete22.Part3r1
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

def b (m : ℕ) : ℕ := 6369265671513693490 + 9983749980331966464*m
def d (m : ℕ) : ℕ := 1999080662022045437705414290 + 3133535724441118820838408192*m

theorem b_eq (m : ℕ) : b m = Original54Crossed.B 22 (82386679 + 129140163*m) := by
  show _ = 16754793778 + 77309411328*(82386679 + 129140163*m)
  unfold b; ring

private theorem pairs :
    pair 33 85 6369265671513693490 1999080662022045437705414290
      9983749980331966464 3133535724441118820838408192 ∧
    pair 20 72 (9*6369265671513693490-1) (9*1999080662022045437705414290-1)
      (9*9983749980331966464) (9*3133535724441118820838408192) := by decide +kernel

theorem contacts (m : ℕ) :
    shortcutStep^[33] (b m) = shortcutStep^[85] (d m) ∧
    shortcutStep^[20] (9*b m-1) = shortcutStep^[72] (9*d m-1) := by
  have e (a c : ℕ) (non : 0<a) : 9*(a+c*m)-1=(9*a-1)+(9*c)*m := by
    rw [Nat.mul_add,←Nat.mul_assoc]; omega
  unfold b d
  rw [e 6369265671513693490 9983749980331966464 (by norm_num),
    e 1999080662022045437705414290 3133535724441118820838408192 (by norm_num)]
  exact ⟨lift pairs.1 m, lift pairs.2 m⟩

/-- The companion-six source of the Edge into `d m`. -/
def src (m : ℕ) : ℕ := 1124482872387400558709295538 + 1762613844998129336721604608*m

private theorem gate9_mem : (Row314FootRank.b81_64[0]'(by decide)) ∈ Row314FootRank.b81_64 :=
  List.getElem_mem _
private theorem gate9_form : (Row314FootRank.b81_64[0]'(by decide)).form = ⟨1189522,663552⟩ := by
  decide +kernel
private theorem ticket_mem :
    (Row314JointOwnOne.tickets243_229[0]'(by decide)) ∈ Row314JointOwnOne.tickets243_229 :=
  List.getElem_mem _
private theorem ticket_form :
    (Row314JointOwnOne.tickets243_229[0]'(by decide)).gate.form = ⟨18336178,9437184⟩ := by
  decide +kernel

theorem src_cheap (m : ℕ) : CheapSix (src m) := by
  unfold CheapSix
  refine Or.inl ?_
  unfold Row314TwoFamilyIndependentOne.SixDonor
  refine ⟨by unfold src; omega, _, .btickets243_229, _, ticket_mem,
    119154492737176742415 + 186773283746309210112*m, ?_⟩
  rw [ticket_form]; unfold src value; ring

theorem edge (m : ℕ) : Row314CarrySix.Edge (src m) (d m) := by
  unfold Row314CarrySix.Edge
  refine ⟨⟨669106,373248⟩, _, .b81_64, _, gate9_mem,
    3012696310194295907034 + 4722366482869645213696*m, ?_, ?_⟩
  · unfold src value; ring
  · rw [gate9_form]; unfold d value; ring

theorem legacy (m : ℕ) : Row314RebookCompSix.LegacyH1 (d m) := by
  unfold Row314RebookCompSix.LegacyH1
  refine ⟨by unfold d; omega, _, .of81_64, by decide +kernel, _, gate9_mem, ?_⟩
  rw [gate9_form]; unfold d; dsimp only; omega

theorem shield (m : ℕ) : Shield (d m) :=
  .seed (.seed (Or.inl (legacy m))) (Or.inr ⟨src m, src_cheap m, edge m⟩)

theorem noFloor (q : ℕ) : ¬Row314StratifiedPrice.Floor LowDonors (Original54Crossed.B 22 q) := by
  have h : Original54Crossed.B 22 q = 16754793778+77309411328*q := rfl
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
    rw [b_eq];exact Row314MiddleCrossed2533.not_raised 22 _ (by rw [←b_eq];exact five)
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

theorem full22 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (L m : ℕ) :
    let x:=Original54Crossed.B 22 (82386679+129140163*m)
    (TriplingAgreementBelowWith (Row314MiddleFootprints.weight L) P x → Q P x) ∧
    (TriplingAgreementBelowWith (Row314ShieldFloor.joint L) P x → Q P x) := by
  dsimp only
  rw [←b_eq];exact paid inv L m
#print axioms full22
end CollatzConjecture.Row314MiddleComplete22.Part3r1

namespace CollatzConjecture.Row314MiddleComplete22.Part9r2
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

def b (m : ℕ) : ℕ := 9697182331624348978 + 29951249940995899392*m
def d (m : ℕ) : ℕ := 3043592570169085044651550354 + 9400607173323356462515224576*m

theorem b_eq (m : ℕ) : b m = Original54Crossed.B 22 (125433400 + 387420489*m) := by
  show _ = 16754793778 + 77309411328*(125433400 + 387420489*m)
  unfold b; ring

private theorem pairs :
    pair 33 85 9697182331624348978 3043592570169085044651550354
      29951249940995899392 9400607173323356462515224576 ∧
    pair 20 72 (9*9697182331624348978-1) (9*3043592570169085044651550354-1)
      (9*29951249940995899392) (9*9400607173323356462515224576) := by decide +kernel

theorem contacts (m : ℕ) :
    shortcutStep^[33] (b m) = shortcutStep^[85] (d m) ∧
    shortcutStep^[20] (9*b m-1) = shortcutStep^[72] (9*d m-1) := by
  have e (a c : ℕ) (non : 0<a) : 9*(a+c*m)-1=(9*a-1)+(9*c)*m := by
    rw [Nat.mul_add,←Nat.mul_assoc]; omega
  unfold b d
  rw [e 9697182331624348978 29951249940995899392 (by norm_num),
    e 3043592570169085044651550354 9400607173323356462515224576 (by norm_num)]
  exact ⟨lift pairs.1 m, lift pairs.2 m⟩

/-- The companion-six source of the Edge into `d m`. -/
def src (m : ℕ) : ℕ := 1712020820720110337616497074 + 5287841534994388010164813824*m

private theorem gate9_mem : (Row314FootRank.b243_172[0]'(by decide)) ∈ Row314FootRank.b243_172 :=
  List.getElem_mem _
private theorem gate9_form : (Row314FootRank.b243_172[0]'(by decide)).form = ⟨3401362,1990656⟩ := by
  decide +kernel
private theorem ticket_mem :
    (Row314JointOwnOne.tickets243_229[0]'(by decide)) ∈ Row314JointOwnOne.tickets243_229 :=
  List.getElem_mem _
private theorem ticket_form :
    (Row314JointOwnOne.tickets243_229[0]'(by decide)).gate.form = ⟨18336178,9437184⟩ := by
  decide +kernel

theorem src_cheap (m : ℕ) : CheapSix (src m) := by
  unfold CheapSix
  refine Or.inl ?_
  unfold Row314TwoFamilyIndependentOne.SixDonor
  refine ⟨by unfold src; omega, _, .btickets243_229, _, ticket_mem,
    181412253985946479119 + 560319851238927630336*m, ?_⟩
  rw [ticket_form]; unfold src value; ring

theorem edge (m : ℕ) : Row314CarrySix.Edge (src m) (d m) := by
  unfold Row314CarrySix.Edge
  refine ⟨⟨1913266,1119744⟩, _, .b243_172, _, gate9_mem,
    1528939490383614770532 + 4722366482869645213696*m, ?_, ?_⟩
  · unfold src value; ring
  · rw [gate9_form]; unfold d value; ring

theorem legacy (m : ℕ) : Row314RebookCompSix.LegacyH1 (d m) := by
  unfold Row314RebookCompSix.LegacyH1
  refine ⟨by unfold d; omega, _, .of243_172, by decide +kernel, _, gate9_mem, ?_⟩
  rw [gate9_form]; unfold d; dsimp only; omega

theorem shield (m : ℕ) : Shield (d m) :=
  .seed (.seed (Or.inl (legacy m))) (Or.inr ⟨src m, src_cheap m, edge m⟩)

theorem noFloor (q : ℕ) : ¬Row314StratifiedPrice.Floor LowDonors (Original54Crossed.B 22 q) := by
  have h : Original54Crossed.B 22 q = 16754793778+77309411328*q := rfl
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
    rw [b_eq];exact Row314MiddleCrossed2533.not_raised 22 _ (by rw [←b_eq];exact five)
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

theorem full22 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (L m : ℕ) :
    let x:=Original54Crossed.B 22 (125433400+387420489*m)
    (TriplingAgreementBelowWith (Row314MiddleFootprints.weight L) P x → Q P x) ∧
    (TriplingAgreementBelowWith (Row314ShieldFloor.joint L) P x → Q P x) := by
  dsimp only
  rw [←b_eq];exact paid inv L m
#print axioms full22
end CollatzConjecture.Row314MiddleComplete22.Part9r2

namespace CollatzConjecture.Row314MiddleComplete22.Part9r8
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

def b (m : ℕ) : ℕ := 29664682292288281906 + 29951249940995899392*m
def d (m : ℕ) : ℕ := 775888668254276890436699794 + 783383931110279705209602048*m

theorem b_eq (m : ℕ) : b m = Original54Crossed.B 22 (383713726 + 387420489*m) := by
  show _ = 16754793778 + 77309411328*(383713726 + 387420489*m)
  unfold b; ring

private theorem pairs :
    pair 22 72 (9*29664682292288281906-1) 775888668254276890436699794
      (9*29951249940995899392) 783383931110279705209602048 ∧
    pair 33 83 29664682292288281906 (9*775888668254276890436699794-1)
      29951249940995899392 (9*783383931110279705209602048) := by decide +kernel

theorem contacts (m : ℕ) :
    shortcutStep^[22] (9*b m-1) = shortcutStep^[72] (d m) ∧
    shortcutStep^[33] (b m) = shortcutStep^[83] (9*d m-1) := by
  have e (a c : ℕ) (non : 0<a) : 9*(a+c*m)-1=(9*a-1)+(9*c)*m := by
    rw [Nat.mul_add,←Nat.mul_assoc]; omega
  unfold b d
  rw [e 29664682292288281906 29951249940995899392 (by norm_num),
    e 775888668254276890436699794 783383931110279705209602048 (by norm_num)]
  exact ⟨lift pairs.1 m, lift pairs.2 m⟩

/-- The companion-six source of the Edge into `d m`. -/
def src (m : ℕ) : ℕ := 436437375893030750870643634 + 440653461249532334180401152*m

private theorem gate9_mem : (Row314FootRank.b81_37[0]'(by decide)) ∈ Row314FootRank.b81_37 :=
  List.getElem_mem _
private theorem gate9_form : (Row314FootRank.b81_37[0]'(by decide)).form = ⟨968338,663552⟩ := by
  decide +kernel
private theorem ticket_mem :
    (Row314IndependentOwnOne.replace729_270[10]'(by decide)) ∈ Row314IndependentOwnOne.replace729_270 :=
  List.getElem_mem _
private theorem ticket_form :
    (Row314IndependentOwnOne.replace729_270[10]'(by decide)).gate.form = ⟨523838386,382205952⟩ := by
  decide +kernel

theorem src_cheap (m : ℕ) : CheapSix (src m) := by
  unfold CheapSix
  refine Or.inl ?_
  unfold Row314TwoFamilyIndependentOne.SixDonor
  refine ⟨by unfold src; omega, _, .breplace729_270, _, ticket_mem,
    1141890579174001849 + 1152921504606846976*m, ?_⟩
  rw [ticket_form]; unfold src value; ring

theorem edge (m : ℕ) : Row314CarrySix.Edge (src m) (d m) := by
  unfold Row314CarrySix.Edge
  refine ⟨⟨544690,373248⟩, _, .b81_37, _, gate9_mem,
    1169295953074177894778 + 1180591620717411303424*m, ?_, ?_⟩
  · unfold src value; ring
  · rw [gate9_form]; unfold d value; ring

theorem legacy (m : ℕ) : Row314RebookCompSix.LegacyH1 (d m) := by
  unfold Row314RebookCompSix.LegacyH1
  refine ⟨by unfold d; omega, _, .of81_37, by decide +kernel, _, gate9_mem, ?_⟩
  rw [gate9_form]; unfold d; dsimp only; omega

theorem shield (m : ℕ) : Shield (d m) :=
  .seed (.seed (Or.inl (legacy m))) (Or.inr ⟨src m, src_cheap m, edge m⟩)

theorem noFloor (q : ℕ) : ¬Row314StratifiedPrice.Floor LowDonors (Original54Crossed.B 22 q) := by
  have h : Original54Crossed.B 22 q = 16754793778+77309411328*q := rfl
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
    rw [b_eq];exact Row314MiddleCrossed2533.not_raised 22 _ (by rw [←b_eq];exact five)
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
  · refine Row314MiddleFull19.buyX inv dp dr ?_ up low
    change ThreeRow314Price.weight L _ _ (d m) < ThreeRow314Price.weight L _ _ (b m)
    exact Row314MiddleFull19.wlt lb (by omega) (Row314MiddleFull19.live_one one) (by omega)
      (Row314MiddleCrossed2533.helper_fee one sc)
      (Row314MiddleCrossed2533.caller_fee five nr nf) size
  · refine Row314MiddleFull19.buyX inv dp dr ?_ up low
    change ThreeRow314Price.weight L _ _ (d m) < ThreeRow314Price.weight L _ _ (b m)
    exact Row314MiddleFull19.wlt lb (by omega) (Row314MiddleFull19.live_one one) (by omega)
      (Row314MiddleFull19.joint_helper_fee one sc)
      (Row314MiddleFull19.joint_caller_fee five nr nf) size

theorem full22 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (L m : ℕ) :
    let x:=Original54Crossed.B 22 (383713726+387420489*m)
    (TriplingAgreementBelowWith (Row314MiddleFootprints.weight L) P x → Q P x) ∧
    (TriplingAgreementBelowWith (Row314ShieldFloor.joint L) P x → Q P x) := by
  dsimp only
  rw [←b_eq];exact paid inv L m
#print axioms full22
end CollatzConjecture.Row314MiddleComplete22.Part9r8

namespace CollatzConjecture.Row314MiddleComplete22.Part9r5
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

def b (m : ℕ) : ℕ := 19680932311956315442 + 29951249940995899392*m
def d (m : ℕ) : ℕ := 117136655068163865947234784658 + 178263365657094759585473888256*m

theorem b_eq (m : ℕ) : b m = Original54Crossed.B 22 (254573563 + 387420489*m) := by
  show _ = 16754793778 + 77309411328*(254573563 + 387420489*m)
  unfold b; ring

private theorem pairs :
    pair 10 71 (9*19680932311956315442-1) 117136655068163865947234784658
      (9*29951249940995899392) 178263365657094759585473888256 ∧
    pair 30 91 19680932311956315442 (9*117136655068163865947234784658-1)
      29951249940995899392 (9*178263365657094759585473888256) := by decide +kernel

theorem contacts (m : ℕ) :
    shortcutStep^[10] (9*b m-1) = shortcutStep^[71] (d m) ∧
    shortcutStep^[30] (b m) = shortcutStep^[91] (9*d m-1) := by
  have e (a c : ℕ) (non : 0<a) : 9*(a+c*m)-1=(9*a-1)+(9*c)*m := by
    rw [Nat.mul_add,←Nat.mul_assoc]; omega
  unfold b d
  rw [e 19680932311956315442 29951249940995899392 (by norm_num),
    e 117136655068163865947234784658 178263365657094759585473888256 (by norm_num)]
  exact ⟨lift pairs.1 m, lift pairs.2 m⟩

/-- The companion-six source of the Edge into `d m`. -/
def src (m : ℕ) : ℕ := 3393197915740468433520562 + 5163907749017957041176576*m

private theorem gate9_mem : (Row314FootRank.b243_16[0]'(by decide)) ∈ Row314FootRank.b243_16 :=
  List.getElem_mem _
private theorem gate9_form : (Row314FootRank.b243_16[0]'(by decide)).form = ⟨41232520594,38654705664⟩ := by
  decide +kernel
private theorem ticket_mem :
    (Row314IndependentOwnOne.replace2187_622[0]'(by decide)) ∈ Row314IndependentOwnOne.replace2187_622 :=
  List.getElem_mem _
private theorem ticket_form :
    (Row314IndependentOwnOne.replace2187_622[0]'(by decide)).gate.form = ⟨327288754,254803968⟩ := by
  decide +kernel

theorem src_cheap (m : ℕ) : CheapSix (src m) := by
  unfold CheapSix
  refine Or.inl ?_
  unfold Row314TwoFamilyIndependentOne.SixDonor
  refine ⟨by unfold src; omega, _, .breplace2187_622, _, ticket_mem,
    13316895895987256 + 20266198323167232*m, ?_⟩
  rw [ticket_form]; unfold src value; ring

theorem edge (m : ℕ) : Row314CarrySix.Edge (src m) (d m) := by
  unfold Row314CarrySix.Edge
  refine ⟨⟨1194418,1119744⟩, _, .b243_16, _, gate9_mem,
    3030333643886878101 + 4611686018427387904*m, ?_, ?_⟩
  · unfold src value; ring
  · rw [gate9_form]; unfold d value; ring

theorem legacy (m : ℕ) : Row314RebookCompSix.LegacyH1 (d m) := by
  unfold Row314RebookCompSix.LegacyH1
  refine ⟨by unfold d; omega, _, .of243_16, by decide +kernel, _, gate9_mem, ?_⟩
  rw [gate9_form]; unfold d; dsimp only; omega

theorem shield (m : ℕ) : Shield (d m) :=
  .seed (.seed (Or.inl (legacy m))) (Or.inr ⟨src m, src_cheap m, edge m⟩)

theorem noFloor (q : ℕ) : ¬Row314StratifiedPrice.Floor LowDonors (Original54Crossed.B 22 q) := by
  have h : Original54Crossed.B 22 q = 16754793778+77309411328*q := rfl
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
    rw [b_eq];exact Row314MiddleCrossed2533.not_raised 22 _ (by rw [←b_eq];exact five)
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
  · refine Row314MiddleFull19.buyX inv dp dr ?_ up low
    change ThreeRow314Price.weight L _ _ (d m) < ThreeRow314Price.weight L _ _ (b m)
    exact Row314MiddleFull19.wlt lb (by omega) (Row314MiddleFull19.live_one one) (by omega)
      (Row314MiddleCrossed2533.helper_fee one sc)
      (Row314MiddleCrossed2533.caller_fee five nr nf) size
  · refine Row314MiddleFull19.buyX inv dp dr ?_ up low
    change ThreeRow314Price.weight L _ _ (d m) < ThreeRow314Price.weight L _ _ (b m)
    exact Row314MiddleFull19.wlt lb (by omega) (Row314MiddleFull19.live_one one) (by omega)
      (Row314MiddleFull19.joint_helper_fee one sc)
      (Row314MiddleFull19.joint_caller_fee five nr nf) size

theorem full22 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (L m : ℕ) :
    let x:=Original54Crossed.B 22 (254573563+387420489*m)
    (TriplingAgreementBelowWith (Row314MiddleFootprints.weight L) P x → Q P x) ∧
    (TriplingAgreementBelowWith (Row314ShieldFloor.joint L) P x → Q P x) := by
  dsimp only
  rw [←b_eq];exact paid inv L m
#print axioms full22
end CollatzConjecture.Row314MiddleComplete22.Part9r5

namespace CollatzConjecture.Row314MiddleComplete22
open ThreeLowPairRank (Q)
open Row314MiddleFootprints (weight Kept)
theorem all_paid {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (L k : ℕ) :
    let x:=Original54Crossed.B 22 (39339958+43046721*k)
    (TriplingAgreementBelowWith (weight L) P x → Q P x) ∧
    (TriplingAgreementBelowWith (Row314ShieldFloor.joint L) P x → Q P x) := by
  dsimp only
  by_cases h0 : k%3=0
  · rw [show 39339958+43046721*k=39339958+129140163*(k/3) by omega]
    exact Part3r0.full22 inv L _
  by_cases h1 : k%3=1
  · rw [show 39339958+43046721*k=82386679+129140163*(k/3) by omega]
    exact Part3r1.full22 inv L _
  by_cases h2 : k%9=2
  · rw [show 39339958+43046721*k=125433400+387420489*(k/9) by omega]
    exact Part9r2.full22 inv L _
  by_cases h8 : k%9=8
  · rw [show 39339958+43046721*k=383713726+387420489*(k/9) by omega]
    exact Part9r8.full22 inv L _
  by_cases h5 : k%9=5
  · rw [show 39339958+43046721*k=254573563+387420489*(k/9) by omega]
    exact Part9r5.full22 inv L _
  omega
theorem kept_paid {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (L q : ℕ)
    (mem : Kept (Original54Crossed.B 22 q)) :
    let x:=Original54Crossed.B 22 q
    (TriplingAgreementBelowWith (weight L) P x → Q P x) ∧
    (TriplingAgreementBelowWith (Row314ShieldFloor.joint L) P x → Q P x) := by
  have a : q%43046721=39339958%43046721 := by
    by_contra h;exact Row314CrossedH2Kept.crossed_not_kept_off_22 q h mem
  have b : q=39339958+43046721*(q/43046721) := by omega
  rw [b]
  exact all_paid inv L _
#print axioms kept_paid
#print axioms all_paid
end CollatzConjecture.Row314MiddleComplete22
