import Collatz.Community.Ledger.Row314MiddleTwoHelpers

namespace CollatzConjecture.Row314MiddleLastSlices.Slice0Of4
open Original54HeightOneBook (pair)
open private lift from Collatz.Community.Ledger.Original54HeightOneBook
set_option exponentiation.threshold 2048
set_option maxRecDepth 100000
set_option maxHeartbeats 40000000
open ThreeLowPairRank (Q)
open ThreeHeightSixGateCertificates (value)
open Row314TwoFamilyIndependentFootprints (Shield CheapSix)
open Row314LocalizedFootprints (LowDonors)

def b (m : ℕ) := 26418770874358066+146081389744226304*m
theorem b_eq (m : ℕ) : b m=Original54Crossed.B 15 (699858423+3869835264*m) := by
  show _=27154738+37748736*(699858423+3869835264*m)
  unfold b;ring

namespace D
def d (m : ℕ) := 243475392378091276306+1346286087882789617664*m
def src (m : ℕ) : ℕ := 9629641983703805362 + 53246666561770487808*m

private theorem gate9_mem : (Row314FootRank.b729_411[8]'(by decide)) ∈ Row314FootRank.b729_411 :=
  List.getElem_mem _
private theorem gate9_form : (Row314FootRank.b729_411[8]'(by decide)).form = ⟨132843538,84934656⟩ := by
  decide +kernel
private theorem ticket_mem :
    (Row314IndependentOwnOne.replace243_119[0]'(by decide)) ∈ Row314IndependentOwnOne.replace243_119 :=
  List.getElem_mem _
private theorem ticket_form :
    (Row314IndependentOwnOne.replace243_119[0]'(by decide)).gate.form = ⟨1977778,1327104⟩ := by
  decide +kernel

theorem src_cheap (m : ℕ) : CheapSix (src m) := by
  unfold CheapSix
  refine Or.inl ?_
  unfold Row314TwoFamilyIndependentOne.SixDonor
  refine ⟨by unfold src; omega, _, .breplace243_119, _, ticket_mem,
    7256132137121 + 40122452017152*m, ?_⟩
  rw [ticket_form]; unfold src value; ring

theorem edge (m : ℕ) : Row314CarrySix.Edge (src m) (d m) := by
  unfold Row314CarrySix.Edge
  refine ⟨⟨5254066,3359232⟩, _, .b729_411, _, gate9_mem,
    2866620103553 + 15850845241344*m, ?_, ?_⟩
  · unfold src value; ring
  · rw [gate9_form]; unfold d value; ring

theorem legacy (m : ℕ) : Row314RebookCompSix.LegacyH1 (d m) := by
  unfold Row314RebookCompSix.LegacyH1
  refine ⟨by unfold d; omega, _, .of729_411, by decide +kernel, _, gate9_mem, ?_⟩
  rw [gate9_form]; unfold d; dsimp only; omega

theorem shield (m : ℕ) : Shield (d m) :=
  .seed (.seed (Or.inl (legacy m))) (Or.inr ⟨src m, src_cheap m, edge m⟩)


theorem prices (L m : ℕ) :
    Row314MiddleFootprints.weight L (d m)<Row314MiddleFootprints.weight L (b m) ∧
    Row314ShieldFloor.joint L (d m)<Row314ShieldFloor.joint L (b m) := by
  have five : b m%2304=2098 := by unfold b;omega
  have one : d m%576=82 := by unfold d;omega
  have nr : ¬Row314OwnThreeFourFive.Raised (b m) := by
    rw [b_eq];exact Row314MiddleCrossed2533.not_raised 15 _ (by rw [←b_eq];exact five)
  have nf : ¬Row314StratifiedPrice.Floor LowDonors (b m) := by
    rw [b_eq];exact Row314MiddleFourParallel.Cell15Form2.noFloor _
  have lb : ThreeRow224Price.Live (b m) := by
    rw [show b m=2098+2304*(b m/2304) by omega];exact Original54CrossedRank.h2live _
  have size : 1073741824*d m<36893488147419103232*b m := by unfold d b;omega
  have sc:=shield m
  constructor
  · change ThreeRow314Price.weight L _ _ (d m) < ThreeRow314Price.weight L _ _ (b m)
    exact Row314MiddleFull19.wlt lb (by omega) (Row314MiddleFull19.live_one one) (by omega)
      (Row314MiddleCrossed2533.helper_fee one sc) (Row314MiddleCrossed2533.caller_fee five nr nf) size
  · change ThreeRow314Price.weight L _ _ (d m) < ThreeRow314Price.weight L _ _ (b m)
    exact Row314MiddleFull19.wlt lb (by omega) (Row314MiddleFull19.live_one one) (by omega)
      (Row314MiddleFull19.joint_helper_fee one sc) (Row314MiddleFull19.joint_caller_fee five nr nf) size
end D

namespace E
def d (m : ℕ) := 1216003910599801048978+6723838214867131564032*m
def src (m : ℕ) : ℕ := 288563428003663725490 + 1595598326379602509824*m

private theorem gate9_mem : (Row314FootRank.b243_27[0]'(by decide)) ∈ Row314FootRank.b243_27 :=
  List.getElem_mem _
private theorem gate9_form : (Row314FootRank.b243_27[0]'(by decide)).form = ⟨5246866,4718592⟩ := by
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
    163078832557770 + 901736973729792*m, ?_⟩
  rw [ticket_form]; unfold src value; ring

theorem edge (m : ℕ) : Row314CarrySix.Edge (src m) (d m) := by
  unfold Row314CarrySix.Edge
  refine ⟨⟨1245106,1119744⟩, _, .b243_27, _, gate9_mem,
    257704821819686 + 1424967069597696*m, ?_, ?_⟩
  · unfold src value; ring
  · rw [gate9_form]; unfold d value; ring

theorem legacy (m : ℕ) : Row314RebookCompSix.LegacyH1 (d m) := by
  unfold Row314RebookCompSix.LegacyH1
  refine ⟨by unfold d; omega, _, .of243_27, by decide +kernel, _, gate9_mem, ?_⟩
  rw [gate9_form]; unfold d; dsimp only; omega

theorem shield (m : ℕ) : Shield (d m) :=
  .seed (.seed (Or.inl (legacy m))) (Or.inr ⟨src m, src_cheap m, edge m⟩)


theorem prices (L m : ℕ) :
    Row314MiddleFootprints.weight L (d m)<Row314MiddleFootprints.weight L (b m) ∧
    Row314ShieldFloor.joint L (d m)<Row314ShieldFloor.joint L (b m) := by
  have five : b m%2304=2098 := by unfold b;omega
  have one : d m%576=82 := by unfold d;omega
  have nr : ¬Row314OwnThreeFourFive.Raised (b m) := by
    rw [b_eq];exact Row314MiddleCrossed2533.not_raised 15 _ (by rw [←b_eq];exact five)
  have nf : ¬Row314StratifiedPrice.Floor LowDonors (b m) := by
    rw [b_eq];exact Row314MiddleFourParallel.Cell15Form2.noFloor _
  have lb : ThreeRow224Price.Live (b m) := by
    rw [show b m=2098+2304*(b m/2304) by omega];exact Original54CrossedRank.h2live _
  have size : 1073741824*d m<36893488147419103232*b m := by unfold d b;omega
  have sc:=shield m
  constructor
  · change ThreeRow314Price.weight L _ _ (d m) < ThreeRow314Price.weight L _ _ (b m)
    exact Row314MiddleFull19.wlt lb (by omega) (Row314MiddleFull19.live_one one) (by omega)
      (Row314MiddleCrossed2533.helper_fee one sc) (Row314MiddleCrossed2533.caller_fee five nr nf) size
  · change ThreeRow314Price.weight L _ _ (d m) < ThreeRow314Price.weight L _ _ (b m)
    exact Row314MiddleFull19.wlt lb (by omega) (Row314MiddleFull19.live_one one) (by omega)
      (Row314MiddleFull19.joint_helper_fee one sc) (Row314MiddleFull19.joint_caller_fee five nr nf) size
end E

theorem left (m : ℕ) :
    shortcutStep^[38] (b m)=shortcutStep^[48] (D.d m) := by
  have hit : pair 38 48 26418770874358066 243475392378091276306 146081389744226304 1346286087882789617664 := by decide +kernel
  have a : (b m)=26418770874358066+146081389744226304*m := by unfold b;omega
  have b' : (D.d m)=243475392378091276306+1346286087882789617664*m := by unfold D.d;omega
  rw [a,b'];exact lift hit m
#print axioms left
theorem right (m : ℕ) :
    shortcutStep^[30] (9*b m-1)=shortcutStep^[55] (E.d m) := by
  have hit : pair 30 55 237768937869222593 1216003910599801048978 1314732507698036736 6723838214867131564032 := by decide +kernel
  have a : (9*b m-1)=237768937869222593+1314732507698036736*m := by unfold b;omega
  have b' : (E.d m)=1216003910599801048978+6723838214867131564032*m := by unfold E.d;omega
  rw [a,b'];exact lift hit m
#print axioms right
theorem middle (m : ℕ) :
    shortcutStep^[48] (9*D.d m-1)=shortcutStep^[63] (9*E.d m-1) := by
  have hit : pair 48 63 2191278531402821486753 10944035195398209440801 12116574790945106558976 60514543933804184076288 := by decide +kernel
  have a : (9*D.d m-1)=2191278531402821486753+12116574790945106558976*m := by unfold D.d;omega
  have b' : (9*E.d m-1)=10944035195398209440801+60514543933804184076288*m := by unfold E.d;omega
  rw [a,b'];exact lift hit m
#print axioms middle

theorem buy {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {W : ℕ → ℕ} (m : ℕ)
    (d : W (D.d m)<W (b m)) (e : W (E.d m)<W (b m))
    (below : TriplingAgreementBelowWith W P (b m)) : Q P (b m) := by
  have lab {x y i j : ℕ} (eq : shortcutStep^[i] x=shortcutStep^[j] y) : P x ↔ P y := by
    have a:=OriginalGate54Contacts.labels inv i x
    rw [eq] at a
    exact a.trans (OriginalGate54Contacts.labels inv j y).symm
  have qd : P (D.d m) ↔ P (9*D.d m-1) := below _ (by unfold D.d;omega) (by unfold D.d;omega) d
  have qe : P (E.d m) ↔ P (9*E.d m-1) := below _ (by unfold E.d;omega) (by unfold E.d;omega) e
  exact (lab (left m)).trans (qd.trans ((lab (middle m)).trans
    (qe.symm.trans (lab (right m)).symm)))

theorem full {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (L m : ℕ) :
    let x:=Original54Crossed.B 15 (699858423+3869835264*m)
    (TriplingAgreementBelowWith (Row314MiddleFootprints.weight L) P x → Q P x) ∧
    (TriplingAgreementBelowWith (Row314ShieldFloor.joint L) P x → Q P x) := by
  dsimp only
  rw [←b_eq]
  obtain ⟨a,b'⟩:=D.prices L m
  obtain ⟨c,d⟩:=E.prices L m
  exact ⟨buy inv m a c, buy inv m b' d⟩
#print axioms full
end CollatzConjecture.Row314MiddleLastSlices.Slice0Of4

namespace CollatzConjecture.Row314MiddleLastSlices.Slice19Of32
open Original54HeightOneBook (pair)
open private lift from Collatz.Community.Ledger.Original54HeightOneBook
set_option exponentiation.threshold 2048
set_option maxRecDepth 100000
set_option maxHeartbeats 40000000
open ThreeLowPairRank (Q)
open ThreeHeightSixGateCertificates (value)
open Row314TwoFamilyIndependentFootprints (Shield CheapSix)
open Row314LocalizedFootprints (LowDonors)

def b (m : ℕ) := 720305372159433010+1168651117953810432*m
theorem b_eq (m : ℕ) : b m=Original54Crossed.B 15 (19081575927+30958682112*m) := by
  show _=27154738+37748736*(19081575927+30958682112*m)
  unfold b;ring

namespace D
def d (m : ℕ) := 81954744565695490450+132966527198300209152*m
def src (m : ℕ) : ℕ := 1111582364443570 + 1803473947459584*m

private theorem gate9_mem : (Row314FootRank.b729_577[5]'(by decide)) ∈ Row314FootRank.b729_577 :=
  List.getElem_mem _
private theorem gate9_form : (Row314FootRank.b729_577[5]'(by decide)).form = ⟨443768351122,247669456896⟩ := by
  decide +kernel
private theorem ticket_mem :
    (Row314IndependentOwnOne.replace2187_782[8]'(by decide)) ∈ Row314IndependentOwnOne.replace2187_782 :=
  List.getElem_mem _
private theorem ticket_form :
    (Row314IndependentOwnOne.replace2187_782[8]'(by decide)).gate.form = ⟨27648369586,77309411328⟩ := by
  decide +kernel

theorem src_cheap (m : ℕ) : CheapSix (src m) := by
  unfold CheapSix
  refine Or.inl ?_
  unfold Row314TwoFamilyIndependentOne.SixDonor
  refine ⟨by unfold src; omega, _, .breplace2187_782, _, ticket_mem,
    14378 + 23328*m, ?_⟩
  rw [ticket_form]; unfold src value; ring

theorem edge (m : ℕ) : Row314CarrySix.Edge (src m) (d m) := by
  unfold Row314CarrySix.Edge
  refine ⟨⟨6018994,3359232⟩, _, .b729_577, _, gate9_mem,
    330903718 + 536870912*m, ?_, ?_⟩
  · unfold src value; ring
  · rw [gate9_form]; unfold d value; ring

theorem legacy (m : ℕ) : Row314RebookCompSix.LegacyH1 (d m) := by
  unfold Row314RebookCompSix.LegacyH1
  refine ⟨by unfold d; omega, _, .of729_577, by decide +kernel, _, gate9_mem, ?_⟩
  rw [gate9_form]; unfold d; dsimp only; omega

theorem shield (m : ℕ) : Shield (d m) :=
  .seed (.seed (Or.inl (legacy m))) (Or.inr ⟨src m, src_cheap m, edge m⟩)


theorem prices (L m : ℕ) :
    Row314MiddleFootprints.weight L (d m)<Row314MiddleFootprints.weight L (b m) ∧
    Row314ShieldFloor.joint L (d m)<Row314ShieldFloor.joint L (b m) := by
  have five : b m%2304=2098 := by unfold b;omega
  have one : d m%576=82 := by unfold d;omega
  have nr : ¬Row314OwnThreeFourFive.Raised (b m) := by
    rw [b_eq];exact Row314MiddleCrossed2533.not_raised 15 _ (by rw [←b_eq];exact five)
  have nf : ¬Row314StratifiedPrice.Floor LowDonors (b m) := by
    rw [b_eq];exact Row314MiddleFourParallel.Cell15Form2.noFloor _
  have lb : ThreeRow224Price.Live (b m) := by
    rw [show b m=2098+2304*(b m/2304) by omega];exact Original54CrossedRank.h2live _
  have size : 1073741824*d m<36893488147419103232*b m := by unfold d b;omega
  have sc:=shield m
  constructor
  · change ThreeRow314Price.weight L _ _ (d m) < ThreeRow314Price.weight L _ _ (b m)
    exact Row314MiddleFull19.wlt lb (by omega) (Row314MiddleFull19.live_one one) (by omega)
      (Row314MiddleCrossed2533.helper_fee one sc) (Row314MiddleCrossed2533.caller_fee five nr nf) size
  · change ThreeRow314Price.weight L _ _ (d m) < ThreeRow314Price.weight L _ _ (b m)
    exact Row314MiddleFull19.wlt lb (by omega) (Row314MiddleFull19.live_one one) (by omega)
      (Row314MiddleFull19.joint_helper_fee one sc) (Row314MiddleFull19.joint_caller_fee five nr nf) size
end D

namespace E
def d (m : ℕ) := 471526903910665223924626+765023370224882524618752*m
def src (m : ℕ) : ℕ := 18649257430060489813426 + 30257271966902092038144*m

private theorem gate9_mem : (Row314FootRank.b243_65[0]'(by decide)) ∈ Row314FootRank.b243_65 :=
  List.getElem_mem _
private theorem gate9_form : (Row314FootRank.b243_65[0]'(by decide)).form = ⟨35908498,28311552⟩ := by
  decide +kernel
private theorem ticket_mem :
    (Row314IndependentOwnOne.replace729_146[0]'(by decide)) ∈ Row314IndependentOwnOne.replace729_146 :=
  List.getElem_mem _
private theorem ticket_form :
    (Row314IndependentOwnOne.replace729_146[0]'(by decide)).gate.form = ⟨4779442,3981312⟩ := by
  decide +kernel

theorem src_cheap (m : ℕ) : CheapSix (src m) := by
  unfold CheapSix
  refine Or.inl ?_
  unfold Row314TwoFamilyIndependentOne.SixDonor
  refine ⟨by unfold src; omega, _, .breplace729_146, _, ticket_mem,
    4684198934939157 + 7599824371187712*m, ?_⟩
  rw [ticket_form]; unfold src value; ring

theorem edge (m : ℕ) : Row314CarrySix.Edge (src m) (d m) := by
  unfold Row314CarrySix.Edge
  refine ⟨⟨1420210,1119744⟩, _, .b243_65, _, gate9_mem,
    16654929546450339 + 27021597764222976*m, ?_, ?_⟩
  · unfold src value; ring
  · rw [gate9_form]; unfold d value; ring

theorem legacy (m : ℕ) : Row314RebookCompSix.LegacyH1 (d m) := by
  unfold Row314RebookCompSix.LegacyH1
  refine ⟨by unfold d; omega, _, .of243_65, by decide +kernel, _, gate9_mem, ?_⟩
  rw [gate9_form]; unfold d; dsimp only; omega

theorem shield (m : ℕ) : Shield (d m) :=
  .seed (.seed (Or.inl (legacy m))) (Or.inr ⟨src m, src_cheap m, edge m⟩)


theorem prices (L m : ℕ) :
    Row314MiddleFootprints.weight L (d m)<Row314MiddleFootprints.weight L (b m) ∧
    Row314ShieldFloor.joint L (d m)<Row314ShieldFloor.joint L (b m) := by
  have five : b m%2304=2098 := by unfold b;omega
  have one : d m%576=82 := by unfold d;omega
  have nr : ¬Row314OwnThreeFourFive.Raised (b m) := by
    rw [b_eq];exact Row314MiddleCrossed2533.not_raised 15 _ (by rw [←b_eq];exact five)
  have nf : ¬Row314StratifiedPrice.Floor LowDonors (b m) := by
    rw [b_eq];exact Row314MiddleFourParallel.Cell15Form2.noFloor _
  have lb : ThreeRow224Price.Live (b m) := by
    rw [show b m=2098+2304*(b m/2304) by omega];exact Original54CrossedRank.h2live _
  have size : 1073741824*d m<36893488147419103232*b m := by unfold d b;omega
  have sc:=shield m
  constructor
  · change ThreeRow314Price.weight L _ _ (d m) < ThreeRow314Price.weight L _ _ (b m)
    exact Row314MiddleFull19.wlt lb (by omega) (Row314MiddleFull19.live_one one) (by omega)
      (Row314MiddleCrossed2533.helper_fee one sc) (Row314MiddleCrossed2533.caller_fee five nr nf) size
  · change ThreeRow314Price.weight L _ _ (d m) < ThreeRow314Price.weight L _ _ (b m)
    exact Row314MiddleFull19.wlt lb (by omega) (Row314MiddleFull19.live_one one) (by omega)
      (Row314MiddleFull19.joint_helper_fee one sc) (Row314MiddleFull19.joint_caller_fee five nr nf) size
end E

theorem left (m : ℕ) :
    shortcutStep^[16] (b m)=shortcutStep^[26] (D.d m) := by
  have hit : pair 16 26 720305372159433010 81954744565695490450 1168651117953810432 132966527198300209152 := by decide +kernel
  have a : (b m)=720305372159433010+1168651117953810432*m := by unfold b;omega
  have b' : (D.d m)=81954744565695490450+132966527198300209152*m := by unfold D.d;omega
  rw [a,b'];exact lift hit m
#print axioms left
theorem right (m : ℕ) :
    shortcutStep^[20] (9*b m-1)=shortcutStep^[52] (E.d m) := by
  have hit : pair 20 52 6482748349434897089 471526903910665223924626 10517860061584293888 765023370224882524618752 := by decide +kernel
  have a : (9*b m-1)=6482748349434897089+10517860061584293888*m := by unfold b;omega
  have b' : (E.d m)=471526903910665223924626+765023370224882524618752*m := by unfold E.d;omega
  rw [a,b'];exact lift hit m
#print axioms right
theorem middle (m : ℕ) :
    shortcutStep^[51] (9*D.d m-1)=shortcutStep^[73] (9*E.d m-1) := by
  have hit : pair 51 73 737592701091259414049 4243742135195987015321633 1196698744784701882368 6885210332023942721568768 := by decide +kernel
  have a : (9*D.d m-1)=737592701091259414049+1196698744784701882368*m := by unfold D.d;omega
  have b' : (9*E.d m-1)=4243742135195987015321633+6885210332023942721568768*m := by unfold E.d;omega
  rw [a,b'];exact lift hit m
#print axioms middle

theorem buy {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {W : ℕ → ℕ} (m : ℕ)
    (d : W (D.d m)<W (b m)) (e : W (E.d m)<W (b m))
    (below : TriplingAgreementBelowWith W P (b m)) : Q P (b m) := by
  have lab {x y i j : ℕ} (eq : shortcutStep^[i] x=shortcutStep^[j] y) : P x ↔ P y := by
    have a:=OriginalGate54Contacts.labels inv i x
    rw [eq] at a
    exact a.trans (OriginalGate54Contacts.labels inv j y).symm
  have qd : P (D.d m) ↔ P (9*D.d m-1) := below _ (by unfold D.d;omega) (by unfold D.d;omega) d
  have qe : P (E.d m) ↔ P (9*E.d m-1) := below _ (by unfold E.d;omega) (by unfold E.d;omega) e
  exact (lab (left m)).trans (qd.trans ((lab (middle m)).trans
    (qe.symm.trans (lab (right m)).symm)))

theorem full {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (L m : ℕ) :
    let x:=Original54Crossed.B 15 (19081575927+30958682112*m)
    (TriplingAgreementBelowWith (Row314MiddleFootprints.weight L) P x → Q P x) ∧
    (TriplingAgreementBelowWith (Row314ShieldFloor.joint L) P x → Q P x) := by
  dsimp only
  rw [←b_eq]
  obtain ⟨a,b'⟩:=D.prices L m
  obtain ⟨c,d⟩:=E.prices L m
  exact ⟨buy inv m a c, buy inv m b' d⟩
#print axioms full
end CollatzConjecture.Row314MiddleLastSlices.Slice19Of32


namespace CollatzConjecture.Row314MiddleLastSlices.Slice15Of16
open Original54HeightOneBook (pair)
open private lift from Collatz.Community.Ledger.Original54HeightOneBook
set_option maxRecDepth 100000
set_option maxHeartbeats 40000000
theorem straight (m : ℕ) :
    let x:=Original54Crossed.B 15 (15211740663+15479341056*m)
    shortcutStep^[40] x = shortcutStep^[40] (9*x-1) := by
  have h : Original54Crossed.B 15 (15211740663+15479341056*m)=574223982415206706+584325558976905216*m := by
    show 27154738+37748736*(15211740663+15479341056*m)=_
    ring
  dsimp only
  rw [h,show 9*(574223982415206706+584325558976905216*m)-1=5168015841736860353+5258930030792146944*m by omega]
  have hit : pair 40 40 574223982415206706 5168015841736860353 584325558976905216 5258930030792146944 := by decide +kernel
  exact lift hit m
#print axioms straight

open ThreeLowPairRank (Q)
theorem full {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (L m : ℕ) :
    let x:=Original54Crossed.B 15 (15211740663+15479341056*m)
    (TriplingAgreementBelowWith (Row314MiddleFootprints.weight L) P x → Q P x) ∧
    (TriplingAgreementBelowWith (Row314ShieldFloor.joint L) P x → Q P x) := by
  intro x
  have e : shortcutStep^[40] x=shortcutStep^[40] (9*x-1) := straight m
  have a:=OriginalGate54Contacts.labels inv 40 x
  rw [e] at a
  have f:=a.trans (OriginalGate54Contacts.labels inv 40 (9*x-1)).symm
  exact ⟨fun _ => f,fun _ => f⟩
end CollatzConjecture.Row314MiddleLastSlices.Slice15Of16
 
namespace CollatzConjecture.Row314MiddleLastSlices
open ThreeLowPairRank (Q)
open Original54Crossed (B)
set_option maxHeartbeats 4000000

def Covered (k : ℕ) : Prop := k%4=0 ∨ k%16=15 ∨ k%32=19

theorem paid {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (L k : ℕ) (h : Covered k) :
    let x:=B 15 (699858423+967458816*k)
    (TriplingAgreementBelowWith (Row314MiddleFootprints.weight L) P x → Q P x) ∧
    (TriplingAgreementBelowWith (Row314ShieldFloor.joint L) P x → Q P x) := by
  dsimp only
  rcases h with h|h|h
  · rw [show 699858423+967458816*k=699858423+3869835264*(k/4) by omega]
    exact Slice0Of4.full inv L _
  · rw [show 699858423+967458816*k=15211740663+15479341056*(k/16) by omega]
    exact Slice15Of16.full inv L _
  · rw [show 699858423+967458816*k=19081575927+30958682112*(k/32) by omega]
    exact Slice19Of32.full inv L _
#print axioms paid
end CollatzConjecture.Row314MiddleLastSlices
