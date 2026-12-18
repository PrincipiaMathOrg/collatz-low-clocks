import Collatz.Community.Ledger.Row314MiddleFourParallel

namespace CollatzConjecture.Row314MiddleTwoHelpers.Cell32Row0
open Original54HeightOneBook (pair)
open private lift from Collatz.Community.Ledger.Original54HeightOneBook
set_option exponentiation.threshold 2048
set_option maxRecDepth 100000
set_option maxHeartbeats 40000000
open ThreeLowPairRank (Q)
open ThreeHeightSixGateCertificates (value)
open Row314TwoFamilyIndependentFootprints (Shield CheapSix)
open Row314LocalizedFootprints (LowDonors)

def b (m : ℕ) := 7721562275657638820146+20446719959719867318272*m
theorem b_eq (m : ℕ) : b m=Original54Crossed.B 32 (48768888+129140163*m) := by
  show _=117780056455474+158329674399744*(48768888+129140163*m)
  unfold b;ring

namespace D
def d (m : ℕ) := 1615678229585469300065347700242+4278320775770274230051373318144*m
def src (m : ℕ) : ℕ := 998458378573783976023049650 + 2643920767497194005082406912*m

private theorem gate9_mem : (Row314FootRank.b243_195[35]'(by decide)) ∈ Row314FootRank.b243_195 :=
  List.getElem_mem _
private theorem gate9_form : (Row314FootRank.b243_195[35]'(by decide)).form = ⟨3267495442,1811939328⟩ := by
  decide +kernel
private theorem ticket_mem :
    (Row314JointOwnOne.tickets729_14[4]'(by decide)) ∈ Row314JointOwnOne.tickets729_14 :=
  List.getElem_mem _
private theorem ticket_form :
    (Row314JointOwnOne.tickets729_14[4]'(by decide)).gate.form = ⟨1385317810,1358954496⟩ := by
  decide +kernel

theorem src_cheap (m : ℕ) : CheapSix (src m) := by
  unfold CheapSix
  refine Or.inl ?_
  unfold Row314TwoFamilyIndependentOne.SixDonor
  refine ⟨by unfold src; omega, _, .btickets729_14, _, ticket_mem,
    734725394788924540 + 1945555039024054272*m, ?_⟩
  rw [ticket_form]; unfold src value; ring

theorem edge (m : ℕ) : Row314CarrySix.Edge (src m) (d m) := by
  unfold Row314CarrySix.Edge
  refine ⟨⟨2019250,1119744⟩, _, .b243_195, _, gate9_mem,
    891684508757165902225 + 2361183241434822606848*m, ?_, ?_⟩
  · unfold src value; ring
  · rw [gate9_form]; unfold d value; ring

theorem legacy (m : ℕ) : Row314RebookCompSix.LegacyH1 (d m) := by
  unfold Row314RebookCompSix.LegacyH1
  refine ⟨by unfold d; omega, _, .of243_195, by decide +kernel, _, gate9_mem, ?_⟩
  rw [gate9_form]; unfold d; dsimp only; omega

theorem shield (m : ℕ) : Shield (d m) :=
  .seed (.seed (Or.inl (legacy m))) (Or.inr ⟨src m, src_cheap m, edge m⟩)


theorem prices (L m : ℕ) :
    Row314MiddleFootprints.weight L (d m)<Row314MiddleFootprints.weight L (b m) ∧
    Row314ShieldFloor.joint L (d m)<Row314ShieldFloor.joint L (b m) := by
  have five : b m%2304=2098 := by unfold b;omega
  have one : d m%576=82 := by unfold d;omega
  have nr : ¬Row314OwnThreeFourFive.Raised (b m) := by
    rw [b_eq];exact Row314MiddleCrossed2533.not_raised 32 _ (by rw [←b_eq];exact five)
  have nf : ¬Row314StratifiedPrice.Floor LowDonors (b m) := by
    rw [b_eq];exact Row314MiddleFourParallel.Cell32Form1.noFloor _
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
def d (m : ℕ) := 67319926232727887502722827282+178263365657094759585473888256*m
def src (m : ℕ) : ℕ := 5325111352393514538789598642 + 14100910759985034693772836864*m

private theorem gate9_mem : (Row314FootRank.b81_69[0]'(by decide)) ∈ Row314FootRank.b81_69 :=
  List.getElem_mem _
private theorem gate9_form : (Row314FootRank.b81_69[0]'(by decide)).form = ⟨8750098,4718592⟩ := by
  decide +kernel
private theorem ticket_mem :
    (Row314JointOwnOne.tickets729_14[1]'(by decide)) ∈ Row314JointOwnOne.tickets729_14 :=
  List.getElem_mem _
private theorem ticket_form :
    (Row314JointOwnOne.tickets729_14[1]'(by decide)).gate.form = ⟨7388362162,7247757312⟩ := by
  decide +kernel

theorem src_cheap (m : ℕ) : CheapSix (src m) := by
  unfold CheapSix
  refine Or.inl ?_
  unfold Row314TwoFamilyIndependentOne.SixDonor
  refine ⟨by unfold src; omega, _, .btickets729_14, _, ticket_mem,
    734725394788924540 + 1945555039024054272*m, ?_⟩
  rw [ticket_form]; unfold src value; ring

theorem edge (m : ℕ) : Row314CarrySix.Edge (src m) (d m) := by
  unfold Row314CarrySix.Edge
  refine ⟨⟨692146,373248⟩, _, .b81_69, _, gate9_mem,
    14266952140114654435627 + 37778931862957161709568*m, ?_, ?_⟩
  · unfold src value; ring
  · rw [gate9_form]; unfold d value; ring

theorem legacy (m : ℕ) : Row314RebookCompSix.LegacyH1 (d m) := by
  unfold Row314RebookCompSix.LegacyH1
  refine ⟨by unfold d; omega, _, .of81_69, by decide +kernel, _, gate9_mem, ?_⟩
  rw [gate9_form]; unfold d; dsimp only; omega

theorem shield (m : ℕ) : Shield (d m) :=
  .seed (.seed (Or.inl (legacy m))) (Or.inr ⟨src m, src_cheap m, edge m⟩)


theorem prices (L m : ℕ) :
    Row314MiddleFootprints.weight L (d m)<Row314MiddleFootprints.weight L (b m) ∧
    Row314ShieldFloor.joint L (d m)<Row314ShieldFloor.joint L (b m) := by
  have five : b m%2304=2098 := by unfold b;omega
  have one : d m%576=82 := by unfold d;omega
  have nr : ¬Row314OwnThreeFourFive.Raised (b m) := by
    rw [b_eq];exact Row314MiddleCrossed2533.not_raised 32 _ (by rw [←b_eq];exact five)
  have nf : ¬Row314StratifiedPrice.Floor LowDonors (b m) := by
    rw [b_eq];exact Row314MiddleFourParallel.Cell32Form1.noFloor _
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
    shortcutStep^[7] (b m)=shortcutStep^[60] (D.d m) := by
  have hit : pair 7 60 7721562275657638820146 1615678229585469300065347700242 20446719959719867318272 4278320775770274230051373318144 := by decide +kernel
  have a : (b m)=7721562275657638820146+20446719959719867318272*m := by unfold b;omega
  have b' : (D.d m)=1615678229585469300065347700242+4278320775770274230051373318144*m := by unfold D.d;omega
  rw [a,b'];exact lift hit m
#print axioms left
theorem right (m : ℕ) :
    shortcutStep^[10] (9*b m-1)=shortcutStep^[60] (E.d m) := by
  have hit : pair 10 60 69494060480918749381313 67319926232727887502722827282 184020479637478805864448 178263365657094759585473888256 := by decide +kernel
  have a : (9*b m-1)=69494060480918749381313+184020479637478805864448*m := by unfold b;omega
  have b' : (E.d m)=67319926232727887502722827282+178263365657094759585473888256*m := by unfold E.d;omega
  rw [a,b'];exact lift hit m
#print axioms right
theorem middle (m : ℕ) :
    shortcutStep^[97] (9*D.d m-1)=shortcutStep^[94] (9*E.d m-1) := by
  have hit : pair 97 94 14541104066269223700588129302177 605879336094550987524505445537 38504886981932468070462359863296 1604370290913852836269264994304 := by decide +kernel
  have a : (9*D.d m-1)=14541104066269223700588129302177+38504886981932468070462359863296*m := by unfold D.d;omega
  have b' : (9*E.d m-1)=605879336094550987524505445537+1604370290913852836269264994304*m := by unfold E.d;omega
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
    let x:=Original54Crossed.B 32 (48768888+129140163*m)
    (TriplingAgreementBelowWith (Row314MiddleFootprints.weight L) P x → Q P x) ∧
    (TriplingAgreementBelowWith (Row314ShieldFloor.joint L) P x → Q P x) := by
  dsimp only
  rw [←b_eq]
  obtain ⟨a,b'⟩:=D.prices L m
  obtain ⟨c,d⟩:=E.prices L m
  exact ⟨buy inv m a c, buy inv m b' d⟩
#print axioms full
end CollatzConjecture.Row314MiddleTwoHelpers.Cell32Row0

namespace CollatzConjecture.Row314MiddleTwoHelpers.Cell15Row1
open Original54HeightOneBook (pair)
open private lift from Collatz.Community.Ledger.Original54HeightOneBook
set_option exponentiation.threshold 2048
set_option maxRecDepth 100000
set_option maxHeartbeats 40000000
open ThreeLowPairRank (Q)
open ThreeHeightSixGateCertificates (value)
open Row314TwoFamilyIndependentFootprints (Shield CheapSix)
open Row314LocalizedFootprints (LowDonors)

def b (m : ℕ) := 509837656601811250+1247968747541495808*m
theorem b_eq (m : ℕ) : b m=Original54Crossed.B 15 (13506085517+33059881728*m) := by
  show _=27154738+37748736*(13506085517+33059881728*m)
  unfold b;ring

namespace D
def d (m : ℕ) := 67508219406392363799676306+165245047968574625317650432*m
def src (m : ℕ) : ℕ := 41718794036237956754866 + 102118292888294560628736*m

private theorem gate9_mem : (Row314FootRank.b243_240[11]'(by decide)) ∈ Row314FootRank.b243_240 :=
  List.getElem_mem _
private theorem gate9_form : (Row314FootRank.b243_240[11]'(by decide)).form = ⟨3603039634,1811939328⟩ := by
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
    31435964352633972 + 76948221758275584*m, ?_⟩
  rw [ticket_form]; unfold src value; ring

theorem edge (m : ℕ) : Row314CarrySix.Edge (src m) (d m) := by
  unfold Row314CarrySix.Edge
  refine ⟨⟨2226610,1119744⟩, _, .b243_240, _, gate9_mem,
    37257439232751374 + 91197892454252544*m, ?_, ?_⟩
  · unfold src value; ring
  · rw [gate9_form]; unfold d value; ring

theorem legacy (m : ℕ) : Row314RebookCompSix.LegacyH1 (d m) := by
  unfold Row314RebookCompSix.LegacyH1
  refine ⟨by unfold d; omega, _, .of243_240, by decide +kernel, _, gate9_mem, ?_⟩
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
def d (m : ℕ) := 223544635396508242+547187354725515264*m
def src (m : ℕ) : ℕ := 4317072741298 + 10567230160896*m

private theorem gate9_mem : (Row314FootRank.b2187_2058[3]'(by decide)) ∈ Row314FootRank.b2187_2058 :=
  List.getElem_mem _
private theorem gate9_form : (Row314FootRank.b2187_2058[3]'(by decide)).form = ⟨1012945439314,521838526464⟩ := by
  decide +kernel
private theorem ticket_mem :
    (Row314IndependentOwnOne.replace729_338[11]'(by decide)) ∈ Row314IndependentOwnOne.replace729_338 :=
  List.getElem_mem _
private theorem ticket_form :
    (Row314IndependentOwnOne.replace729_338[11]'(by decide)).gate.form = ⟨11904897970,4831838208⟩ := by
  decide +kernel

theorem src_cheap (m : ℕ) : CheapSix (src m) := by
  unfold CheapSix
  refine Or.inl ?_
  unfold Row314TwoFamilyIndependentOne.SixDonor
  refine ⟨by unfold src; omega, _, .breplace729_338, _, ticket_mem,
    891 + 2187*m, ?_⟩
  rw [ticket_form]; unfold src value; ring

theorem edge (m : ℕ) : Row314CarrySix.Edge (src m) (d m) := by
  unfold Row314CarrySix.Edge
  refine ⟨⟨19561906,10077696⟩, _, .b2187_2058, _, gate9_mem,
    428377 + 1048576*m, ?_, ?_⟩
  · unfold src value; ring
  · rw [gate9_form]; unfold d value; ring

theorem legacy (m : ℕ) : Row314RebookCompSix.LegacyH1 (d m) := by
  unfold Row314RebookCompSix.LegacyH1
  refine ⟨by unfold d; omega, _, .of2187_2058, by decide +kernel, _, gate9_mem, ?_⟩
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
    shortcutStep^[16] (b m)=shortcutStep^[62] (D.d m) := by
  have hit : pair 16 62 509837656601811250 67508219406392363799676306 1247968747541495808 165245047968574625317650432 := by decide +kernel
  have a : (b m)=509837656601811250+1247968747541495808*m := by unfold b;omega
  have b' : (D.d m)=67508219406392363799676306+165245047968574625317650432*m := by unfold D.d;omega
  rw [a,b'];exact lift hit m
#print axioms left
theorem right (m : ℕ) :
    shortcutStep^[22] (9*b m-1)=shortcutStep^[43] (E.d m) := by
  have hit : pair 22 43 4588538909416301249 223544635396508242 11231718727873462272 547187354725515264 := by decide +kernel
  have a : (9*b m-1)=4588538909416301249+11231718727873462272*m := by unfold b;omega
  have b' : (E.d m)=223544635396508242+547187354725515264*m := by unfold E.d;omega
  rw [a,b'];exact lift hit m
#print axioms right
theorem middle (m : ℕ) :
    shortcutStep^[76] (9*D.d m-1)=shortcutStep^[51] (9*E.d m-1) := by
  have hit : pair 76 51 607573974657531274197086753 2011901718568574177 1487205431717171627858853888 4924686192529637376 := by decide +kernel
  have a : (9*D.d m-1)=607573974657531274197086753+1487205431717171627858853888*m := by unfold D.d;omega
  have b' : (9*E.d m-1)=2011901718568574177+4924686192529637376*m := by unfold E.d;omega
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
    let x:=Original54Crossed.B 15 (13506085517+33059881728*m)
    (TriplingAgreementBelowWith (Row314MiddleFootprints.weight L) P x → Q P x) ∧
    (TriplingAgreementBelowWith (Row314ShieldFloor.joint L) P x → Q P x) := by
  dsimp only
  rw [←b_eq]
  obtain ⟨a,b'⟩:=D.prices L m
  obtain ⟨c,d⟩:=E.prices L m
  exact ⟨buy inv m a c, buy inv m b' d⟩
#print axioms full
end CollatzConjecture.Row314MiddleTwoHelpers.Cell15Row1

namespace CollatzConjecture.Row314MiddleTwoHelpers.Cell15Row4
open Original54HeightOneBook (pair)
open private lift from Collatz.Community.Ledger.Original54HeightOneBook
set_option exponentiation.threshold 2048
set_option maxRecDepth 100000
set_option maxHeartbeats 40000000
open ThreeLowPairRank (Q)
open ThreeHeightSixGateCertificates (value)
open Row314TwoFamilyIndependentFootprints (Shield CheapSix)
open Row314LocalizedFootprints (LowDonors)

def b (m : ℕ) := 8434182419797399858+33695156183620386816*m
theorem b_eq (m : ℕ) : b m=Original54Crossed.B 15 (223429532045+892616806656*m) := by
  show _=27154738+37748736*(223429532045+892616806656*m)
  unfold b;ring

namespace D
def d (m : ℕ) := 73532857479385321599378706+293768974166354889453600768*m
def src (m : ℕ) : ℕ := 69798767060510285736910258 + 278851018446969680223535104*m

private theorem gate9_mem : (Row314FootRank.b243_22[0]'(by decide)) ∈ Row314FootRank.b243_22 :=
  List.getElem_mem _
private theorem gate9_form : (Row314FootRank.b243_22[0]'(by decide)).form = ⟨1287442,1179648⟩ := by
  decide +kernel
private theorem ticket_mem :
    (Row314IndependentOwnOne.replace2187_1881[0]'(by decide)) ∈ Row314IndependentOwnOne.replace2187_1881 :=
  List.getElem_mem _
private theorem ticket_form :
    (Row314IndependentOwnOne.replace2187_1881[0]'(by decide)).gate.form = ⟨1123491250,603979776⟩ := by
  decide +kernel

theorem src_cheap (m : ℕ) : CheapSix (src m) := by
  unfold CheapSix
  refine Or.inl ?_
  unfold Row314TwoFamilyIndependentOne.SixDonor
  refine ⟨by unfold src; omega, _, .breplace2187_1881, _, ticket_mem,
    115564742122276433 + 461689330549653504*m, ?_⟩
  rw [ticket_form]; unfold src value; ring

theorem edge (m : ℕ) : Row314CarrySix.Edge (src m) (d m) := by
  unfold Row314CarrySix.Edge
  refine ⟨⟨1222066,1119744⟩, _, .b243_22, _, gate9_mem,
    62334575635600892468 + 249031044995078946816*m, ?_, ?_⟩
  · unfold src value; ring
  · rw [gate9_form]; unfold d value; ring

theorem legacy (m : ℕ) : Row314RebookCompSix.LegacyH1 (d m) := by
  unfold Row314RebookCompSix.LegacyH1
  refine ⟨by unfold d; omega, _, .of243_22, by decide +kernel, _, gate9_mem, ?_⟩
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
def d (m : ℕ) := 35904715566106114041490+143441881917165473366016*m
def src (m : ℕ) : ℕ := 20196402505934689148338 + 80686058578405578768384*m

private theorem gate9_mem : (Row314FootRank.b81_19[0]'(by decide)) ∈ Row314FootRank.b81_19 :=
  List.getElem_mem _
private theorem gate9_form : (Row314FootRank.b81_19[0]'(by decide)).form = ⟨820882,663552⟩ := by
  decide +kernel
private theorem ticket_mem :
    (Row314IndependentOwnOne.replace2187_2059[0]'(by decide)) ∈ Row314IndependentOwnOne.replace2187_2059 :=
  List.getElem_mem _
private theorem ticket_form :
    (Row314IndependentOwnOne.replace2187_2059[0]'(by decide)).gate.form = ⟨124919218,42467328⟩ := by
  decide +kernel

theorem src_cheap (m : ℕ) : CheapSix (src m) := by
  unfold CheapSix
  refine Or.inl ?_
  unfold Row314TwoFamilyIndependentOne.SixDonor
  refine ⟨by unfold src; omega, _, .breplace2187_2059, _, ticket_mem,
    475575070462040 + 1899956092796928*m, ?_⟩
  rw [ticket_form]; unfold src value; ring

theorem edge (m : ℕ) : Row314CarrySix.Edge (src m) (d m) := by
  unfold Row314CarrySix.Edge
  refine ⟨⟨461746,373248⟩, _, .b81_19, _, gate9_mem,
    54109874683681329 + 216172782113783808*m, ?_, ?_⟩
  · unfold src value; ring
  · rw [gate9_form]; unfold d value; ring

theorem legacy (m : ℕ) : Row314RebookCompSix.LegacyH1 (d m) := by
  unfold Row314RebookCompSix.LegacyH1
  refine ⟨by unfold d; omega, _, .of81_19, by decide +kernel, _, gate9_mem, ?_⟩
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
    shortcutStep^[10] (b m)=shortcutStep^[60] (9*D.d m-1) := by
  have hit : pair 10 60 8434182419797399858 661795717314467894394408353 33695156183620386816 2643920767497194005082406912 := by decide +kernel
  have a : (b m)=8434182419797399858+33695156183620386816*m := by unfold b;omega
  have b' : (9*D.d m-1)=661795717314467894394408353+2643920767497194005082406912*m := by unfold D.d;omega
  rw [a,b'];exact lift hit m
#print axioms left
theorem right (m : ℕ) :
    shortcutStep^[10] (9*b m-1)=shortcutStep^[49] (9*E.d m-1) := by
  have hit : pair 10 49 75907641778176598721 323142440094955026373409 303256405652583481344 1290976937254489260294144 := by decide +kernel
  have a : (9*b m-1)=75907641778176598721+303256405652583481344*m := by unfold b;omega
  have b' : (9*E.d m-1)=323142440094955026373409+1290976937254489260294144*m := by unfold E.d;omega
  rw [a,b'];exact lift hit m
#print axioms right
theorem middle (m : ℕ) :
    shortcutStep^[80] (D.d m)=shortcutStep^[69] (E.d m) := by
  have hit : pair 80 69 73532857479385321599378706 35904715566106114041490 293768974166354889453600768 143441881917165473366016 := by decide +kernel
  have a : (D.d m)=73532857479385321599378706+293768974166354889453600768*m := by unfold D.d;omega
  have b' : (E.d m)=35904715566106114041490+143441881917165473366016*m := by unfold E.d;omega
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
  exact (lab (left m)).trans (qd.symm.trans ((lab (middle m)).trans
    (qe.trans (lab (right m)).symm)))

theorem full {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (L m : ℕ) :
    let x:=Original54Crossed.B 15 (223429532045+892616806656*m)
    (TriplingAgreementBelowWith (Row314MiddleFootprints.weight L) P x → Q P x) ∧
    (TriplingAgreementBelowWith (Row314ShieldFloor.joint L) P x → Q P x) := by
  dsimp only
  rw [←b_eq]
  obtain ⟨a,b'⟩:=D.prices L m
  obtain ⟨c,d⟩:=E.prices L m
  exact ⟨buy inv m a c, buy inv m b' d⟩
#print axioms full
end CollatzConjecture.Row314MiddleTwoHelpers.Cell15Row4

namespace CollatzConjecture.Row314MiddleTwoHelpers.Cell15Row3
open Original54HeightOneBook (pair)
open private lift from Collatz.Community.Ledger.Original54HeightOneBook
set_option exponentiation.threshold 2048
set_option maxRecDepth 100000
set_option maxHeartbeats 40000000
open ThreeLowPairRank (Q)
open ThreeHeightSixGateCertificates (value)
open Row314TwoFamilyIndependentFootprints (Shield CheapSix)
open Row314LocalizedFootprints (LowDonors)

def b (m : ℕ) := 12178088662421887282+33695156183620386816*m
theorem b_eq (m : ℕ) : b m=Original54Crossed.B 15 (322609177229+892616806656*m) := by
  show _=27154738+37748736*(322609177229+892616806656*m)
  unfold b;ring

namespace D
def d (m : ℕ) := 5733388148884936700832728722+15863524604983164030494441472*m
def src (m : ℕ) : ℕ := 3225030833747776894218409906 + 8923232590303029767153123328*m

private theorem gate9_mem : (Row314FootRank.b81_73[0]'(by decide)) ∈ Row314FootRank.b81_73 :=
  List.getElem_mem _
private theorem gate9_form : (Row314FootRank.b81_73[0]'(by decide)).form = ⟨1263250,663552⟩ := by
  decide +kernel
private theorem ticket_mem :
    (Row314IndependentOwnOne.replace729_355[0]'(by decide)) ∈ Row314IndependentOwnOne.replace729_355 :=
  List.getElem_mem _
private theorem ticket_form :
    (Row314IndependentOwnOne.replace729_355[0]'(by decide)).gate.form = ⟨378935218,254803968⟩ := by
  decide +kernel

theorem src_cheap (m : ℕ) : CheapSix (src m) := by
  unfold CheapSix
  refine Or.inl ?_
  unfold Row314TwoFamilyIndependentOne.SixDonor
  refine ⟨by unfold src; omega, _, .breplace729_355, _, ticket_mem,
    12656909776804484041 + 35019990702432976896*m, ?_⟩
  rw [ticket_form]; unfold src value; ring

theorem edge (m : ℕ) : Row314CarrySix.Edge (src m) (d m) := by
  unfold Row314CarrySix.Edge
  refine ⟨⟨710578,373248⟩, _, .b81_73, _, gate9_mem,
    8640450407631861106336 + 23906980319527578894336*m, ?_, ?_⟩
  · unfold src value; ring
  · rw [gate9_form]; unfold d value; ring

theorem legacy (m : ℕ) : Row314RebookCompSix.LegacyH1 (d m) := by
  unfold Row314RebookCompSix.LegacyH1
  refine ⟨by unfold d; omega, _, .of81_73, by decide +kernel, _, gate9_mem, ?_⟩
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
def d (m : ℕ) := 386567207536340752701603188626+1069580193942568557512843329536*m
def src (m : ℕ) : ℕ := 91734210382158987213368725426 + 253816393679730624487911063552*m

private theorem gate9_mem : (Row314FootRank.b243_27[0]'(by decide)) ∈ Row314FootRank.b243_27 :=
  List.getElem_mem _
private theorem gate9_form : (Row314FootRank.b243_27[0]'(by decide)).form = ⟨5246866,4718592⟩ := by
  decide +kernel
private theorem ticket_mem :
    (Row314JointOwnOne.tickets81_37[0]'(by decide)) ∈ Row314JointOwnOne.tickets81_37 :=
  List.getElem_mem _
private theorem ticket_form :
    (Row314JointOwnOne.tickets81_37[0]'(by decide)).gate.form = ⟨27529138,18874368⟩ := by
  decide +kernel

theorem src_cheap (m : ℕ) : CheapSix (src m) := by
  unfold CheapSix
  refine Or.inl ?_
  unfold Row314TwoFamilyIndependentOne.SixDonor
  refine ⟨by unfold src; omega, _, .btickets81_37, _, ticket_mem,
    4860253354292921872316 + 13447676429734263128064*m, ?_⟩
  rw [ticket_form]; unfold src value; ring

theorem edge (m : ℕ) : Row314CarrySix.Edge (src m) (d m) := by
  unfold Row314CarrySix.Edge
  refine ⟨⟨1245106,1119744⟩, _, .b243_27, _, gate9_mem,
    81924270531620609008280 + 226673591177742970257408*m, ?_, ?_⟩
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
    shortcutStep^[7] (b m)=shortcutStep^[58] (D.d m) := by
  have hit : pair 7 58 12178088662421887282 5733388148884936700832728722 33695156183620386816 15863524604983164030494441472 := by decide +kernel
  have a : (b m)=12178088662421887282+33695156183620386816*m := by unfold b;omega
  have b' : (D.d m)=5733388148884936700832728722+15863524604983164030494441472*m := by unfold D.d;omega
  rw [a,b'];exact lift hit m
#print axioms left
theorem right (m : ℕ) :
    shortcutStep^[10] (9*b m-1)=shortcutStep^[75] (E.d m) := by
  have hit : pair 10 75 109602797961796985537 386567207536340752701603188626 303256405652583481344 1069580193942568557512843329536 := by decide +kernel
  have a : (9*b m-1)=109602797961796985537+303256405652583481344*m := by unfold b;omega
  have b' : (E.d m)=386567207536340752701603188626+1069580193942568557512843329536*m := by unfold E.d;omega
  rw [a,b'];exact lift hit m
#print axioms right
theorem middle (m : ℕ) :
    shortcutStep^[81] (9*D.d m-1)=shortcutStep^[95] (9*E.d m-1) := by
  have hit : pair 81 95 51600493339964430307494558497 3479104867827066774314428697633 142771721444848476274449973248 9626221745483117017615589965824 := by decide +kernel
  have a : (9*D.d m-1)=51600493339964430307494558497+142771721444848476274449973248*m := by unfold D.d;omega
  have b' : (9*E.d m-1)=3479104867827066774314428697633+9626221745483117017615589965824*m := by unfold E.d;omega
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
    let x:=Original54Crossed.B 15 (322609177229+892616806656*m)
    (TriplingAgreementBelowWith (Row314MiddleFootprints.weight L) P x → Q P x) ∧
    (TriplingAgreementBelowWith (Row314ShieldFloor.joint L) P x → Q P x) := by
  dsimp only
  rw [←b_eq]
  obtain ⟨a,b'⟩:=D.prices L m
  obtain ⟨c,d⟩:=E.prices L m
  exact ⟨buy inv m a c, buy inv m b' d⟩
#print axioms full
end CollatzConjecture.Row314MiddleTwoHelpers.Cell15Row3
