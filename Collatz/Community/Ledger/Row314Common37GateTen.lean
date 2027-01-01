import Collatz.Community.Ledger.Row314B08GateFourInterior
import Collatz.Community.Ledger.Row314RunOneSourceOriginalClient
import Collatz.Community.Ledger.Row314VolunteerAffineByteReplay

namespace CollatzConjecture.Row314Common37GateTen
open ThreeHeightSixGateCertificates (Gate value)
open Row314B08GateFourInterior (caller live32)
open Row314TwoFamilyIndependentFootprints (Shield)
open Row314RunOneSourceOriginal (stock)
open Row314RunOneSourceOriginalClient (Witness)
open Row314VolunteerAffineByteReplay (replay replay_sound)
open private guard_one live_of_guard from Collatz.Community.Ledger.Row314OwnTwoLift

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 3000000

def face (w : ℕ) := 5695480018 + 38654705664*w
def other (w : ℕ) := 51259320161 + 347892350976*w

private def gate : Gate := Row314FootRank.b729_521[10]'(by decide +kernel)
private theorem stored : gate ∈ Row314FootRank.b729_521 := by
  unfold gate
  exact List.getElem_mem (by decide +kernel)

private theorem value_gate (w : ℕ) : value gate.form (3+32*w) = face w := by
  change 2071601362+1207959552*(3+32*w)=face w
  unfold face
  omega

theorem shield (w : ℕ) : Shield (face w) := by
  rw [← value_gate w]
  apply Row314CarrySixShield.Shield.seed
  · apply Row314RebookedFootprints.Shield.seed
    apply Or.inl
    refine ⟨?_, Row314FootRank.b729_521, .of729_521, by decide +kernel,
      gate, stored, ?_⟩
    · rw [value_gate]
      unfold face
      omega
    · simp [value, Nat.add_mod]
  · refine Or.inr ⟨caller (3+32*w), live32 w, ?_⟩
    exact ⟨⟨5760946,3359232⟩, Row314FootRank.b729_521, Row314CarrySix.Book.b729_521,
      gate, stored, 3+32*w, rfl, rfl⟩


theorem registered_stock (w : ℕ) : stock (face w) = 2^30 * face w := by
  let c := face w
  have phase : c%576 = 82 := by dsimp [c, face]; omega
  have live : ThreeRow224Price.Live c := by
    have addr : c = Row314CommonRank.parent (2*(c/576)) := by unfold Row314CommonRank.parent; omega
    rw [addr]; exact live_of_guard (guard_one _)
  have ef : Row314TwoFamilyIndependentPointed.fee c = 2^30 := by
    unfold Row314TwoFamilyIndependentPointed.fee
    rw [Row314TwoFamilyPrice.off_six _ (by omega)]
    exact Row314FlexiblePrice.at_low _ phase (shield w)
  change stock c = 2^30*c
  unfold Row314RunOneSourceOriginal.stock Row314CostedPointed.oldWeight Row314TariffBottom.weight
  rw [ThreeRow314Price.at_open314 live (by omega), ef]

private theorem meeting {x y u d X Y p q : ℕ}
    (first : replay p x u = some (X,Y)) (second : replay q y d = some (X,Y))
    (n : ℕ) : Row314SmallerTransfers.Meets (x+u*n) (y+d*n) :=
  ⟨p, q, (replay_sound p x u X Y first n).trans (replay_sound q y d X Y second n).symm⟩

private abbrev S (v : ℕ) := 39920627478251314 + 64925062108545024*v
private abbrev raw (s : ℕ) := 273737926450 + 990677827584*s

theorem ticket0 (n : ℕ) : Witness (S (13150149492534+17592186044416*n)) := by
  refine ⟨face (153903509171404+205891132094649*n), ?_, ?_, ?_, Or.inl ⟨?_,?_⟩⟩
  · unfold face; omega
  · unfold face; omega
  · rw [registered_stock]; unfold face S; omega
  · have h := meeting (x := 853774272539461700006169102130) (u := 1142173771558787810195599785984) (y := 5949094847677351841112274) (d := 7958661109946400884391936)
      (X := 2974547423838675920556137) (Y := 3979330554973200442195968) (p := 53) (q := 1)
      (by decide +kernel) (by decide +kernel) n
    rw [show S (13150149492534+17592186044416*n) = 853774272539461700006169102130+1142173771558787810195599785984*n by unfold S; omega,
        show face (153903509171404+205891132094649*n) = 5949094847677351841112274+7958661109946400884391936*n by unfold face; omega]
    exact h
  · have h := meeting (x := 7683968452855155300055521919169) (u := 10279563944029090291760398073856) (y := 53541853629096166570010465) (d := 71627949989517607959527424)
      (X := 80312780443644249855015698) (Y := 107441924984276411939291136) (p := 53) (q := 1)
      (by decide +kernel) (by decide +kernel) n
    rw [show 9*S (13150149492534+17592186044416*n)-1 = 7683968452855155300055521919169+10279563944029090291760398073856*n by unfold S; omega,
        show 9*face (153903509171404+205891132094649*n)-1 = 53541853629096166570010465+71627949989517607959527424*n by unfold face; omega]
    exact h

theorem buyer0 (n : ℕ) {P : ℕ → Prop} (inv : ∀ x, P x ↔ P (shortcutStep x))
    (prior : Row314CommonRank.Below Row314CriticalOriginal.old P
      (82+576*(14923+16384*(1092694880789772200+1152921504606846976*n)))) :
    ThreeLowPairRank.Q P (82+576*(14923+16384*(1092694880789772200+1152921504606846976*n))) := by
  refine Row314RunOneSourceOriginalClient.subray (r := 861808197142748520)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ inv n prior
  intro h k atSource
  apply Row314RunOneSourceOriginalClient.funded_of_witness atSource
    (Row314RunOneSourceOriginalClient.selected_stock _)
  have eqn : raw (861808197142748520+1152921504606846976*k) = S (13150149492534+17592186044416*k) := by unfold raw S; omega
  change Witness (raw (861808197142748520+1152921504606846976*k))
  rw [eqn]; exact ticket0 k

theorem ticket1 (n : ℕ) : Witness (S (1838761084382+35184372088832*n)) := by
  refine ⟨face (32280064600211+617673396283947*n), ?_, ?_, ?_, Or.inl ⟨?_,?_⟩⟩
  · unfold face; omega
  · unfold face; omega
  · rw [registered_stock]; unfold face S; omega
  · have h := meeting (x := 119381677606316868345988466482) (u := 2284347543117575620391199571968) (y := 1247776395936067732775122) (d := 23875983329839202653175808)
      (X := 1247776395936067732775122) (Y := 23875983329839202653175808) (p := 53) (q := 0)
      (by decide +kernel) (by decide +kernel) n
    rw [show S (1838761084382+35184372088832*n) = 119381677606316868345988466482+2284347543117575620391199571968*n by unfold S; omega,
        show face (32280064600211+617673396283947*n) = 1247776395936067732775122+23875983329839202653175808*n by unfold face; omega]
    exact h
  · have h := meeting (x := 1074435098456851815113896198337) (u := 20559127888058180583520796147712) (y := 11229987563424609594976097) (d := 214883849968552823878582272)
      (X := 11229987563424609594976097) (Y := 214883849968552823878582272) (p := 53) (q := 0)
      (by decide +kernel) (by decide +kernel) n
    rw [show 9*S (1838761084382+35184372088832*n)-1 = 1074435098456851815113896198337+20559127888058180583520796147712*n by unfold S; omega,
        show 9*face (32280064600211+617673396283947*n)-1 = 11229987563424609594976097+214883849968552823878582272*n by unfold face; omega]
    exact h

theorem buyer1 (n : ℕ) {P : ℕ → Prop} (inv : ∀ x, P x ↔ P (shortcutStep x))
    (prior : Row314CommonRank.Below Row314CriticalOriginal.old P
      (82+576*(14923+16384*(1144307356383098792+2305843009213693952*n)))) :
    ThreeLowPairRank.Q P (82+576*(14923+16384*(1144307356383098792+2305843009213693952*n))) := by
  refine Row314RunOneSourceOriginalClient.subray (r := 120505046426099048)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ inv n prior
  intro h k atSource
  apply Row314RunOneSourceOriginalClient.funded_of_witness atSource
    (Row314RunOneSourceOriginalClient.selected_stock _)
  have eqn : raw (120505046426099048+2305843009213693952*k) = S (1838761084382+35184372088832*k) := by unfold raw S; omega
  change Witness (raw (120505046426099048+2305843009213693952*k))
  rw [eqn]; exact ticket1 k

theorem ticket2 (n : ℕ) : Witness (S (493368749436+2199023255552*n)) := by
  refine ⟨face (46193349754333+205891132094649*n), ?_, ?_, ?_, Or.inl ⟨?_,?_⟩⟩
  · unfold face; omega
  · unfold face; omega
  · rw [registered_stock]; unfold face S; omega
  · have h := meeting (x := 32031996699587408407858857778) (u := 142771721444848476274449973248) (y := 1785590338387954519122130) (d := 7958661109946400884391936)
      (X := 1506591848014836625509299) (Y := 6715120311517275746205696) (p := 54) (q := 5)
      (by decide +kernel) (by decide +kernel) n
    rw [show S (493368749436+2199023255552*n) = 32031996699587408407858857778+142771721444848476274449973248*n by unfold S; omega,
        show face (46193349754333+205891132094649*n) = 1785590338387954519122130+7958661109946400884391936*n by unfold face; omega]
    exact h
  · have h := meeting (x := 288287970296286675670729720001) (u := 1284945493003636286470049759232) (y := 16070313045491590672099169) (d := 71627949989517607959527424)
      (X := 13559326632133529629583675) (Y := 60436082803655481715851264) (p := 54) (q := 5)
      (by decide +kernel) (by decide +kernel) n
    rw [show 9*S (493368749436+2199023255552*n)-1 = 288287970296286675670729720001+1284945493003636286470049759232*n by unfold S; omega,
        show 9*face (46193349754333+205891132094649*n)-1 = 16070313045491590672099169+71627949989517607959527424*n by unfold face; omega]
    exact h

theorem buyer2 (n : ℕ) {P : ℕ → Prop} (inv : ∀ x, P x ↔ P (shortcutStep x))
    (prior : Row314CommonRank.Below Row314CriticalOriginal.old P
      (82+576*(14923+16384*(60296039524906920+144115188075855872*n)))) :
    ThreeLowPairRank.Q P (82+576*(14923+16384*(60296039524906920+144115188075855872*n))) := by
  refine Row314RunOneSourceOriginalClient.subray (r := 32333414363077992)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ inv n prior
  intro h k atSource
  apply Row314RunOneSourceOriginalClient.funded_of_witness atSource
    (Row314RunOneSourceOriginalClient.selected_stock _)
  have eqn : raw (32333414363077992+144115188075855872*k) = S (493368749436+2199023255552*k) := by unfold raw S; omega
  change Witness (raw (32333414363077992+144115188075855872*k))
  rw [eqn]; exact ticket2 k

theorem ticket3 (n : ℕ) : Witness (S (16398973459196+17592186044416*n)) := by
  refine ⟨face (1727336717541268+1853020188851841*n), ?_, ?_, ?_, Or.inl ⟨?_,?_⟩⟩
  · unfold face; omega
  · unfold face; omega
  · rw [registered_stock]; unfold face S; omega
  · have h := meeting (x := 1064704370354721658483271092018) (u := 1142173771558787810195599785984) (y := 66769692399177626008821970) (d := 71627949989517607959527424)
      (X := 50077269299383219506616478) (Y := 53720962492138205969645568) (p := 54) (q := 2)
      (by decide +kernel) (by decide +kernel) n
    rw [show S (16398973459196+17592186044416*n) = 1064704370354721658483271092018+1142173771558787810195599785984*n by unfold S; omega,
        show face (1727336717541268+1853020188851841*n) = 66769692399177626008821970+71627949989517607959527424*n by unfold face; omega]
    exact h
  · have h := meeting (x := 9582339333192494926349439828161) (u := 10279563944029090291760398073856) (y := 600927231592598634079397729) (d := 644651549905658471635746816)
      (X := 450695423694448975559548297) (Y := 483488662429243853726810112) (p := 54) (q := 2)
      (by decide +kernel) (by decide +kernel) n
    rw [show 9*S (16398973459196+17592186044416*n)-1 = 9582339333192494926349439828161+10279563944029090291760398073856*n by unfold S; omega,
        show 9*face (1727336717541268+1853020188851841*n)-1 = 600927231592598634079397729+644651549905658471635746816*n by unfold face; omega]
    exact h

theorem buyer3 (n : ℕ) {P : ℕ → Prop} (inv : ∀ x, P x ↔ P (shortcutStep x))
    (prior : Row314CommonRank.Below Row314CriticalOriginal.old P
      (82+576*(14923+16384*(97661844503574440+1152921504606846976*n)))) :
    ThreeLowPairRank.Q P (82+576*(14923+16384*(97661844503574440+1152921504606846976*n))) := by
  refine Row314RunOneSourceOriginalClient.subray (r := 1074723124621909352)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ inv n prior
  intro h k atSource
  apply Row314RunOneSourceOriginalClient.funded_of_witness atSource
    (Row314RunOneSourceOriginalClient.selected_stock _)
  have eqn : raw (1074723124621909352+1152921504606846976*k) = S (16398973459196+17592186044416*k) := by unfold raw S; omega
  change Witness (raw (1074723124621909352+1152921504606846976*k))
  rw [eqn]; exact ticket3 k

theorem ticket4 (n : ℕ) : Witness (S (2314392583082+4398046511104*n)) := by
  refine ⟨face (325039474575309+617673396283947*n), ?_, ?_, ?_, Or.inl ⟨?_,?_⟩⟩
  · unfold face; omega
  · unfold face; omega
  · rw [registered_stock]; unfold face S; omega
  · have h := meeting (x := 150262082200194720187535935282) (u := 285543442889696952548899946496) (y := 12564305218889786492330194) (d := 23875983329839202653175808)
      (X := 7067421685625504901935735) (Y := 13430240623034551492411392) (p := 54) (q := 4)
      (by decide +kernel) (by decide +kernel) n
    rw [show S (2314392583082+4398046511104*n) = 150262082200194720187535935282+285543442889696952548899946496*n by unfold S; omega,
        show face (325039474575309+617673396283947*n) = 12564305218889786492330194+23875983329839202653175808*n by unfold face; omega]
    exact h
  · have h := meeting (x := 1352358739801752481687823417537) (u := 2569890986007272572940099518464) (y := 113078746970008078430971745) (d := 214883849968552823878582272)
      (X := 63606795170629544117421607) (Y := 120872165607310963431702528) (p := 54) (q := 4)
      (by decide +kernel) (by decide +kernel) n
    rw [show 9*S (2314392583082+4398046511104*n)-1 = 1352358739801752481687823417537+2569890986007272572940099518464*n by unfold S; omega,
        show 9*face (325039474575309+617673396283947*n)-1 = 113078746970008078430971745+214883849968552823878582272*n by unfold face; omega]
    exact h

theorem buyer4 (n : ℕ) {P : ℕ → Prop} (inv : ∀ x, P x ↔ P (shortcutStep x))
    (prior : Row314CommonRank.Below Row314CriticalOriginal.old P
      (82+576*(14923+16384*(260653265112840104+288230376151711744*n)))) :
    ThreeLowPairRank.Q P (82+576*(14923+16384*(260653265112840104+288230376151711744*n))) := by
  refine Row314RunOneSourceOriginalClient.subray (r := 151676032324902248)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ inv n prior
  intro h k atSource
  apply Row314RunOneSourceOriginalClient.funded_of_witness atSource
    (Row314RunOneSourceOriginalClient.selected_stock _)
  have eqn : raw (151676032324902248+288230376151711744*k) = S (2314392583082+4398046511104*k) := by unfold raw S; omega
  change Witness (raw (151676032324902248+288230376151711744*k))
  rw [eqn]; exact ticket4 k

theorem ticket5 (n : ℕ) : Witness (S (17076545955802+17592186044416*n)) := by
  refine ⟨face (1798706785618748+1853020188851841*n), ?_, ?_, ?_, Or.inl ⟨?_,?_⟩⟩
  · unfold face; omega
  · unfold face; omega
  · rw [registered_stock]; unfold face S; omega
  · have h := meeting (x := 1108695806779908120961109280562) (u := 1142173771558787810195599785984) (y := 69528481373932257755668690) (d := 71627949989517607959527424)
      (X := 52146361030449193316751518) (Y := 53720962492138205969645568) (p := 54) (q := 2)
      (by decide +kernel) (by decide +kernel) n
    rw [show S (17076545955802+17592186044416*n) = 1108695806779908120961109280562+1142173771558787810195599785984*n by unfold S; omega,
        show face (1798706785618748+1853020188851841*n) = 69528481373932257755668690+71627949989517607959527424*n by unfold face; omega]
    exact h
  · have h := meeting (x := 9978262261019173088649983525057) (u := 10279563944029090291760398073856) (y := 625756332365390319801018209) (d := 644651549905658471635746816)
      (X := 469317249274042739850763657) (Y := 483488662429243853726810112) (p := 54) (q := 2)
      (by decide +kernel) (by decide +kernel) n
    rw [show 9*S (17076545955802+17592186044416*n)-1 = 9978262261019173088649983525057+10279563944029090291760398073856*n by unfold S; omega,
        show 9*face (1798706785618748+1853020188851841*n)-1 = 625756332365390319801018209+644651549905658471635746816*n by unfold face; omega]
    exact h

theorem buyer5 (n : ℕ) {P : ℕ → Prop} (inv : ∀ x, P x ↔ P (shortcutStep x))
    (prior : Row314CommonRank.Below Row314CriticalOriginal.old P
      (82+576*(14923+16384*(1027931623794456488+1152921504606846976*n)))) :
    ThreeLowPairRank.Q P (82+576*(14923+16384*(1027931623794456488+1152921504606846976*n))) := by
  refine Row314RunOneSourceOriginalClient.subray (r := 1119128515759480168)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ inv n prior
  intro h k atSource
  apply Row314RunOneSourceOriginalClient.funded_of_witness atSource
    (Row314RunOneSourceOriginalClient.selected_stock _)
  have eqn : raw (1119128515759480168+1152921504606846976*k) = S (17076545955802+17592186044416*k) := by unfold raw S; omega
  change Witness (raw (1119128515759480168+1152921504606846976*k))
  rw [eqn]; exact ticket5 k

theorem ticket6 (n : ℕ) : Witness (S (41505893187390+70368744177664*n)) := by
  refine ⟨face (364324904621388+617673396283947*n), ?_, ?_, ?_, Or.inl ⟨?_,?_⟩⟩
  · unfold face; omega
  · unfold face; omega
  · rw [registered_stock]; unfold face S; omega
  · have h := meeting (x := 2694772693061971460974162298674) (u := 4568695086235151240782399143936) (y := 14082871954204632194621650) (d := 23875983329839202653175808)
      (X := 14082871954204632194621650) (Y := 23875983329839202653175808) (p := 54) (q := 0)
      (by decide +kernel) (by decide +kernel) n
    rw [show S (41505893187390+70368744177664*n) = 2694772693061971460974162298674+4568695086235151240782399143936*n by unfold S; omega,
        show face (364324904621388+617673396283947*n) = 14082871954204632194621650+23875983329839202653175808*n by unfold face; omega]
    exact h
  · have h := meeting (x := 24252954237557743148767460688065) (u := 41118255776116361167041592295424) (y := 126745847587841689751594849) (d := 214883849968552823878582272)
      (X := 126745847587841689751594849) (Y := 214883849968552823878582272) (p := 54) (q := 0)
      (by decide +kernel) (by decide +kernel) n
    rw [show 9*S (41505893187390+70368744177664*n)-1 = 24252954237557743148767460688065+41118255776116361167041592295424*n by unfold S; omega,
        show 9*face (364324904621388+617673396283947*n)-1 = 126745847587841689751594849+214883849968552823878582272*n by unfold face; omega]
    exact h

theorem buyer6 (n : ℕ) {P : ℕ → Prop} (inv : ∀ x, P x ↔ P (shortcutStep x))
    (prior : Row314CommonRank.Below Row314CriticalOriginal.old P
      (82+576*(14923+16384*(1824791602232866728+4611686018427387904*n)))) :
    ThreeLowPairRank.Q P (82+576*(14923+16384*(1824791602232866728+4611686018427387904*n))) := by
  refine Row314RunOneSourceOriginalClient.subray (r := 2720130215928831336)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ inv n prior
  intro h k atSource
  apply Row314RunOneSourceOriginalClient.funded_of_witness atSource
    (Row314RunOneSourceOriginalClient.selected_stock _)
  have eqn : raw (2720130215928831336+4611686018427387904*k) = S (41505893187390+70368744177664*k) := by unfold raw S; omega
  change Witness (raw (2720130215928831336+4611686018427387904*k))
  rw [eqn]; exact ticket6 k

theorem ticket7 (n : ℕ) : Witness (S (16060187210893+17592186044416*n)) := by
  refine ⟨face (1691651683502528+1853020188851841*n), ?_, ?_, ?_, Or.inl ⟨?_,?_⟩⟩
  · unfold face; omega
  · unfold face; omega
  · rw [registered_stock]; unfold face S; omega
  · have h := meeting (x := 1042708652142128427244351997746) (u := 1142173771558787810195599785984) (y := 65390297911800310135398610) (d := 71627949989517607959527424)
      (X := 49042723433850232601548958) (Y := 53720962492138205969645568) (p := 54) (q := 2)
      (by decide +kernel) (by decide +kernel) n
    rw [show S (16060187210893+17592186044416*n) = 1042708652142128427244351997746+1142173771558787810195599785984*n by unfold S; omega,
        show face (1691651683502528+1853020188851841*n) = 65390297911800310135398610+71627949989517607959527424*n by unfold face; omega]
    exact h
  · have h := meeting (x := 9384377869279155845199167979713) (u := 10279563944029090291760398073856) (y := 588512681206202791218587489) (d := 644651549905658471635746816)
      (X := 441384510904652093413940617) (Y := 483488662429243853726810112) (p := 54) (q := 2)
      (by decide +kernel) (by decide +kernel) n
    rw [show 9*S (16060187210893+17592186044416*n)-1 = 9384377869279155845199167979713+10279563944029090291760398073856*n by unfold S; omega,
        show 9*face (1691651683502528+1853020188851841*n)-1 = 588512681206202791218587489+644651549905658471635746816*n by unfold face; omega]
    exact h

theorem buyer7 (n : ℕ) {P : ℕ → Prop} (inv : ∀ x, P x ↔ P (shortcutStep x))
    (prior : Row314CommonRank.Below Row314CriticalOriginal.old P
      (82+576*(14923+16384*(785448459464980392+1152921504606846976*n)))) :
    ThreeLowPairRank.Q P (82+576*(14923+16384*(785448459464980392+1152921504606846976*n))) := by
  refine Row314RunOneSourceOriginalClient.subray (r := 1052520429053123944)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ inv n prior
  intro h k atSource
  apply Row314RunOneSourceOriginalClient.funded_of_witness atSource
    (Row314RunOneSourceOriginalClient.selected_stock _)
  have eqn : raw (1052520429053123944+1152921504606846976*k) = S (16060187210893+17592186044416*k) := by unfold raw S; omega
  change Witness (raw (1052520429053123944+1152921504606846976*k))
  rw [eqn]; exact ticket7 k

#print axioms registered_stock
#print axioms buyer0
#print axioms buyer1
#print axioms buyer2
#print axioms buyer3
#print axioms buyer4
#print axioms buyer5
#print axioms buyer6
#print axioms buyer7
end CollatzConjecture.Row314Common37GateTen
