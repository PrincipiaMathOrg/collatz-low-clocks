import Collatz.Community.Ledger.Row314Bridge65ShieldTables
import Collatz.Community.Ledger.Row314TwoFamilyIndependentFootprints
import Collatz.Community.Ledger.Row314RebookedFootprints
import Collatz.Community.Ledger.Row314RebookCompSixCore
import Collatz.Community.Ledger.Row314WideSixData
import Collatz.Community.Ledger.Row314RepriceLower
import Collatz.Community.Ledger.Row314ConditionalInteriorCore
import Collatz.Community.Ledger.Row314CarrySixCatalog
import Collatz.Community.Ledger.Row314FootData

namespace CollatzConjecture.Row314H65SeedExclusion

open ThreeHeightSixGateCertificates (Form value Gate)
open Row314Bridge65ShieldTables (forms Pe ne_of_Pe value_mod)

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 4096

/-- The 46 pullback pairs `(gate form, helper form, book source form, σ₀, M, t₀)`
for which a catalogue gate progression meets a helper progression. Every
other (gate, helper) pair is disjoint by the `Pe` gcd test. -/
def pairData : List (Form × Form × Form × ℕ × ℕ × ℕ) := [
(⟨28808513938,19327352832⟩,⟨7547328635977557872675218,8160249282398746929266688⟩,⟨1669042,1119744⟩,390499863151540,1,0),
(⟨32409580690,21743271936⟩,⟨8490744715474752606762130,9180280442698590295425024⟩,⟨1669042,1119744⟩,390499863151540,1,0),
(⟨20665810,15116544⟩,⟨1171499589454546,1266637395197952⟩,⟨1530802,1119744⟩,233688107373,6561,2788),
(⟨3820136338,2448880128⟩,⟨160880987026,173946175488⟩,⟨5240242,3359232⟩,590402,59049,8311),
(⟨3820136338,2448880128⟩,⟨1199615579601535378,1297036692682702848⟩,⟨5240242,3359232⟩,3139694754837,531441,5927),
(⟨196776658,136048896⟩,⟨1171499589454546,1266637395197952⟩,⟨14576050,10077696⟩,63168756536,59049,6784),
(⟨1120663954,1088391168⟩,⟨1199615579601535378,1297036692682702848⟩,⟨1152946,1119744⟩,18213866459681,59049,15283),
(⟨1120663954,1088391168⟩,⟨7547328635977557872675218,8160249282398746929266688⟩,⟨1152946,1119744⟩,69389109732241029762,19683,9254),
(⟨80106942610,58773123072⟩,⟨2399231159203070098,2594073385365405696⟩,⟨1526194,1119744⟩,47763985137443,1594323,1082173),
(⟨22905298,15116544⟩,⟨1171499589454546,1266637395197952⟩,⟨1696690,1119744⟩,518746677537,6561,6190),
(⟨99697983634,58773123072⟩,⟨2399231159203070098,2594073385365405696⟩,⟨1899442,1119744⟩,851489019000,1594323,19291),
(⟨45860050,45349632⟩,⟨1171499589454546,1266637395197952⟩,⟨3397042,3359232⟩,322231953074,19683,11536),
(⟨59794642,45349632⟩,⟨1171499589454546,1266637395197952⟩,⟨4429234,3359232⟩,241540770514,19683,8647),
(⟨19136946898,9795520512⟩,⟨1171499589454546,1266637395197952⟩,⟨6562738,3359232⟩,10192679133,531441,78824),
(⟨90027730,45349632⟩,⟨1171499589454546,1266637395197952⟩,⟨6668722,3359232⟩,424792708476,19683,15208),
(⟨2445865426,1224440064⟩,⟨1171499589454546,1266637395197952⟩,⟨6710194,3359232⟩,469426615521,531441,453787),
(⟨9534189970,7346640384⟩,⟨160880987026,173946175488⟩,⟨13078450,10077696⟩,2060935,177147,87043),
(⟨9534189970,7346640384⟩,⟨1199615579601535378,1297036692682702848⟩,⟨13078450,10077696⟩,219971546804344,1594323,1245956),
(⟨21625767442,16529940864⟩,⟨1199615579601535378,1297036692682702848⟩,⟨13184434,10077696⟩,1078714510237373,14348907,13747557),
(⟨21625767442,16529940864⟩,⟨2399231159203070098,2594073385365405696⟩,⟨13184434,10077696⟩,746189043985383,14348907,4754861),
(⟨21625767442,16529940864⟩,⟨9371996715636370,10133099161583616⟩,⟨13184434,10077696⟩,1394156324811,14348907,2274261),
(⟨6753978904978,4760622968832⟩,⟨1199615579601535378,1297036692682702848⟩,⟨42892210,30233088⟩,34565091392771,129140163,126867164),
(⟨19172818,15116544⟩,⟨1171499589454546,1266637395197952⟩,⟨1420210,1119744⟩,43649060597,6561,520),
(⟨15176431954,8264970432⟩,⟨1199615579601535378,1297036692682702848⟩,⟨2056114,1119744⟩,1096565653605963,14348907,6987529),
(⟨15176431954,8264970432⟩,⟨7547328635977557872675218,8160249282398746929266688⟩,⟨2056114,1119744⟩,2173489357362152495531,4782969,2201381),
(⟨15176431954,8264970432⟩,⟨2399231159203070098,2594073385365405696⟩,⟨2056114,1119744⟩,431514721101983,14348907,1374847),
(⟨15176431954,8264970432⟩,⟨1171499589454546,1266637395197952⟩,⟨2056114,1119744⟩,748683142978,14348907,4885252),
(⟨15176431954,8264970432⟩,⟨9371996715636370,10133099161583616⟩,⟨2056114,1119744⟩,15048294490215,14348907,12274004),
(⟨37908684946,19591041024⟩,⟨2399231159203070098,2594073385365405696⟩,⟨2166706,1119744⟩,34403864284598,531441,259825),
(⟨55937746,45349632⟩,⟨1171499589454546,1266637395197952⟩,⟨4143538,3359232⟩,200063994432,19683,7162),
(⟨86170834,45349632⟩,⟨1171499589454546,1266637395197952⟩,⟨6383026,3359232⟩,383315932394,19683,13723),
(⟨33728528530,19591041024⟩,⟨2399231159203070098,2594073385365405696⟩,⟨17350066,10077696⟩,51896443998664,531441,391933),
(⟨6230707858,5509980288⟩,⟨1199615579601535378,1297036692682702848⟩,⟨34187698,30233088⟩,696344045687654,4782969,2958159),
(⟨6230707858,5509980288⟩,⟨2399231159203070098,2594073385365405696⟩,⟨34187698,30233088⟩,1950567460616932,4782969,4143131),
(⟨6230707858,5509980288⟩,⟨9371996715636370,10133099161583616⟩,⟨34187698,30233088⟩,6453867368080,4782969,3509358),
(⟨207103186,136048896⟩,⟨1171499589454546,1266637395197952⟩,⟨15340978,10077696⟩,5604018822,59049,601),
(⟨82680807826,52242776064⟩,⟨1199615579601535378,1297036692682702848⟩,⟨15949234,10077696⟩,123066076285,177147,4956),
(⟨492454744210,297538935552⟩,⟨1199615579601535378,1297036692682702848⟩,⟨150115762,90699264⟩,539130709246883,129140163,123676051),
(⟨492454744210,297538935552⟩,⟨7547328635977557872675218,8160249282398746929266688⟩,⟨150115762,90699264⟩,749660268310021907899,43046721,27334105),
(⟨492454744210,297538935552⟩,⟨8490744715474752606762130,9180280442698590295425024⟩,⟨150115762,90699264⟩,72024544504624020204,4782969,2334362),
(⟨492454744210,297538935552⟩,⟨2399231159203070098,2594073385365405696⟩,⟨150115762,90699264⟩,645757061882064,129140163,74068015),
(⟨492454744210,297538935552⟩,⟨9371996715636370,10133099161583616⟩,⟨150115762,90699264⟩,381180598194,129140163,11192633),
(⟨796648402,408146688⟩,⟨1171499589454546,1266637395197952⟩,⟨59010994,30233088⟩,307287902877,177147,99016),
(⟨4197870802,3673320192⟩,⟨1171499589454546,1266637395197952⟩,⟨310953394,272097792⟩,258117691162,1594323,748555),
(⟨5739758290,3673320192⟩,⟨1171499589454546,1266637395197952⟩,⟨425167282,272097792⟩,516027826072,1594323,1496509),
(⟨6238604242,3673320192⟩,⟨1171499589454546,1266637395197952⟩,⟨462118834,272097792⟩,502453608445,1594323,1457143)
]

theorem needed_aux {gs : List Gate} (h : Row314WideSix.Chosen gs) :
    ∀ g ∈ gs, ∀ f ∈ forms, Pe g.form.constant g.form.slope f := by
  cases h <;> decide +kernel

theorem needed_not {f : Form} (hf : f ∈ forms) (t : ℕ) :
    ¬ Row314WideSix.Needed (value f t) := by
  rintro ⟨_, _, gs, hc, g, hg, σ, eq⟩
  exact (ne_of_Pe (needed_aux hc g hg f hf) σ t) (by simpa [value] using eq.symm)

def rays : List (ℕ × ℕ) := [
(123919282,63700992),
(146867122,75497472),
(363106738,339738624),
(610846642,362797056),
(1601921458,1207959552),
(2316852658,1811939328),
(3604323250,2717908992),
(3672876466,2717908992),
(4593941938,3623878656),
(6107508658,3057647616),
(6436764082,4831838208),
(7422300082,5804752896),
(10042519474,6879707136),
(14119604146,9663676416)
]

def directRays : List (ℕ × ℕ) := [
(169400530,143327232),
(217176274,143327232),
(301156498,254803968),
(386091154,254803968),
(5086988434,4831838208),
(5144340754,2579890176),
(23149533394,11609505792),
(41154726034,20639121408),
(94931992018,77309411328),
(136744552594,77309411328),
(154156157074,77309411328),
(161728380370,154618822656),
(173067324562,97844723712),
(200822465746,173946175488),
(280554874066,173946175488),
(357017716882,309237645312),
(498764220562,309237645312),
(1112012375698,660451885056),
(1387729143442,1174136684544),
(1451960903314,1391569403904),
(1471344879250,1391569403904),
(1625963701906,1391569403904),
(1761198548626,1391569403904),
(1779108038290,1174136684544),
(1779342873490,1391569403904),
(2089820169874,1391569403904),
(2225055016594,1391569403904),
(2379673839250,1391569403904),
(2399057815186,1391569403904),
(5004055690642,2972033482752),
(6005282197906,4696546738176),
(6244781145490,5283615080448),
(6728384849554,4174708211712),
(7346860140178,4174708211712),
(7482094986898,4174708211712),
(8005986172306,5283615080448),
(8100570277522,4174708211712),
(8896099005586,5283615080448),
(11101833147538,9393093476352),
(14232864306322,9393093476352),
(27023769890578,21134460321792),
(189640977565330,95105071448064),
(853384399043986,427972821516288),
(1517127820522642,760840571584512)
]

theorem direct_aux {f : Form} (hf : f ∈ forms) (t : ℕ) :
    ∀ {b : ℕ}, Row314RepriceLower.DirectImages b → b = value f t → False := by
  have hcert : ∀ p ∈ directRays, ∀ f ∈ forms, Pe p.1 p.2 f := by decide +kernel
  intro b h
  induction h with
  | ray0 t' => intro hb; exact (ne_of_Pe (hcert (169400530,143327232) (by decide) f hf) t' t) hb
  | ray1 t' => intro hb; exact (ne_of_Pe (hcert (217176274,143327232) (by decide) f hf) t' t) hb
  | ray2 t' => intro hb; exact (ne_of_Pe (hcert (301156498,254803968) (by decide) f hf) t' t) hb
  | ray3 t' => intro hb; exact (ne_of_Pe (hcert (386091154,254803968) (by decide) f hf) t' t) hb
  | ray4 t' => intro hb; exact (ne_of_Pe (hcert (5086988434,4831838208) (by decide) f hf) t' t) hb
  | ray5 t' => intro hb; exact (ne_of_Pe (hcert (5144340754,2579890176) (by decide) f hf) t' t) hb
  | ray6 t' => intro hb; exact (ne_of_Pe (hcert (23149533394,11609505792) (by decide) f hf) t' t) hb
  | ray7 t' => intro hb; exact (ne_of_Pe (hcert (41154726034,20639121408) (by decide) f hf) t' t) hb
  | ray8 t' => intro hb; exact (ne_of_Pe (hcert (94931992018,77309411328) (by decide) f hf) t' t) hb
  | ray9 t' => intro hb; exact (ne_of_Pe (hcert (136744552594,77309411328) (by decide) f hf) t' t) hb
  | ray10 t' => intro hb; exact (ne_of_Pe (hcert (154156157074,77309411328) (by decide) f hf) t' t) hb
  | ray11 t' => intro hb; exact (ne_of_Pe (hcert (161728380370,154618822656) (by decide) f hf) t' t) hb
  | ray12 t' => intro hb; exact (ne_of_Pe (hcert (173067324562,97844723712) (by decide) f hf) t' t) hb
  | ray13 t' => intro hb; exact (ne_of_Pe (hcert (200822465746,173946175488) (by decide) f hf) t' t) hb
  | ray14 t' => intro hb; exact (ne_of_Pe (hcert (280554874066,173946175488) (by decide) f hf) t' t) hb
  | ray15 t' => intro hb; exact (ne_of_Pe (hcert (357017716882,309237645312) (by decide) f hf) t' t) hb
  | ray16 t' => intro hb; exact (ne_of_Pe (hcert (498764220562,309237645312) (by decide) f hf) t' t) hb
  | ray17 t' => intro hb; exact (ne_of_Pe (hcert (1112012375698,660451885056) (by decide) f hf) t' t) hb
  | ray18 t' => intro hb; exact (ne_of_Pe (hcert (1387729143442,1174136684544) (by decide) f hf) t' t) hb
  | ray19 t' => intro hb; exact (ne_of_Pe (hcert (1451960903314,1391569403904) (by decide) f hf) t' t) hb
  | ray20 t' => intro hb; exact (ne_of_Pe (hcert (1471344879250,1391569403904) (by decide) f hf) t' t) hb
  | ray21 t' => intro hb; exact (ne_of_Pe (hcert (1625963701906,1391569403904) (by decide) f hf) t' t) hb
  | ray22 t' => intro hb; exact (ne_of_Pe (hcert (1761198548626,1391569403904) (by decide) f hf) t' t) hb
  | ray23 t' => intro hb; exact (ne_of_Pe (hcert (1779108038290,1174136684544) (by decide) f hf) t' t) hb
  | ray24 t' => intro hb; exact (ne_of_Pe (hcert (1779342873490,1391569403904) (by decide) f hf) t' t) hb
  | ray25 t' => intro hb; exact (ne_of_Pe (hcert (2089820169874,1391569403904) (by decide) f hf) t' t) hb
  | ray26 t' => intro hb; exact (ne_of_Pe (hcert (2225055016594,1391569403904) (by decide) f hf) t' t) hb
  | ray27 t' => intro hb; exact (ne_of_Pe (hcert (2379673839250,1391569403904) (by decide) f hf) t' t) hb
  | ray28 t' => intro hb; exact (ne_of_Pe (hcert (2399057815186,1391569403904) (by decide) f hf) t' t) hb
  | ray29 t' => intro hb; exact (ne_of_Pe (hcert (5004055690642,2972033482752) (by decide) f hf) t' t) hb
  | ray30 t' => intro hb; exact (ne_of_Pe (hcert (6005282197906,4696546738176) (by decide) f hf) t' t) hb
  | ray31 t' => intro hb; exact (ne_of_Pe (hcert (6244781145490,5283615080448) (by decide) f hf) t' t) hb
  | ray32 t' => intro hb; exact (ne_of_Pe (hcert (6728384849554,4174708211712) (by decide) f hf) t' t) hb
  | ray33 t' => intro hb; exact (ne_of_Pe (hcert (7346860140178,4174708211712) (by decide) f hf) t' t) hb
  | ray34 t' => intro hb; exact (ne_of_Pe (hcert (7482094986898,4174708211712) (by decide) f hf) t' t) hb
  | ray35 t' => intro hb; exact (ne_of_Pe (hcert (8005986172306,5283615080448) (by decide) f hf) t' t) hb
  | ray36 t' => intro hb; exact (ne_of_Pe (hcert (8100570277522,4174708211712) (by decide) f hf) t' t) hb
  | ray37 t' => intro hb; exact (ne_of_Pe (hcert (8896099005586,5283615080448) (by decide) f hf) t' t) hb
  | ray38 t' => intro hb; exact (ne_of_Pe (hcert (11101833147538,9393093476352) (by decide) f hf) t' t) hb
  | ray39 t' => intro hb; exact (ne_of_Pe (hcert (14232864306322,9393093476352) (by decide) f hf) t' t) hb
  | ray40 t' => intro hb; exact (ne_of_Pe (hcert (27023769890578,21134460321792) (by decide) f hf) t' t) hb
  | ray41 t' => intro hb; exact (ne_of_Pe (hcert (189640977565330,95105071448064) (by decide) f hf) t' t) hb
  | ray42 t' => intro hb; exact (ne_of_Pe (hcert (853384399043986,427972821516288) (by decide) f hf) t' t) hb
  | ray43 t' => intro hb; exact (ne_of_Pe (hcert (1517127820522642,760840571584512) (by decide) f hf) t' t) hb
theorem direct_not {f : Form} (hf : f ∈ forms) (t : ℕ) :
    ¬ Row314RepriceLower.DirectImages (value f t) :=
  fun h => direct_aux hf t h rfl

theorem transition_aux {fr : Form} {rs : List Row314FootInterior.Receipt}
    (h : Row314ConditionalInterior.Registered fr rs) :
    ∀ r ∈ rs, ∀ f ∈ forms, Pe r.gate.form.constant r.gate.form.slope f := by
  cases h <;> decide +kernel

theorem transition_not {b : ℕ} {f : Form} (hf : f ∈ forms) (t : ℕ) :
    ¬ Row314ConditionalInterior.Transition b (value f t) := by
  rintro ⟨_, fr, rs, hreg, r, hr, τ, _, eq⟩
  exact (ne_of_Pe (transition_aux hreg r hr f hf) τ t) (by simpa [value] using eq.symm)

theorem pair_cert_comp {gs : List Gate} (hbook : Row314FootRank.CompanionBook gs) :
    ∀ g ∈ gs, ∀ f ∈ forms,
      Pe g.form.constant g.form.slope f ∨ ∃ x ∈ pairData, x.1 = g.form ∧ x.2.1 = f := by
  cases hbook <;> decide +kernel

theorem pair_cert_book {f' : Form} {gs : List Gate} (hbook : Row314CarrySix.Book f' gs) :
    ∀ g ∈ gs, ∀ f ∈ forms,
      Pe g.form.constant g.form.slope f ∨
        ∃ x ∈ pairData, x.1 = g.form ∧ x.2.1 = f ∧ x.2.2.1 = f' := by
  cases hbook <;> decide +kernel

/-- A congruence between the helper progression and a gate progression forces
the parameter into the pair class. -/
theorem class_of_congr {gc gs fc fs M t0 t : ℕ} (hgspos : 0 < gs)
    (hgs : gs = Nat.gcd fs gs * M)
    (hpair : (fc + fs * t0) % gs = gc % gs)
    (hcong : (fc + fs * t) % gs = gc % gs) : t % M = t0 % M := by
  have hdpos : 0 < Nat.gcd fs gs := Nat.gcd_pos_of_pos_right fs hgspos
  obtain ⟨fs', hfs⟩ : ∃ u, fs = Nat.gcd fs gs * u :=
    ⟨fs / Nat.gcd fs gs, (Nat.mul_div_cancel' (Nat.gcd_dvd_left fs gs)).symm⟩
  have hfs' : fs' = fs / Nat.gcd fs gs := by
    have e := (Nat.mul_div_cancel_left fs' hdpos).symm
    rwa [← hfs] at e
  have hcop : Nat.Coprime fs' M := by
    have hM : M = gs / Nat.gcd fs gs :=
      (Nat.mul_div_cancel_left M hdpos).symm.trans
        (congrArg (· / Nat.gcd fs gs) hgs).symm
    rw [hfs', hM]; exact Nat.coprime_div_gcd_div_gcd hdpos
  have heq : (fc + fs * t) % gs = (fc + fs * t0) % gs := by rw [hcong, hpair]
  have key : ∀ {a b : ℕ}, a ≤ b → (fc + fs * a) % gs = (fc + fs * b) % gs → a % M = b % M := by
    intro a b hab hmod
    have hdvd : gs ∣ fs * (b - a) := by
      have h1 : (fc + fs * a) ≡ (fc + fs * b) [MOD gs] := hmod
      have h2 := (Nat.modEq_iff_dvd' (Nat.add_le_add_left
        (Nat.mul_le_mul_left fs hab) fc)).mp h1
      have hsub : (fc + fs * b) - (fc + fs * a) = fs * (b - a) := by
        rw [Nat.mul_sub_left_distrib]; omega
      rwa [hsub] at h2
    have hdvd2 : M ∣ b - a := by
      have hdvd' : Nat.gcd fs gs * M ∣ Nat.gcd fs gs * (fs' * (b - a)) := by
        rw [← hgs, ← mul_assoc, ← hfs]; exact hdvd
      exact hcop.symm.dvd_of_dvd_mul_left ((Nat.mul_dvd_mul_iff_left hdpos).mp hdvd')
    exact (Nat.modEq_iff_dvd' hab).mpr hdvd2
  rcases le_total t0 t with hle | hle
  · exact (key hle heq.symm).symm
  · exact key hle heq

theorem pe_contra_mod {g : Gate} {f : Form}
    (hpe : Pe g.form.constant g.form.slope f) (t : ℕ)
    (hcong : (value f t) % g.form.slope = g.form.constant % g.form.slope) : False := by
  apply hpe
  have h1 := value_mod f (Nat.gcd_dvd_right g.form.slope f.slope) t
  have h2 : (value f t) % Nat.gcd g.form.slope f.slope =
      g.form.constant % Nat.gcd g.form.slope f.slope := by
    rw [← Nat.mod_mod_of_dvd (value f t) (Nat.gcd_dvd_left g.form.slope f.slope), hcong,
      Nat.mod_mod_of_dvd g.form.constant (Nat.gcd_dvd_left g.form.slope f.slope)]
  rw [h1] at h2; exact h2

theorem pair_facts : ∀ x ∈ pairData,
    x.1.constant + x.1.slope * x.2.2.2.1 = x.2.1.constant + x.2.1.slope * x.2.2.2.2.2 ∧
    0 < x.1.slope ∧ x.2.2.2.2.2 < x.2.2.2.2.1 ∧
    x.1.slope = Nat.gcd x.2.1.slope x.1.slope * x.2.2.2.2.1 := by
  decide +kernel

theorem legacy_pull_or {f : Form} (hf : f ∈ forms) (t : ℕ)
    (h : Row314RebookCompSix.LegacyH1 (value f t)) :
    ∃ x ∈ pairData, x.2.1 = f ∧ t % x.2.2.2.2.1 = x.2.2.2.2.2 := by
  obtain ⟨_, gs, hbook, _, g, hg, hcong⟩ := h
  rcases pair_cert_comp hbook g hg f hf with hpe | ⟨x, hx, hgx, hfx⟩
  · exact absurd hcong (fun hc => pe_contra_mod hpe t hc)
  · obtain ⟨hpair_eq, hpos, ht0lt, hgsM⟩ := pair_facts x hx
    rw [← hgx] at hcong
    rw [← hfx] at hcong
    refine ⟨x, hx, hfx, ?_⟩
    have hpair_mod : (x.2.1.constant + x.2.1.slope * x.2.2.2.2.2) % x.1.slope =
        x.1.constant % x.1.slope := by
      rw [← hpair_eq]; exact Nat.add_mul_mod_self_left _ _ _
    have hclass : t % x.2.2.2.2.1 = x.2.2.2.2.2 % x.2.2.2.2.1 := by
      have hcong' : (x.2.1.constant + x.2.1.slope * t) % x.1.slope =
          x.1.constant % x.1.slope := by simpa [value] using hcong
      exact class_of_congr hpos hgsM hpair_mod hcong'
    rwa [Nat.mod_eq_of_lt ht0lt] at hclass

/-- The book-side progression of a pullback pair. -/
theorem edge_prog {gc gs fc fs fcp fsp M t0 s0 τ t b k : ℕ} (hgs : 0 < gs)
    (hgsM : gs = Nat.gcd fs gs * M)
    (hpair : gc + gs * s0 = fc + fs * t0)
    (ht : t = t0 + M * k)
    (hτ : gc + gs * τ = fc + fs * t)
    (hb : b = fcp + fsp * τ) :
    b = (fcp + fsp * s0) + (fsp * (fs / Nat.gcd fs gs)) * k := by
  have hdpos : 0 < Nat.gcd fs gs := Nat.gcd_pos_of_pos_right fs hgs
  obtain ⟨fs', hfs⟩ : ∃ u, fs = Nat.gcd fs gs * u :=
    ⟨fs / Nat.gcd fs gs, (Nat.mul_div_cancel' (Nat.gcd_dvd_left fs gs)).symm⟩
  have hu : fs / Nat.gcd fs gs = fs' := by
    have e := Nat.mul_div_cancel_left fs' hdpos
    rwa [← hfs] at e
  have hτ2 : gs * τ = gs * (s0 + fs' * k) := by
    have e1 : fs * t = fs * t0 + gs * (fs' * k) := by
      have step1 : gs * (fs' * k) = (Nat.gcd fs gs * M) * (fs' * k) :=
        congrArg (· * (fs' * k)) hgsM
      have step2 : (Nat.gcd fs gs * M) * (fs' * k) = (Nat.gcd fs gs * fs') * (M * k) := by ring
      rw [ht, step1, step2, ← hfs]; ring
    have e2 : gs * (s0 + fs' * k) = gs * s0 + gs * (fs' * k) := by ring
    omega
  have hτ3 : τ = s0 + fs' * k := Nat.mul_left_cancel hgs hτ2
  rw [hb, hτ3, hu]; ring

theorem edge_pull {b : ℕ} {f : Form} (hf : f ∈ forms) (t : ℕ)
    (h : Row314CarrySix.Edge b (value f t)) :
    ∃ x ∈ pairData, x.2.1 = f ∧ t % x.2.2.2.2.1 = x.2.2.2.2.2 ∧
      ∃ k, b = (x.2.2.1.constant + x.2.2.1.slope * x.2.2.2.1) +
        (x.2.2.1.slope * (x.2.1.slope / Nat.gcd x.2.1.slope x.1.slope)) * k := by
  obtain ⟨f', gs, hbook, g, hg, τ, hb, hc⟩ := h
  rcases pair_cert_book hbook g hg f hf with hpe | ⟨x, hx, hgx, hfx, hsx⟩
  · exact absurd (by simpa [value] using hc.symm) (ne_of_Pe hpe τ t)
  · obtain ⟨hpair_eq, hpos, ht0lt, hgsM⟩ := pair_facts x hx
    rw [← hgx] at hc
    rw [← hfx] at hc
    rw [← hsx] at hb
    have hcong : (value x.2.1 t) % x.1.slope = x.1.constant % x.1.slope := by
      rw [hc]; exact value_mod x.1 (Nat.dvd_refl _) τ
    have hpair_mod : (x.2.1.constant + x.2.1.slope * x.2.2.2.2.2) % x.1.slope =
        x.1.constant % x.1.slope := by
      rw [← hpair_eq]; exact Nat.add_mul_mod_self_left _ _ _
    have hclass : t % x.2.2.2.2.1 = x.2.2.2.2.2 := by
      have hcong' : (x.2.1.constant + x.2.1.slope * t) % x.1.slope =
          x.1.constant % x.1.slope := by simpa [value] using hcong
      have hc2 := class_of_congr hpos hgsM hpair_mod hcong'
      rwa [Nat.mod_eq_of_lt ht0lt] at hc2
    obtain ⟨k, hk⟩ : ∃ k, t = x.2.2.2.2.2 + x.2.2.2.2.1 * k :=
      ⟨t / x.2.2.2.2.1, by
        have h := Nat.div_add_mod t x.2.2.2.2.1
        rw [hclass] at h
        omega⟩
    refine ⟨x, hx, hfx, hclass, k, ?_⟩
    have hτ : x.1.constant + x.1.slope * τ = x.2.1.constant + x.2.1.slope * t := by
      simp only [value] at hc; exact hc.symm
    have hb' : b = x.2.2.1.constant + x.2.2.1.slope * τ := by simpa [value] using hb
    exact edge_prog hpos hgsM hpair_eq hk hτ hb'

theorem rebooked_pull {c : ℕ} (hc : Row314RebookedFootprints.Shield c)
    {f : Form} (hf : f ∈ forms) (t : ℕ) (hct : c = value f t) :
    ∃ x ∈ pairData, x.2.1 = f ∧ t % x.2.2.2.2.1 = x.2.2.2.2.2 := by
  exact Row314RebookedFootprints.least
    (T := fun c => ∀ f ∈ forms, ∀ t, c = value f t →
      ∃ x ∈ pairData, x.2.1 = f ∧ t % x.2.2.2.2.1 = x.2.2.2.2.2)
    (fun b hb f hf t hbt => by
      subst hbt
      rcases hb with hl | hn | hd
      · exact legacy_pull_or hf t hl
      · exact absurd hn (needed_not hf t)
      · exact absurd hd (direct_not hf t))
    (fun b c _ htrans f hf t hct => by
      subst hct
      exact absurd htrans (transition_not hf t))
    hc f hf t hct

#print axioms needed_not
#print axioms direct_not
#print axioms transition_not
#print axioms legacy_pull_or
#print axioms edge_pull
#print axioms rebooked_pull

end CollatzConjecture.Row314H65SeedExclusion
