import Collatz.Ledger.PowerThreadUnwind

/-!
# New ternary caller proofs on both sides of the original buyer line

The buyer clock is 32 throughout. Each registered receipt is
rechecked at its own parameter and at the actual outer buyer.
-/
namespace CollatzConjecture.PowerThreadSides
open ThreeHeightSixGateCertificates (Form Gate value)
open Row314CommonRank (Below parent)
open Row314ResidualBuyerRank (rank)
open PowerThreadTernary (Token joint paired Covered)
open PowerThreadNeighbours (Holds Good split leaf lifted direct)
open PowerThreadUnwind (virtualGate)
open ThreeLowPairRank (Q)
open private Extra from Collatz.Community.Ledger.Row314CrossedFloorBatchCriterion

set_option maxRecDepth 50000
set_option maxHeartbeats 60000000
set_option exponentiation.threshold 1024

def B : Form := ⟨8481923924050,9393093476352⟩

theorem good : Good B := fun t =>
  ⟨by unfold value B;dsimp;omega,PowerThreadMask.unmarked Extra (by unfold value B;dsimp;omega)⟩

theorem center : Holds B 373 729 := by
  intro t
  rw [show value B (373+729*t)=value PowerThreadUnwind.B t by
    unfold B PowerThreadUnwind.B value;dsimp;omega]
  exact PowerThreadUnwind.covered _

private def c6561r400 : List Token := [
  joint .b4608_1202Path 21 (by decide) ⟨2659325008390048202240818,43521329506126650289422336⟩ false 82 (by decide +kernel),
  joint .b4608_1202Path 3 (by decide) ⟨1329662504195024101120306,21760664753063325144711168⟩ false 81 (by decide +kernel),
  joint .b41472_22194Path 0 (by decide) ⟨105178381679489211041842,1721302583005985680392192⟩ true 71 (by decide +kernel),
  joint .b41472_41138Path 3 (by decide) ⟨373967579304850405174066,6120186961799060196950016⟩ true 76 (by decide +kernel),
  joint .b124416_44722Path 7 (by decide) ⟨997246878146270415864370,16320498564797493858533376⟩ false 79 (by decide +kernel),
  joint .b124416_6322Path 7 (by decide) ⟨354977038168276992700978,5809396217645201671323648⟩ true 68 (by decide +kernel),
  joint .b124416_6322Path 6 (by decide) ⟨59162839694712832117042,968232702940866945220608⟩ true 67 (by decide +kernel),
  joint .b124416_6322Path 10 (by decide) ⟨8764865139957456604978,143441881917165473366016⟩ false 69 (by decide +kernel),
  joint .b124416_6322Path 0 (by decide) ⟨410853053435505778738,6723838214867131564032⟩ true 63 (by decide +kernel),
  joint .b124416_6322Path 19 (by decide) ⟨231104842557472000306,3782158995862761504768⟩ false 59 (by decide +kernel),
  joint .b124416_6322Path 18 (by decide) ⟨26294595419872369813042,430325645751496420098048⟩ true 69 (by decide +kernel),
  joint .b124416_6322Path 16 (by decide) ⟨2191216284989364151090,35860470479291368341504⟩ true 67 (by decide +kernel),
  joint .b41472_28338Path 0 (by decide) ⟨841427053435926095684914,13770420664047885443137536⟩ true 74 (by decide +kernel),
  joint .b41472_12772Path 0 (by decide) ⟨9995002330207274963506,163573759677758938546176⟩ false 47 (by decide +kernel),
  paired .of729_220 3 (by decide) ⟨137593856308509,2251799813685248⟩
      .of243_157 1 (by decide) true 77 (by decide +kernel),
  joint .b41472_28338Path 4 (by decide) ⟨2659325008390060896340786,43521329506126650289422336⟩ false 82 (by decide +kernel),
  joint .b41472_28338Path 0 (by decide) ⟨1329662504195030448170290,21760664753063325144711168⟩ true 81 (by decide +kernel),
  joint .b124416_42162Path 12 (by decide) ⟨1495870317219409256194354,24480747847196240787800064⟩ true 78 (by decide +kernel)]

private theorem c6561r400Ok : Holds B 400 6561 :=
  leaf (k:=32) (rs:=c6561r400) good (by decide) (by decide +kernel)

private def c6561r4774 : List Token := [
  joint .b13824_11442Path 10 (by decide) ⟨2113953924965872099036978,2904698108822600835661824⟩ true 67 (by decide +kernel),
  joint .b13824_11442Path 11 (by decide) ⟨704651308321957366346290,968232702940866945220608⟩ false 67 (by decide +kernel),
  joint .b13824_11442Path 12 (by decide) ⟨58720942360163113862194,80686058578405578768384⟩ true 65 (by decide +kernel),
  joint .b41472_23140Path 0 (by decide) ⟨3959193084892643995718194,5440166188265831286177792⟩ true 79 (by decide +kernel),
  joint .b41472_41138Path 3 (by decide) ⟨4454092220504223869807410,6120186961799060196950016⟩ false 76 (by decide +kernel),
  joint .b41472_37042Path 0 (by decide) ⟨20043414992269007463370546,27540841328095770886275072⟩ true 75 (by decide +kernel),
  joint .b41472_22194Path 0 (by decide) ⟨31673544679141147641251890,43521329506126650289422336⟩ false 82 (by decide +kernel),
  joint .b41472_40420Path 0 (by decide) ⟨9512792662346423034070834,13071141489701703760478208⟩ false 66 (by decide +kernel),
  paired .of729_220 0 (by decide) ⟨209765597708630204,288230376151711744⟩
      .of81_64 0 (by decide) true 78 (by decide +kernel)]

private theorem c6561r4774Ok : Holds B 4774 6561 :=
  leaf (k:=32) (rs:=c6561r4774) good (by decide) (by decide +kernel)

private def c6561r1075 : List Token := [
  joint .b41472_22194Path 0 (by decide) ⟨7136828043999788105074738,43521329506126650289422336⟩ true 82 (by decide +kernel),
  joint .b41472_15538Path 16 (by decide) ⟨2676310516499920415488306,16320498564797493858533376⟩ true 79 (by decide +kernel),
  joint .b41472_33508Path 0 (by decide) ⟨2676310516499920209089074,16320498564797493858533376⟩ false 79 (by decide +kernel),
  joint .b41472_12772Path 0 (by decide) ⟨223025876374993339454002,1360041547066457821544448⟩ false 77 (by decide +kernel),
  paired .of729_76 15 (by decide) ⟨79760268822309972,486388759756013568⟩
      .of81_28 0 (by decide) false 75 (by decide +kernel),
  paired .of729_76 0 (by decide) ⟨79760268822309972,486388759756013568⟩
      .of81_28 0 (by decide) true 73 (by decide +kernel),
  paired .of729_600 0 (by decide) ⟨89730302425098721,547187354725515264⟩
      .of81_73 0 (by decide) true 73 (by decide +kernel)]

private theorem c6561r1075Ok : Holds B 1075 6561 :=
  leaf (k:=32) (rs:=c6561r1075) good (by decide) (by decide +kernel)

private def c6561r5449 : List Token := [
  joint .b13824_11442Path 10 (by decide) ⟨2412791178959966835216178,2904698108822600835661824⟩ true 67 (by decide +kernel),
  joint .b13824_11442Path 11 (by decide) ⟨804263726319988945072690,968232702940866945220608⟩ false 67 (by decide +kernel),
  joint .b13824_11442Path 12 (by decide) ⟨67021977193332412089394,80686058578405578768384⟩ true 65 (by decide +kernel),
  joint .b41472_16050Path 2 (by decide) ⟨22876834881990796472516914,27540841328095770886275072⟩ false 75 (by decide +kernel),
  joint .b41472_16050Path 1 (by decide) ⟨15251223254660530981677874,18360560885397180590850048⟩ false 76 (by decide +kernel),
  joint .b41472_15538Path 16 (by decide) ⟨13556642893031582987843890,16320498564797493858533376⟩ true 79 (by decide +kernel),
  joint .b41472_33508Path 0 (by decide) ⟨13556642893031582781444658,16320498564797493858533376⟩ false 79 (by decide +kernel),
  joint .b41472_19684Path 0 (by decide) ⟨27113285786063165046540082,32640997129594987717066752⟩ false 80 (by decide +kernel),
  joint .b41472_19684Path 1 (by decide) ⟨51472878484479289893040690,61966892988215484494118912⟩ false 73 (by decide +kernel),
  joint .b41472_12772Path 0 (by decide) ⟨1906402906832566280294962,2295070110674647573856256⟩ true 73 (by decide +kernel),
  paired .of729_220 0 (by decide) ⟨29927366073554492,36028797018963968⟩
      .of81_64 0 (by decide) false 75 (by decide +kernel),
  joint .b41472_12772Path 0 (by decide) ⟨36151047714750884783886898,43521329506126650289422336⟩ false 82 (by decide +kernel)]

private theorem c6561r5449Ok : Holds B 5449 6561 :=
  leaf (k:=32) (rs:=c6561r5449) good (by decide) (by decide +kernel)

private def c6561r5503 : List Token := [
  joint .b41472_40420Path 0 (by decide) ⟨15402338982112359227737906,18360560885397180590850048⟩ false 76 (by decide +kernel),
  joint .b124416_60594Path 0 (by decide) ⟨36509247957599666318112562,43521329506126650289422336⟩ true 82 (by decide +kernel),
  paired .of729_600 0 (by decide) ⟨459025471869479393,547187354725515264⟩
      .of81_73 0 (by decide) true 73 (by decide +kernel)]

private theorem c6561r5503Ok : Holds B 5503 6561 :=
  leaf (k:=32) (rs:=c6561r5503) good (by decide) (by decide +kernel)

private def c6561r3991 : List Token := [
  joint .b13824_11442Path 10 (by decide) ⟨1767302710332722205069106,2904698108822600835661824⟩ true 67 (by decide +kernel),
  joint .b13824_11442Path 11 (by decide) ⟨589100903444240735023666,968232702940866945220608⟩ false 67 (by decide +kernel),
  joint .b13824_11442Path 12 (by decide) ⟨49091741953686727918642,80686058578405578768384⟩ true 65 (by decide +kernel),
  joint .b41472_16050Path 2 (by decide) ⟨16756647920191736275566898,27540841328095770886275072⟩ false 75 (by decide +kernel),
  joint .b41472_16050Path 1 (by decide) ⟨11171098613461157517044530,18360560885397180590850048⟩ false 76 (by decide +kernel),
  paired .of729_76 0 (by decide) ⟨526103201664166740,864691128455135232⟩
      .of81_28 0 (by decide) false 77 (by decide +kernel),
  paired .of729_90 0 (by decide) ⟨85628776312526,140737488355328⟩
      .of729_269 0 (by decide) true 69 (by decide +kernel)]

private theorem c6561r3991Ok : Holds B 3991 6561 :=
  leaf (k:=32) (rs:=c6561r3991) good (by decide) (by decide +kernel)

private def c6561r6232 : List Token := [
  joint .b41472_40420Path 0 (by decide) ⟨17442401302712045960054578,18360560885397180590850048⟩ false 76 (by decide +kernel),
  joint .b41472_37042Path 0 (by decide) ⟨20672475618029091496906546,21760664753063325144711168⟩ true 81 (by decide +kernel),
  joint .b41472_12772Path 0 (by decide) ⟨14717026099163288769958450,15491723247053871123529728⟩ false 71 (by decide +kernel),
  joint .b41472_37042Path 0 (by decide) ⟨46513070140565455757365042,48961495694392481575600128⟩ true 79 (by decide +kernel),
  joint .b41472_28338Path 0 (by decide) ⟨62017426854087274396214578,65281994259189975434133504⟩ true 81 (by decide +kernel),
  paired .of729_114 0 (by decide) ⟨273816792409010614,288230376151711744⟩
      .of81_73 0 (by decide) true 80 (by decide +kernel),
  paired .of729_600 0 (by decide) ⟨519824066838981089,547187354725515264⟩
      .of81_73 0 (by decide) true 73 (by decide +kernel)]

private theorem c6561r6232Ok : Holds B 6232 6561 :=
  leaf (k:=32) (rs:=c6561r6232) good (by decide) (by decide +kernel)

private def c19683r346 : List Token := [
  joint .b41472_31204Path 9 (by decide) ⟨970787010462723505050418,55081682656191541772550144⟩ false 76 (by decide +kernel),
  joint .b41472_31204Path 8 (by decide) ⟨647191340308482336700210,36721121770794361181700096⟩ true 77 (by decide +kernel),
  joint .b41472_22194Path 0 (by decide) ⟨71910148923164717090866,4080124641199373464633344⟩ true 77 (by decide +kernel),
  joint .b41472_23140Path 0 (by decide) ⟨94910466308086469170,5385144351531158470656⟩ false 50 (by decide +kernel),
  joint .b41472_9316Path 3 (by decide) ⟨143820297846330031300402,8160249282398746929266688⟩ false 78 (by decide +kernel),
  joint .b41472_9316Path 4 (by decide) ⟨40449458769280321303090,2295070110674647573856256⟩ false 73 (by decide +kernel),
  joint .b41472_10468Path 0 (by decide) ⟨1150562382770640287844658,65281994259189975434133504⟩ true 81 (by decide +kernel)]

private theorem c19683r346Ok : Holds B 346 19683 :=
  leaf (k:=32) (rs:=c19683r346) good (by decide) (by decide +kernel)

private def c19683r4720 : List Token := [
  joint .b41472_12772Path 0 (by decide) ⟨20876896290861580234297906,87042659012253300578844672⟩ false 83 (by decide +kernel),
  joint .b41472_37042Path 0 (by decide) ⟨33440751114341510722866994,139425509223484840111767552⟩ false 71 (by decide +kernel),
  paired .of729_90 0 (by decide) ⟨622179993714737302,2594073385365405696⟩
      .of81_28 0 (by decide) false 80 (by decide +kernel),
  paired .of729_76 15 (by decide) ⟨349976246464539732,1459166279268040704⟩
      .of81_28 0 (by decide) false 75 (by decide +kernel),
  paired .of729_76 0 (by decide) ⟨349976246464539732,1459166279268040704⟩
      .of81_28 0 (by decide) true 73 (by decide +kernel),
  paired .of729_600 0 (by decide) ⟨393723277272607201,1641562064176545792⟩
      .of81_73 0 (by decide) true 73 (by decide +kernel)]

private theorem c19683r4720Ok : Holds B 4720 19683 :=
  leaf (k:=32) (rs:=c19683r4720) good (by decide) (by decide +kernel)

private def c19683r17842 : List Token := [
  paired .of729_220 3 (by decide) ⟨130642347256944876,144115188075855872⟩
      .of729_176 0 (by decide) true 83 (by decide +kernel),
  paired .of729_220 0 (by decide) ⟨130642347256944876,144115188075855872⟩
      .of729_176 0 (by decide) true 77 (by decide +kernel),
  joint .b41472_23140Path 0 (by decide) ⟨4881705445446893998642,5385144351531158470656⟩ false 50 (by decide +kernel),
  paired .of729_220 0 (by decide) ⟨1045138778055559099,1152921504606846976⟩
      .of729_135 0 (by decide) true 80 (by decide +kernel)]

private theorem c19683r17842Ok : Holds B 17842 19683 :=
  leaf (k:=32) (rs:=c19683r17842) good (by decide) (by decide +kernel)

private def c19683r2587 : List Token := [
  joint .b41472_22194Path 0 (by decide) ⟨22888579791687466224846898,174085318024506601157689344⟩ false 84 (by decide +kernel),
  paired .of729_357 0 (by decide) ⟨143887394660981741,1094374709451030528⟩
      .of243_130 7 (by decide) false 74 (by decide +kernel),
  joint .b41472_12772Path 0 (by decide) ⟨14484179399427224513581618,110163365312383083545100288⟩ true 77 (by decide +kernel),
  lifted ⟨49113564044281767061,373546567492618420224⟩ .of243_104 12 (by decide) false 72 (by decide +kernel),
  paired .of729_212 0 (by decide) ⟨53957772997868151,410390516044136448⟩
      .of243_189 24 (by decide) false 70 (by decide +kernel),
  paired .of729_220 0 (by decide) ⟨63949953182658550,486388759756013568⟩
      .of243_88 17 (by decide) true 74 (by decide +kernel),
  joint .b41472_22194Path 0 (by decide) ⟨5722144947921866526427186,43521329506126650289422336⟩ false 82 (by decide +kernel),
  joint .b41472_17586Path 5 (by decide) ⟨20622981996450086487408946,156853697876420445125738496⟩ true 68 (by decide +kernel),
  joint .b41472_17586Path 7 (by decide) ⟨1527628296033339739808050,11618792435290403342647296⟩ false 69 (by decide +kernel),
  joint .b41472_17586Path 8 (by decide) ⟨2145804355470699442473778,16320498564797493858533376⟩ true 79 (by decide +kernel)]

private theorem c19683r2587Ok : Holds B 2587 19683 :=
  leaf (k:=32) (rs:=c19683r2587) good (by decide) (by decide +kernel)

private def c19683r1129 : List Token := [
  joint .b13824_11442Path 10 (by decide) ⟨500232753397760523669298,8714094326467802506985472⟩ true 67 (by decide +kernel),
  joint .b13824_11442Path 11 (by decide) ⟨166744251132586841223730,2904698108822600835661824⟩ false 67 (by decide +kernel),
  joint .b13824_11442Path 12 (by decide) ⟨13895354261048903435314,242058175735216736305152⟩ true 65 (by decide +kernel),
  joint .b41472_22194Path 0 (by decide) ⟨312292845285357012518962,5440166188265831286177792⟩ true 79 (by decide +kernel),
  joint .b41472_100Path 0 (by decide) ⟨87832362736506662963506,1530046740449765049237504⟩ true 74 (by decide +kernel),
  joint .b41472_41138Path 3 (by decide) ⟨1053988352838079315946290,18360560885397180590850048⟩ false 76 (by decide +kernel),
  joint .b41472_33508Path 0 (by decide) ⟨351329450946026414051890,6120186961799060196950016⟩ false 76 (by decide +kernel),
  joint .b41472_12772Path 0 (by decide) ⟨1873757071712140873470514,32640997129594987717066752⟩ true 80 (by decide +kernel),
  joint .b124416_44722Path 7 (by decide) ⟨4996685524565709013697074,87042659012253300578844672⟩ false 83 (by decide +kernel)]

private theorem c19683r1129Ok : Holds B 1129 19683 :=
  leaf (k:=32) (rs:=c19683r1129) good (by decide) (by decide +kernel)

private def c19683r7690 : List Token := [
  joint .b13824_11442Path 10 (by decide) ⟨3404930862220361359331122,8714094326467802506985472⟩ true 67 (by decide +kernel),
  joint .b13824_11442Path 11 (by decide) ⟨1134976954073453786444338,2904698108822600835661824⟩ false 67 (by decide +kernel),
  joint .b13824_11442Path 12 (by decide) ⟨94581412839454482203698,242058175735216736305152⟩ true 65 (by decide +kernel),
  joint .b41472_22194Path 0 (by decide) ⟨8502726298829203116787762,21760664753063325144711168⟩ false 81 (by decide +kernel),
  joint .b41472_100Path 0 (by decide) ⟨531420393676825129535794,1360041547066457821544448⟩ false 77 (by decide +kernel),
  joint .b41472_100Path 5 (by decide) ⟨34010905195316808290289970,87042659012253300578844672⟩ true 83 (by decide +kernel),
  joint .b41472_37042Path 0 (by decide) ⟨51016357792975216490827570,130563988518379950868267008⟩ false 82 (by decide +kernel),
  paired .of729_76 0 (by decide) ⟨168933993554695500,432345564227567616⟩
      .of81_64 0 (by decide) false 76 (by decide +kernel),
  joint .b41472_13490Path 3 (by decide) ⟨51016357792975216249317682,130563988518379950868267008⟩ true 82 (by decide +kernel)]

private theorem c19683r7690Ok : Holds B 7690 19683 :=
  leaf (k:=32) (rs:=c19683r7690) good (by decide) (by decide +kernel)

private def c19683r9877 : List Token := [
  joint .b13824_11442Path 10 (by decide) ⟨4373163565161228304551730,8714094326467802506985472⟩ true 67 (by decide +kernel),
  joint .b13824_11442Path 11 (by decide) ⟨1457721188387076101517874,2904698108822600835661824⟩ false 67 (by decide +kernel),
  joint .b13824_11442Path 12 (by decide) ⟨121476765698923008459826,242058175735216736305152⟩ true 65 (by decide +kernel),
  joint .b41472_100Path 0 (by decide) ⟨682536121128653843482930,1360041547066457821544448⟩ false 77 (by decide +kernel),
  paired .of729_13 8 (by decide) ⟨9040516232499199,18014398509481984⟩
      .of243_0 12 (by decide) true 72 (by decide +kernel),
  joint .b41472_100Path 0 (by decide) ⟨647876083727589390567730,1290976937254489260294144⟩ true 69 (by decide +kernel),
  joint .b4608_1202Path 2 (by decide) ⟨41464069358565721700639026,82622523984287312658825216⟩ true 75 (by decide +kernel),
  joint .b41472_100Path 0 (by decide) ⟨95981642033716947994930,191255842556220631154688⟩ true 71 (by decide +kernel),
  joint .b124416_27314Path 2 (by decide) ⟨87364623504467725723878706,174085318024506601157689344⟩ false 84 (by decide +kernel),
  joint .b124416_27314Path 1 (by decide) ⟨55285425811420982684642098,110163365312383083545100288⟩ false 77 (by decide +kernel),
  joint .b41472_100Path 0 (by decide) ⟨15996940338952825882930,31875973759370105192448⟩ true 70 (by decide +kernel)]

private theorem c19683r9877Ok : Holds B 9877 19683 :=
  leaf (k:=32) (rs:=c19683r9877) good (by decide) (by decide +kernel)

private def c19683r16438 : List Token := [
  joint .b41472_22194Path 0 (by decide) ⟨2271766606968279525361714,2720083094132915643088896⟩ false 78 (by decide +kernel),
  joint .b41472_100Path 0 (by decide) ⟨26622264925409527613746,31875973759370105192448⟩ true 70 (by decide +kernel)]

private theorem c19683r16438Ok : Holds B 16438 19683 :=
  leaf (k:=32) (rs:=c19683r16438) good (by decide) (by decide +kernel)

private def c19683r1804 : List Token := [
  joint .b13824_11442Path 12 (by decide) ⟨15963375096611073679262770,174085318024506601157689344⟩ true 84 (by decide +kernel),
  joint .b41472_28338Path 0 (by decide) ⟨3990843774152768436659506,43521329506126650289422336⟩ true 82 (by decide +kernel)]

private theorem c19683r1804Ok : Holds B 1804 19683 :=
  leaf (k:=32) (rs:=c19683r1804) good (by decide) (by decide +kernel)

private def c19683r8365 : List Token := [
  joint .b41472_22194Path 0 (by decide) ⟨289030525148879978104882,680020773533228910772224⟩ false 76 (by decide +kernel),
  joint .b41472_28338Path 4 (by decide) ⟨73991814438113300284885810,174085318024506601157689344⟩ false 84 (by decide +kernel),
  joint .b41472_28338Path 0 (by decide) ⟨36995907219056650142442802,87042659012253300578844672⟩ true 83 (by decide +kernel),
  joint .b41472_12772Path 0 (by decide) ⟨6584476651047920031535666,15491723247053871123529728⟩ true 71 (by decide +kernel),
  paired .of729_212 0 (by decide) ⟨143725119073814,338151365148672⟩
      .of243_0 10 (by decide) true 55 (by decide +kernel),
  paired .of729_212 0 (by decide) ⟨5742520593581196,13510798882111488⟩
      .of81_28 0 (by decide) false 73 (by decide +kernel)]

private theorem c19683r8365Ok : Holds B 8365 19683 :=
  leaf (k:=32) (rs:=c19683r8365) good (by decide) (by decide +kernel)

private def c19683r14926 : List Token := [
  joint .b124416_23730Path 0 (by decide) ⟨16502531722451934240360754,21760664753063325144711168⟩ true 81 (by decide +kernel),
  joint .b41472_33508Path 0 (by decide) ⟨580167130867450931614258,765023370224882524618752⟩ false 73 (by decide +kernel),
  joint .b41472_17586Path 8 (by decide) ⟨55696044563275289440029490,73442243541588722363400192⟩ true 78 (by decide +kernel),
  joint .b41472_12772Path 0 (by decide) ⟨11748384400065877072712242,15491723247053871123529728⟩ true 71 (by decide +kernel),
  paired .of729_212 0 (by decide) ⟨256442240790038,338151365148672⟩
      .of243_0 10 (by decide) true 55 (by decide +kernel),
  paired .of729_212 0 (by decide) ⟨10246120220951692,13510798882111488⟩
      .of81_28 0 (by decide) false 73 (by decide +kernel)]

private theorem c19683r14926Ok : Holds B 14926 19683 :=
  leaf (k:=32) (rs:=c19683r14926) good (by decide) (by decide +kernel)

private def c19683r6178 : List Token := [
  paired .of729_76 0 (by decide) ⟨5655094290388044,18014398509481984⟩
      .of81_64 0 (by decide) true 73 (by decide +kernel),
  joint .b41472_16050Path 2 (by decide) ⟨25936928362890326570991922,82622523984287312658825216⟩ false 75 (by decide +kernel),
  joint .b41472_16050Path 1 (by decide) ⟨17291285575260217713994546,55081682656191541772550144⟩ false 76 (by decide +kernel),
  joint .b41472_22194Path 0 (by decide) ⟨2561671937075587789752370,8160249282398746929266688⟩ false 78 (by decide +kernel),
  joint .b41472_22194Path 0 (by decide) ⟨61480126489814101726988338,195845982777569926302400512⟩ false 81 (by decide +kernel),
  joint .b41472_37042Path 0 (by decide) ⟨4863174068041935758806834,15491723247053871123529728⟩ false 71 (by decide +kernel),
  joint .b41472_22194Path 0 (by decide) ⟨54649001324279201284622386,174085318024506601157689344⟩ false 84 (by decide +kernel),
  paired .of729_600 0 (by decide) ⟨45240754323104353,144115188075855872⟩
      .of81_73 0 (by decide) false 79 (by decide +kernel),
  paired .of729_220 0 (by decide) ⟨4886001466895270212,15564440312192434176⟩
      .of81_28 0 (by decide) false 79 (by decide +kernel)]

private theorem c19683r6178Ok : Holds B 6178 19683 :=
  leaf (k:=32) (rs:=c19683r6178) good (by decide) (by decide +kernel)

private def c19683r12739 : List Token := [
  joint .b13824_11442Path 10 (by decide) ⟨5640233522096189985951538,8714094326467802506985472⟩ true 67 (by decide +kernel),
  joint .b13824_11442Path 11 (by decide) ⟨1880077840698729995317810,2904698108822600835661824⟩ false 67 (by decide +kernel),
  joint .b13824_11442Path 12 (by decide) ⟨156673153391560832943154,242058175735216736305152⟩ true 65 (by decide +kernel),
  joint .b41472_16050Path 2 (by decide) ⟨53477769690986097457266994,82622523984287312658825216⟩ false 75 (by decide +kernel),
  joint .b41472_16050Path 1 (by decide) ⟨35651846460657398304844594,55081682656191541772550144⟩ false 76 (by decide +kernel),
  joint .b41472_22194Path 0 (by decide) ⟨5281755031208503432841266,8160249282398746929266688⟩ false 78 (by decide +kernel),
  paired .of729_90 0 (by decide) ⟨6558690258871146,10133099161583616⟩
      .of729_491 12 (by decide) true 72 (by decide +kernel),
  paired .of729_256 0 (by decide) ⟨8744920345161528,13510798882111488⟩
      .of243_130 8 (by decide) false 82 (by decide +kernel),
  paired .of243_123 9 (by decide) ⟨3279345129435572,5066549580791808⟩
      .of243_130 7 (by decide) false 77 (by decide +kernel),
  paired .of243_123 13 (by decide) ⟨3279345129435572,5066549580791808⟩
      .of243_130 7 (by decide) true 75 (by decide +kernel),
  joint .b41472_22194Path 0 (by decide) ⟨26112192231926803859506,40343029289202789384192⟩ true 64 (by decide +kernel),
  joint .b41472_22194Path 0 (by decide) ⟨71303692921314792360249394,110163365312383083545100288⟩ true 77 (by decide +kernel),
  paired .of729_357 0 (by decide) ⟨93279150348389644,144115188075855872⟩
      .of81_73 0 (by decide) false 79 (by decide +kernel),
  paired .of729_220 0 (by decide) ⟨10074148237626081604,15564440312192434176⟩
      .of81_28 0 (by decide) false 79 (by decide +kernel)]

private theorem c19683r12739Ok : Holds B 12739 19683 :=
  leaf (k:=32) (rs:=c19683r12739) good (by decide) (by decide +kernel)

private def c19683r19300 : List Token := [
  joint .b41472_28338Path 0 (by decide) ⟨12002757188012128633185586,12240373923598120393900032⟩ true 77 (by decide +kernel),
  joint .b41472_37042Path 0 (by decide) ⟨170705880007283607197699890,174085318024506601157689344⟩ true 84 (by decide +kernel),
  joint .b41472_16050Path 2 (by decide) ⟨81018611019081868343542066,82622523984287312658825216⟩ false 75 (by decide +kernel),
  joint .b41472_16050Path 1 (by decide) ⟨54012407346054578895694642,55081682656191541772550144⟩ false 76 (by decide +kernel),
  joint .b41472_22194Path 0 (by decide) ⟨8001838125341419075930162,8160249282398746929266688⟩ false 78 (by decide +kernel),
  paired .of729_90 0 (by decide) ⟨9936389979399018,10133099161583616⟩
      .of729_491 12 (by decide) true 72 (by decide +kernel),
  paired .of729_256 0 (by decide) ⟨13248519972532024,13510798882111488⟩
      .of243_130 8 (by decide) false 82 (by decide +kernel),
  paired .of243_123 9 (by decide) ⟨4968194989699508,5066549580791808⟩
      .of243_130 7 (by decide) false 77 (by decide +kernel),
  paired .of243_123 13 (by decide) ⟨4968194989699508,5066549580791808⟩
      .of243_130 7 (by decide) true 75 (by decide +kernel),
  paired .of729_600 0 (by decide) ⟨211976319560512456,216172782113783808⟩
      .of243_77 14 (by decide) false 78 (by decide +kernel),
  paired .of729_87 0 (by decide) ⟨141317546373674957,144115188075855872⟩
      .of81_25 0 (by decide) true 82 (by decide +kernel)]

private theorem c19683r19300Ok : Holds B 19300 19683 :=
  leaf (k:=32) (rs:=c19683r19300) good (by decide) (by decide +kernel)

private def c59049r6907 : List Token := [
  joint .b41472_9394Path 4 (by decide) ⟨679617699463824753369394,5809396217645201671323648⟩ true 68 (by decide +kernel),
  joint .b41472_22194Path 0 (by decide) ⟨1431951695989622538635314,12240373923598120393900032⟩ true 77 (by decide +kernel),
  joint .b13824_11442Path 12 (by decide) ⟨2545691903981551133754418,21760664753063325144711168⟩ false 81 (by decide +kernel),
  joint .b13824_11442Path 11 (by decide) ⟨30548302847778613605052978,261127977036759901736534016⟩ true 83 (by decide +kernel),
  paired .of729_600 0 (by decide) ⟨576119062181112289,4924686192529637376⟩
      .of81_73 0 (by decide) true 73 (by decide +kernel)]

private theorem c59049r6907Ok : Holds B 6907 59049 :=
  leaf (k:=32) (rs:=c59049r6907) good (by decide) (by decide +kernel)

private def c59049r26590 : List Token := [
  joint .b41472_23140Path 0 (by decide) ⟨7349435116251994726896178,16320498564797493858533376⟩ true 79 (by decide +kernel),
  paired .of729_76 0 (by decide) ⟨16613848913691755980,36893488147419103232⟩
      .of81_64 0 (by decide) true 84 (by decide +kernel),
  direct ⟨31129325362,19327352832⟩ (fun t => .gate0 t) ⟨11550422533112801,25649407252758528⟩ true 76,
  joint .b41472_33508Path 0 (by decide) ⟨78393974573354610246586930,174085318024506601157689344⟩ true 84 (by decide +kernel)]

private theorem c59049r26590Ok : Holds B 26590 59049 :=
  leaf (k:=32) (rs:=c59049r26590) good (by decide) (by decide +kernel)

private def c59049r46273 : List Token := [
  joint .b41472_9394Path 4 (by decide) ⟨4552548511227292534251826,5809396217645201671323648⟩ true 68 (by decide +kernel),
  joint .b41472_22194Path 0 (by decide) ⟨9592200978388369467902002,12240373923598120393900032⟩ true 77 (by decide +kernel),
  joint .b41472_40420Path 0 (by decide) ⟨8526400869678550856386354,10880332376531662572355584⟩ false 80 (by decide +kernel),
  joint .b4608_2738Path 1 (by decide) ⟨28776602935165109140304434,36721121770794361181700096⟩ false 77 (by decide +kernel),
  joint .b41472_16050Path 1 (by decide) ⟨306950431308427831180372786,391691965555139852604801024⟩ true 82 (by decide +kernel),
  joint .b41472_16050Path 2 (by decide) ⟨460425646962641746770559282,587537948332709778907201536⟩ true 81 (by decide +kernel)]

private theorem c59049r46273Ok : Holds B 46273 59049 :=
  leaf (k:=32) (rs:=c59049r46273) good (by decide) (by decide +kernel)

private def c59049r13468 : List Token := [
  paired .of729_76 0 (by decide) ⟨25245887976129198796,110680464442257309696⟩
      .of81_64 0 (by decide) false 84 (by decide +kernel),
  paired .of729_220 0 (by decide) ⟨3550202996643168580,15564440312192434176⟩
      .of81_28 0 (by decide) false 79 (by decide +kernel),
  joint .b41472_22194Path 0 (by decide) ⟨2791993243056080360179762,12240373923598120393900032⟩ true 77 (by decide +kernel),
  joint .b41472_12772Path 0 (by decide) ⟨89343783777794610212672050,391691965555139852604801024⟩ false 82 (by decide +kernel),
  joint .b41472_22194Path 0 (by decide) ⟨19854174172843246625097778,87042659012253300578844672⟩ false 83 (by decide +kernel),
  joint .b41472_2404Path 0 (by decide) ⟨930664414352026903548466,4080124641199373464633344⟩ true 77 (by decide +kernel)]

private theorem c59049r13468Ok : Holds B 13468 59049 :=
  leaf (k:=32) (rs:=c59049r13468) good (by decide) (by decide +kernel)

private def c59049r33151 : List Token := [
  paired .of729_76 0 (by decide) ⟨62139376123548302028,110680464442257309696⟩
      .of81_64 0 (by decide) false 84 (by decide +kernel),
  paired .of729_220 0 (by decide) ⟨8738349767373979972,15564440312192434176⟩
      .of81_28 0 (by decide) false 79 (by decide +kernel),
  joint .b41472_22194Path 0 (by decide) ⟨6872117884255453824813106,12240373923598120393900032⟩ true 77 (by decide +kernel),
  joint .b41472_23140Path 0 (by decide) ⟨9070151052193350586930,16155433054593475411968⟩ false 50 (by decide +kernel),
  joint .b41472_37042Path 0 (by decide) ⟨195473575374377361729638194,348170636049013202315378688⟩ false 85 (by decide +kernel)]

private theorem c59049r33151Ok : Holds B 33151 59049 :=
  leaf (k:=32) (rs:=c59049r33151) good (by decide) (by decide +kernel)

private def c59049r52834 : List Token := [
  paired .of729_76 0 (by decide) ⟨99032864270967405260,110680464442257309696⟩
      .of81_64 0 (by decide) false 84 (by decide +kernel),
  paired .of729_220 0 (by decide) ⟨13926496538104791364,15564440312192434176⟩
      .of81_28 0 (by decide) false 79 (by decide +kernel),
  joint .b41472_22194Path 0 (by decide) ⟨10952242525454827289446450,12240373923598120393900032⟩ true 77 (by decide +kernel),
  joint .b124416_33970Path 3 (by decide) ⟨110891455570230135094812466,123933785976430968988237824⟩ false 74 (by decide +kernel),
  joint .b124416_33970Path 2 (by decide) ⟨118417779947311184302907698,132345307583229750574841856⟩ true 63 (by decide +kernel),
  joint .b41472_22194Path 0 (by decide) ⟨9735326689293180199897138,10880332376531662572355584⟩ false 80 (by decide +kernel),
  paired .of729_76 0 (by decide) ⟨66021909513978272844,73786976294838206464⟩
      .of81_64 0 (by decide) false 85 (by decide +kernel),
  joint .b41472_28338Path 0 (by decide) ⟨32856727576364482702173490,36721121770794361181700096⟩ false 77 (by decide +kernel)]

private theorem c59049r52834Ok : Holds B 52834 59049 :=
  leaf (k:=32) (rs:=c59049r52834) good (by decide) (by decide +kernel)

private def c59049r22216 : List Token := [
  paired .of729_548 0 (by decide) ⟨325335889214270140,864691128455135232⟩
      .of81_28 0 (by decide) true 77 (by decide +kernel),
  joint .b41472_22194Path 0 (by decide) ⟨130997531661597130772056114,348170636049013202315378688⟩ true 85 (by decide +kernel),
  paired .of729_220 0 (by decide) ⟨6940498969904429756,18446744073709551616⟩
      .of81_64 0 (by decide) false 84 (by decide +kernel),
  joint .b41472_28338Path 4 (by decide) ⟨65498765830798568697547570,174085318024506601157689344⟩ false 84 (by decide +kernel),
  paired .of729_413 0 (by decide) ⟨14475699660473812,38474110879137792⟩
      .of243_184 13 (by decide) true 64 (by decide +kernel)]

private theorem c59049r22216Ok : Holds B 22216 59049 :=
  leaf (k:=32) (rs:=c59049r22216) good (by decide) (by decide +kernel)

private def c59049r41899 : List Token := [
  joint .b41472_31204Path 18 (by decide) ⟨10992594307935456304411186,15491723247053871123529728⟩ true 71 (by decide +kernel),
  joint .b41472_31204Path 13 (by decide) ⟨197866697542838213479409458,278851018446969680223535104⟩ false 72 (by decide +kernel),
  joint .b41472_2404Path 0 (by decide) ⟨62606259769413653484048946,88230205055486500383227904⟩ false 64 (by decide +kernel),
  joint .b41472_28338Path 0 (by decide) ⟨361896108903224898577714,510015580149921683079168⟩ false 74 (by decide +kernel),
  joint .b41472_33508Path 0 (by decide) ⟨30881801293075193745150514,43521329506126650289422336⟩ true 82 (by decide +kernel),
  joint .b41472_12772Path 0 (by decide) ⟨7720450323268798262317618,10880332376531662572355584⟩ false 80 (by decide +kernel)]

private theorem c59049r41899Ok : Holds B 41899 59049 :=
  leaf (k:=32) (rs:=c59049r41899) good (by decide) (by decide +kernel)

private def c59049r9094 : List Token := [
  joint .b13824_178Path 1 (by decide) ⟨1675821225195651997591858,10880332376531662572355584⟩ false 80 (by decide +kernel),
  joint .b41472_100Path 5 (by decide) ⟨628432959448369499097394,4080124641199373464633344⟩ true 77 (by decide +kernel),
  joint .b41472_100Path 5 (by decide) ⟨1256865918896738904721714,8160249282398746929266688⟩ false 78 (by decide +kernel),
  joint .b41472_100Path 2 (by decide) ⟨10054927351173911237782066,65281994259189975434133504⟩ true 81 (by decide +kernel),
  joint .b41472_100Path 0 (by decide) ⟨19638529982761545386290,127503895037480420769792⟩ true 72 (by decide +kernel),
  joint .b13824_11442Path 12 (by decide) ⟨53626279206260898600682546,348170636049013202315378688⟩ false 85 (by decide +kernel),
  paired .of729_220 0 (by decide) ⟨4261833763620130116,27670116110564327424⟩
      .of81_28 0 (by decide) false 83 (by decide +kernel),
  joint .b13824_178Path 1 (by decide) ⟨314216479724184952072498,2040062320599686732316672⟩ true 76 (by decide +kernel),
  joint .b41472_22194Path 0 (by decide) ⟨22623586540141306615826482,146884487083177444726800384⟩ true 79 (by decide +kernel),
  paired .of729_90 0 (by decide) ⟨568886135317213162,3693514644397228032⟩
      .of729_491 12 (by decide) false 71 (by decide +kernel),
  joint .b41472_28338Path 0 (by decide) ⟨5655896635035326271284530,36721121770794361181700096⟩ false 77 (by decide +kernel)]

private theorem c59049r9094Ok : Holds B 9094 59049 :=
  leaf (k:=32) (rs:=c59049r9094) good (by decide) (by decide +kernel)

private def c59049r28777 : List Token := [
  joint .b41472_17586Path 8 (by decide) ⟨84841578944632631865903922,174085318024506601157689344⟩ true 84 (by decide +kernel),
  joint .b124416_42162Path 0 (by decide) ⟨3976949013029654615184178,8160249282398746929266688⟩ false 78 (by decide +kernel),
  paired .of729_76 0 (by decide) ⟨4495068600158301268,9223372036854775808⟩
      .of81_28 0 (by decide) true 82 (by decide +kernel)]

private theorem c59049r28777Ok : Holds B 28777 59049 :=
  leaf (k:=32) (rs:=c59049r28777) good (by decide) (by decide +kernel)

private def c59049r48460 : List Token := [
  joint .b41472_100Path 2 (by decide) ⟨26788128428650281137498674,32640997129594987717066752⟩ true 80 (by decide +kernel),
  joint .b41472_100Path 5 (by decide) ⟨3348516053581285142186290,4080124641199373464633344⟩ true 77 (by decide +kernel),
  joint .b41472_100Path 5 (by decide) ⟨6697032107162570190899506,8160249282398746929266688⟩ false 78 (by decide +kernel),
  joint .b41472_100Path 2 (by decide) ⟨53576256857300561527204402,65281994259189975434133504⟩ true 81 (by decide +kernel),
  joint .b41472_100Path 0 (by decide) ⟨104641126674415159232818,127503895037480420769792⟩ true 72 (by decide +kernel),
  joint .b41472_28338Path 4 (by decide) ⟨279043004465107107498802,340010386766614455386112⟩ false 75 (by decide +kernel),
  paired .of729_76 0 (by decide) ⟨709643057416552498,864691128455135232⟩
      .of243_23 0 (by decide) true 77 (by decide +kernel),
  paired .of729_90 0 (by decide) ⟨479549937027626134,584325558976905216⟩
      .of81_28 0 (by decide) false 62 (by decide +kernel),
  paired .of729_76 0 (by decide) ⟨16166555901770836620,19698744770118549504⟩
      .of729_269 0 (by decide) true 72 (by decide +kernel),
  joint .b41472_12772Path 0 (by decide) ⟨457700288073891933082915378,557702036893939360447070208⟩ true 73 (by decide +kernel)]

private theorem c59049r48460Ok : Holds B 48460 59049 :=
  leaf (k:=32) (rs:=c59049r48460) good (by decide) (by decide +kernel)

private def c59049r35338 : List Token := [
  joint .b124416_75954Path 1 (by decide) ⟨6511524503654168712573490,10880332376531662572355584⟩ true 80 (by decide +kernel),
  joint .b41472_22194Path 0 (by decide) ⟨72431966601011487967282,121029087867608368152576⟩ true 64 (by decide +kernel),
  joint .b41472_22194Path 0 (by decide) ⟨197787556798495369763883058,330490095937149250635300864⟩ true 77 (by decide +kernel),
  joint .b41472_12772Path 0 (by decide) ⟨52092196029233348217705010,87042659012253300578844672⟩ false 83 (by decide +kernel),
  paired .of729_220 0 (by decide) ⟨27944431559032209732,46693320936577302528⟩
      .of81_28 0 (by decide) false 79 (by decide +kernel)]

private theorem c59049r35338Ok : Holds B 35338 59049 :=
  leaf (k:=32) (rs:=c59049r35338) good (by decide) (by decide +kernel)

private def c59049r11281 : List Token := [
  joint .b124416_115378Path 1 (by decide) ⟨2078796498400528361464114,10880332376531662572355584⟩ true 80 (by decide +kernel),
  joint .b124416_33970Path 3 (by decide) ⟨23678791364593527288274738,123933785976430968988237824⟩ false 74 (by decide +kernel),
  joint .b124416_33970Path 2 (by decide) ⟨25285896833186545009500466,132345307583229750574841856⟩ true 63 (by decide +kernel),
  joint .b41472_23140Path 0 (by decide) ⟨66521487948816918554382898,348170636049013202315378688⟩ false 85 (by decide +kernel),
  joint .b41472_28338Path 0 (by decide) ⟨7015938182101784092828978,36721121770794361181700096⟩ false 77 (by decide +kernel)]

private theorem c59049r11281Ok : Holds B 11281 59049 :=
  leaf (k:=32) (rs:=c59049r11281) good (by decide) (by decide +kernel)

private def c59049r50647 : List Token := [
  joint .b41472_31204Path 18 (by decide) ⟨13287664418610103878267442,15491723247053871123529728⟩ true 71 (by decide +kernel),
  joint .b41472_31204Path 13 (by decide) ⟨239177959534981869808822066,278851018446969680223535104⟩ false 72 (by decide +kernel),
  joint .b41472_2404Path 0 (by decide) ⟨75677401259115357244527154,88230205055486500383227904⟩ false 64 (by decide +kernel),
  joint .b41472_10468Path 0 (by decide) ⟨6643832209305051933854002,7745861623526935561764864⟩ false 70 (by decide +kernel),
  joint .b41472_10468Path 6 (by decide) ⟨425205261395523323766655282,495735143905723875952951296⟩ true 76 (by decide +kernel),
  joint .b41472_22194Path 0 (by decide) ⟨298635245314825708814600242,348170636049013202315378688⟩ false 85 (by decide +kernel),
  paired .of729_76 0 (by decide) ⟨3754697564756634708,4377498837804122112⟩
      .of81_28 0 (by decide) true 73 (by decide +kernel),
  paired .of729_600 0 (by decide) ⟨4224034760351214049,4924686192529637376⟩
      .of81_73 0 (by decide) true 73 (by decide +kernel)]

private theorem c59049r50647Ok : Holds B 50647 59049 :=
  leaf (k:=32) (rs:=c59049r50647) good (by decide) (by decide +kernel)

private def c59049r9148 : List Token := [
  paired .of729_114 0 (by decide) ⟨44657686867752374,288230376151711744⟩
      .of81_73 0 (by decide) false 80 (by decide +kernel),
  joint .b41472_28338Path 0 (by decide) ⟨51205301170221583924028722,330490095937149250635300864⟩ false 77 (by decide +kernel),
  joint .b41472_37042Path 0 (by decide) ⟨1685771231941451322740530,10880332376531662572355584⟩ false 80 (by decide +kernel),
  joint .b41472_12772Path 0 (by decide) ⟨5689477907802398204400178,36721121770794361181700096⟩ true 77 (by decide +kernel),
  joint .b41472_12772Path 0 (by decide) ⟨20229254783297415424021042,130563988518379950868267008⟩ false 82 (by decide +kernel)]

private theorem c59049r9148Ok : Holds B 9148 59049 :=
  leaf (k:=32) (rs:=c59049r9148) good (by decide) (by decide +kernel)

private def c59049r28831 : List Token := [
  paired .of729_357 0 (by decide) ⟨140734478918322956,288230376151711744⟩
      .of81_73 0 (by decide) false 80 (by decide +kernel),
  joint .b41472_28338Path 0 (by decide) ⟨161368666482604667469129010,330490095937149250635300864⟩ false 77 (by decide +kernel),
  joint .b41472_37042Path 0 (by decide) ⟨121026499861953500713045810,247867571952861937976475648⟩ false 75 (by decide +kernel),
  joint .b41472_41138Path 3 (by decide) ⟨26894777747100777925290802,55081682656191541772550144⟩ true 76 (by decide +kernel),
  joint .b41472_12772Path 0 (by decide) ⟨63750584289424065713443378,130563988518379950868267008⟩ false 82 (by decide +kernel)]

private theorem c59049r28831Ok : Holds B 28831 59049 :=
  leaf (k:=32) (rs:=c59049r28831) good (by decide) (by decide +kernel)

private def c59049r48514 : List Token := [
  paired .of729_600 0 (by decide) ⟨236811270968893537,288230376151711744⟩
      .of81_73 0 (by decide) false 80 (by decide +kernel),
  joint .b41472_28338Path 0 (by decide) ⟨271532031794987751014229298,330490095937149250635300864⟩ false 77 (by decide +kernel),
  joint .b41472_37042Path 0 (by decide) ⟨203649023846240813371871026,247867571952861937976475648⟩ false 75 (by decide +kernel),
  joint .b41472_41138Path 3 (by decide) ⟨45255338632497958516140850,55081682656191541772550144⟩ true 76 (by decide +kernel),
  joint .b41472_12772Path 0 (by decide) ⟨107271913795550716002865714,130563988518379950868267008⟩ false 82 (by decide +kernel)]

private theorem c59049r48514Ok : Holds B 48514 59049 :=
  leaf (k:=32) (rs:=c59049r48514) good (by decide) (by decide +kernel)

private def c59049r35392 : List Token := [
  joint .b41472_41138Path 3 (by decide) ⟨104343592166399488775924530,174085318024506601157689344⟩ false 84 (by decide +kernel),
  joint .b41472_22194Path 0 (by decide) ⟨9285458824378079506466866,15491723247053871123529728⟩ true 71 (by decide +kernel),
  joint .b41472_41138Path 3 (by decide) ⟨33014964708899838122240818,55081682656191541772550144⟩ true 76 (by decide +kernel),
  paired .of729_76 0 (by decide) ⟨5528322440592420812,9223372036854775808⟩
      .of81_64 0 (by decide) true 82 (by decide +kernel),
  joint .b41472_17586Path 5 (by decide) ⟨282045811790484161696973106,470561093629261335377215488⟩ true 68 (by decide +kernel),
  joint .b41472_17586Path 7 (by decide) ⟨20892282354850678644220210,34856377305871210027941888⟩ false 69 (by decide +kernel),
  joint .b41472_17586Path 8 (by decide) ⟨29346635296799855873362738,48961495694392481575600128⟩ true 79 (by decide +kernel)]

private theorem c59049r35392Ok : Holds B 35392 59049 :=
  leaf (k:=32) (rs:=c59049r35392) good (by decide) (by decide +kernel)

private def c59049r55075 : List Token := [
  paired .of729_76 15 (by decide) ⟨1075347473276334932,1152921504606846976⟩
      .of81_28 0 (by decide) true 81 (by decide +kernel),
  joint .b41472_22194Path 0 (by decide) ⟨40593007876975422406264882,43521329506126650289422336⟩ true 82 (by decide +kernel),
  paired .of729_13 8 (by decide) ⟨817514042680905407,876488338465357824⟩
      .of243_0 12 (by decide) false 57 (by decide +kernel),
  paired .of729_13 0 (by decide) ⟨817514042680905407,876488338465357824⟩
      .of243_0 12 (by decide) true 65 (by decide +kernel),
  paired .of729_600 0 (by decide) ⟨4593329929795594721,4924686192529637376⟩
      .of81_73 0 (by decide) true 73 (by decide +kernel)]

private theorem c59049r55075Ok : Holds B 55075 59049 :=
  leaf (k:=32) (rs:=c59049r55075) good (by decide) (by decide +kernel)

private def c59049r3262 : List Token := [
  joint .b13824_11442Path 10 (by decide) ⟨1444558476019099889995570,26142282979403407520956416⟩ true 67 (by decide +kernel),
  joint .b41472_22194Path 0 (by decide) ⟨10821968939687669231913010,195845982777569926302400512⟩ false 81 (by decide +kernel),
  joint .b4608_1202Path 1 (by decide) ⟨9619527946389039595341874,174085318024506601157689344⟩ false 84 (by decide +kernel),
  joint .b4608_1202Path 14 (by decide) ⟨450915372486986231031346,8160249282398746929266688⟩ true 78 (by decide +kernel),
  joint .b4608_1202Path 19 (by decide) ⟨28858583839167118786009906,522255954073519803473068032⟩ false 84 (by decide +kernel),
  joint .b4608_1202Path 21 (by decide) ⟨601220496649314974708530,10880332376531662572355584⟩ true 80 (by decide +kernel),
  paired .of729_220 0 (by decide) ⟨3057965579474471356,55340232221128654848⟩
      .of81_64 0 (by decide) false 84 (by decide +kernel),
  paired .of729_220 0 (by decide) ⟨161259903605099076,2918332558536081408⟩
      .of81_28 0 (by decide) false 75 (by decide +kernel),
  joint .b124416_75954Path 1 (by decide) ⟨9619527946389044002419250,174085318024506601157689344⟩ false 84 (by decide +kernel)]

private theorem c59049r3262Ok : Holds B 3262 59049 :=
  leaf (k:=32) (rs:=c59049r3262) good (by decide) (by decide +kernel)

private def c59049r22945 : List Token := [
  joint .b41472_22194Path 0 (by decide) ⟨33823983643945619874252850,87042659012253300578844672⟩ false 83 (by decide +kernel),
  joint .b41472_22194Path 0 (by decide) ⟨8455995910986403730819122,21760664753063325144711168⟩ true 81 (by decide +kernel),
  joint .b41472_12772Path 0 (by decide) ⟨4227997955493201854632498,10880332376531662572355584⟩ false 80 (by decide +kernel),
  joint .b41472_2404Path 0 (by decide) ⟨228311889596632912746025522,587537948332709778907201536⟩ true 81 (by decide +kernel)]

private theorem c59049r22945Ok : Holds B 22945 59049 :=
  leaf (k:=32) (rs:=c59049r22945) good (by decide) (by decide +kernel)

private def c59049r42628 : List Token := [
  joint .b4608_2738Path 1 (by decide) ⟨3313733377923459853431346,4590140221349295147712512⟩ false 74 (by decide +kernel),
  joint .b41472_16050Path 2 (by decide) ⟨178941602407866831494742322,247867571952861937976475648⟩ false 75 (by decide +kernel),
  joint .b41472_16050Path 1 (by decide) ⟨119294401605244554329828146,165245047968574625317650432⟩ false 76 (by decide +kernel),
  joint .b41472_15538Path 16 (by decide) ⟨106039468093550714852866354,146884487083177444726800384⟩ true 79 (by decide +kernel),
  joint .b41472_33508Path 0 (by decide) ⟨106039468093550714646467122,146884487083177444726800384⟩ false 79 (by decide +kernel),
  joint .b41472_37042Path 0 (by decide) ⟨62838203314696719772667698,87042659012253300578844672⟩ false 83 (by decide +kernel),
  joint .b41472_22194Path 0 (by decide) ⟨87373829300716224776242,121029087867608368152576⟩ true 64 (by decide +kernel),
  joint .b41472_22194Path 0 (by decide) ⟨238588803210489104410216498,330490095937149250635300864⟩ true 77 (by decide +kernel),
  joint .b4608_1202Path 2 (by decide) ⟨89470801203933414438019378,123933785976430968988237824⟩ false 74 (by decide +kernel)]

private theorem c59049r42628Ok : Holds B 42628 59049 :=
  leaf (k:=32) (rs:=c59049r42628) good (by decide) (by decide +kernel)

private def c59049r9823 : List Token := [
  joint .b13824_11442Path 10 (by decide) ⟨4349256584841700725657394,26142282979403407520956416⟩ true 67 (by decide +kernel),
  joint .b41472_22194Path 0 (by decide) ⟨32582633692750994376624178,195845982777569926302400512⟩ false 81 (by decide +kernel),
  joint .b41472_16050Path 2 (by decide) ⟨41237395767387977063366962,247867571952861937976475648⟩ false 75 (by decide +kernel),
  joint .b41472_16050Path 1 (by decide) ⟨27491597178258651375577906,165245047968574625317650432⟩ false 76 (by decide +kernel),
  joint .b41472_15538Path 16 (by decide) ⟨24436975269563245560199474,146884487083177444726800384⟩ true 79 (by decide +kernel),
  joint .b41472_33508Path 0 (by decide) ⟨24436975269563245353800242,146884487083177444726800384⟩ false 79 (by decide +kernel),
  joint .b41472_19684Path 0 (by decide) ⟨48873950539126490191251250,293768974166354889453600768⟩ false 80 (by decide +kernel),
  joint .b41472_19684Path 1 (by decide) ⟨92784140476622946222453298,557702036893939360447070208⟩ false 73 (by decide +kernel),
  joint .b41472_22194Path 0 (by decide) ⟨28962341060223105123878962,174085318024506601157689344⟩ true 84 (by decide +kernel),
  joint .b41472_28338Path 3 (by decide) ⟨41237395767387975833056306,247867571952861937976475648⟩ true 75 (by decide +kernel),
  joint .b41472_28338Path 4 (by decide) ⟨190913869293462851078962,1147535055337323786928128⟩ true 72 (by decide +kernel),
  joint .b124416_106674Path 4 (by decide) ⟨2715219474395916032745778,16320498564797493858533376⟩ false 79 (by decide +kernel),
  joint .b41472_2404Path 0 (by decide) ⟨86887023180669313144885810,522255954073519803473068032⟩ true 84 (by decide +kernel),
  joint .b41472_10468Path 0 (by decide) ⟨1810146316263944023853362,10880332376531662572355584⟩ true 80 (by decide +kernel)]

private theorem c59049r9823Ok : Holds B 9823 59049 :=
  leaf (k:=32) (rs:=c59049r9823) good (by decide) (by decide +kernel)

private def c59049r29506 : List Token := [
  joint .b13824_11442Path 10 (by decide) ⟨13063350911309503232642866,26142282979403407520956416⟩ true 67 (by decide +kernel),
  joint .b41472_22194Path 0 (by decide) ⟨97864627951940969810757682,195845982777569926302400512⟩ false 81 (by decide +kernel),
  joint .b41472_16050Path 2 (by decide) ⟨123859919751675289722192178,247867571952861937976475648⟩ false 75 (by decide +kernel),
  joint .b41472_16050Path 1 (by decide) ⟨82573279834450193148128050,165245047968574625317650432⟩ false 76 (by decide +kernel),
  joint .b41472_15538Path 16 (by decide) ⟨73398470963955727135799602,146884487083177444726800384⟩ true 79 (by decide +kernel),
  joint .b41472_33508Path 0 (by decide) ⟨73398470963955726929400370,146884487083177444726800384⟩ false 79 (by decide +kernel),
  joint .b41472_19684Path 0 (by decide) ⟨146796941927911453342451506,293768974166354889453600768⟩ false 80 (by decide +kernel),
  joint .b41472_19684Path 1 (by decide) ⟨278684819441269399704810034,557702036893939360447070208⟩ false 73 (by decide +kernel),
  paired .of729_76 0 (by decide) ⟨41480436516630795326,83010348331692982272⟩
      .of729_452 0 (by decide) true 82 (by decide +kernel),
  joint .b41472_18610Path 0 (by decide) ⟨82573279834450192529508658,165245047968574625317650432⟩ true 76 (by decide +kernel),
  joint .b41472_28338Path 0 (by decide) ⟨5436923775107831606895922,10880332376531662572355584⟩ true 80 (by decide +kernel),
  joint .b41472_12772Path 0 (by decide) ⟨195729255903881937858368050,391691965555139852604801024⟩ true 82 (by decide +kernel)]

private theorem c59049r29506Ok : Holds B 29506 59049 :=
  leaf (k:=32) (rs:=c59049r29506) good (by decide) (by decide +kernel)

private def c59049r49189 : List Token := [
  joint .b124416_32946Path 3 (by decide) ⟨145019219743227507080140594,174085318024506601157689344⟩ true 84 (by decide +kernel),
  joint .b41472_22194Path 0 (by decide) ⟨290038439486455017770190898,348170636049013202315378688⟩ true 85 (by decide +kernel),
  paired .of729_170 0 (by decide) ⟨360159128266641270,432345564227567616⟩
      .of729_531 3 (by decide) false 77 (by decide +kernel)]

private theorem c59049r49189Ok : Holds B 49189 59049 :=
  leaf (k:=32) (rs:=c59049r49189) good (by decide) (by decide +kernel)

private def c59049r16384 : List Token := [
  joint .b13824_11442Path 10 (by decide) ⟨7253954693664301561319218,26142282979403407520956416⟩ true 67 (by decide +kernel),
  joint .b41472_22194Path 0 (by decide) ⟨54343298445814319521335346,195845982777569926302400512⟩ false 81 (by decide +kernel),
  joint .b41472_16050Path 2 (by decide) ⟨68778237095483747949642034,247867571952861937976475648⟩ false 75 (by decide +kernel),
  joint .b41472_16050Path 1 (by decide) ⟨45852158063655831966427954,165245047968574625317650432⟩ false 76 (by decide +kernel),
  joint .b41472_15538Path 16 (by decide) ⟨40757473834360739418732850,146884487083177444726800384⟩ true 79 (by decide +kernel),
  joint .b41472_33508Path 0 (by decide) ⟨40757473834360739212333618,146884487083177444726800384⟩ false 79 (by decide +kernel),
  joint .b41472_19684Path 0 (by decide) ⟨81514947668721477908318002,293768974166354889453600768⟩ false 80 (by decide +kernel),
  joint .b41472_19684Path 1 (by decide) ⟨154751033464838430716572210,557702036893939360447070208⟩ false 73 (by decide +kernel),
  joint .b41472_12772Path 0 (by decide) ⟨5731519757956978903388722,20655630996071828164706304⟩ true 73 (by decide +kernel),
  direct ⟨31129325362,19327352832⟩ (fun t => .gate0 t) ⟨333618358589997,1202315964973056⟩ false 70,
  joint .b41472_15538Path 0 (by decide) ⟨72457731261085756926910258,261127977036759901736534016⟩ true 83 (by decide +kernel),
  joint .b41472_22194Path 0 (by decide) ⟨33583123581779172263986,121029087867608368152576⟩ true 64 (by decide +kernel),
  joint .b41472_22194Path 0 (by decide) ⟨91704316127311659683416114,330490095937149250635300864⟩ true 77 (by decide +kernel),
  joint .b4608_1202Path 2 (by decide) ⟨34389118547741872665469234,123933785976430968988237824⟩ false 74 (by decide +kernel)]

private theorem c59049r16384Ok : Holds B 16384 59049 :=
  leaf (k:=32) (rs:=c59049r16384) good (by decide) (by decide +kernel)

private def c59049r36067 : List Token := [
  joint .b41472_28338Path 0 (by decide) ⟨53166796757779686450881842,87042659012253300578844672⟩ true 83 (by decide +kernel),
  joint .b41472_33508Path 0 (by decide) ⟨89718969528753220787933746,146884487083177444726800384⟩ false 79 (by decide +kernel),
  joint .b41472_19684Path 0 (by decide) ⟨179437939057506441059518258,293768974166354889453600768⟩ false 80 (by decide +kernel),
  joint .b41472_19684Path 1 (by decide) ⟨340651712429484884198928946,557702036893939360447070208⟩ false 73 (by decide +kernel),
  joint .b41472_12772Path 0 (by decide) ⟨12616730089980921624957490,20655630996071828164706304⟩ true 73 (by decide +kernel),
  joint .b41472_28338Path 0 (by decide) ⟨103841399917538449122610,170005193383307227693056⟩ true 74 (by decide +kernel),
  joint .b41472_23140Path 0 (by decide) ⟨26583398378889843089117746,43521329506126650289422336⟩ false 82 (by decide +kernel),
  joint .b124416_75954Path 1 (by decide) ⟨100933840719847372973273650,165245047968574625317650432⟩ false 76 (by decide +kernel),
  lifted ⟨2163362498282050995349,3541774862152233910272⟩ .of243_104 12 (by decide) false 80 (by decide +kernel),
  paired .of729_220 0 (by decide) ⟨28520892311335633220,46693320936577302528⟩
      .of81_28 0 (by decide) false 79 (by decide +kernel)]

private theorem c59049r36067Ok : Holds B 36067 59049 :=
  leaf (k:=32) (rs:=c59049r36067) good (by decide) (by decide +kernel)

private def c59049r55750 : List Token := [
  joint .b13824_11442Path 10 (by decide) ⟨24682143346599906575290162,26142282979403407520956416⟩ true 67 (by decide +kernel),
  joint .b41472_22194Path 0 (by decide) ⟨184907286964194270389602354,195845982777569926302400512⟩ false 81 (by decide +kernel),
  joint .b41472_10468Path 0 (by decide) ⟨328724065714123147090217266,348170636049013202315378688⟩ true 85 (by decide +kernel),
  joint .b41472_15538Path 16 (by decide) ⟨138680465223145702569933106,146884487083177444726800384⟩ true 79 (by decide +kernel),
  joint .b41472_33508Path 0 (by decide) ⟨138680465223145702363533874,146884487083177444726800384⟩ false 79 (by decide +kernel),
  joint .b41472_22194Path 0 (by decide) ⟨20545254107132696618731570,21760664753063325144711168⟩ true 81 (by decide +kernel),
  joint .b124416_37554Path 0 (by decide) ⟨148092860079599438800564786,156853697876420445125738496⟩ true 68 (by decide +kernel),
  paired .of729_600 0 (by decide) ⟨4649624925137725921,4924686192529637376⟩
      .of81_73 0 (by decide) true 73 (by decide +kernel)]

private theorem c59049r55750Ok : Holds B 55750 59049 :=
  leaf (k:=32) (rs:=c59049r55750) good (by decide) (by decide +kernel)

private def c59049r14251 : List Token := [
  joint .b41472_23140Path 0 (by decide) ⟨21008374955355970405700146,87042659012253300578844672⟩ false 83 (by decide +kernel),
  joint .b124416_60594Path 0 (by decide) ⟨13294362276436200022112050,55081682656191541772550144⟩ true 76 (by decide +kernel),
  joint .b41472_2404Path 0 (by decide) ⟨21294997777269997154636338,88230205055486500383227904⟩ false 64 (by decide +kernel),
  paired .of729_76 0 (by decide) ⟨313049181630551372,1297036692682702848⟩
      .of81_64 0 (by decide) false 76 (by decide +kernel),
  joint .b41472_13490Path 3 (by decide) ⟨94537687299101866538740018,391691965555139852604801024⟩ true 82 (by decide +kernel)]

private theorem c59049r14251Ok : Holds B 14251 59049 :=
  leaf (k:=32) (rs:=c59049r14251) good (by decide) (by decide +kernel)

private def c59049r53617 : List Token := [
  joint .b13824_11442Path 10 (by decide) ⟨23737817623978567208963890,26142282979403407520956416⟩ true 67 (by decide +kernel),
  joint .b13824_11442Path 11 (by decide) ⟨7912605874659522402988594,8714094326467802506985472⟩ false 67 (by decide +kernel),
  joint .b13824_11442Path 12 (by decide) ⟨659383822888293533582386,726174527205650208915456⟩ true 65 (by decide +kernel),
  joint .b41472_28338Path 4 (by decide) ⟨39518407148429085481552690,43521329506126650289422336⟩ false 82 (by decide +kernel),
  joint .b4608_1202Path 21 (by decide) ⟨355665664335861769363927858,391691965555139852604801024⟩ false 82 (by decide +kernel),
  joint .b4608_1202Path 2 (by decide) ⟨56267419553134381481402674,61966892988215484494118912⟩ false 73 (by decide +kernel),
  joint .b41472_41138Path 3 (by decide) ⟨50015484047230560891546418,55081682656191541772550144⟩ false 76 (by decide +kernel),
  joint .b41472_22194Path 0 (by decide) ⟨10550141166212696428906546,11618792435290403342647296⟩ true 69 (by decide +kernel),
  joint .b41472_17586Path 8 (by decide) ⟨59277610722643627672341298,65281994259189975434133504⟩ true 81 (by decide +kernel),
  joint .b41472_22194Path 0 (by decide) ⟨2469900446776817801627698,2720083094132915643088896⟩ true 78 (by decide +kernel)]

private theorem c59049r53617Ok : Holds B 53617 59049 :=
  leaf (k:=32) (rs:=c59049r53617) good (by decide) (by decide +kernel)

private def c59049r3316 : List Token := [
  joint .b41472_37042Path 0 (by decide) ⟨611170503395114338209586,10880332376531662572355584⟩ true 80 (by decide +kernel),
  paired .of729_212 0 (by decide) ⟨69157421740243575,1231171548132409344⟩
      .of243_189 24 (by decide) true 70 (by decide +kernel),
  lifted ⟨62948622099563930773,1120639702477855260672⟩ .of243_104 12 (by decide) true 72 (by decide +kernel),
  joint .b41472_12772Path 0 (by decide) ⟨18564304040626597978214962,330490095937149250635300864⟩ false 77 (by decide +kernel),
  joint .b41472_37042Path 0 (by decide) ⟨4889364027160914629480242,87042659012253300578844672⟩ true 83 (by decide +kernel),
  paired .of729_220 0 (by decide) ⟨2622859254148497084,46693320936577302528⟩
      .of81_64 0 (by decide) false 79 (by decide +kernel),
  joint .b124416_37554Path 0 (by decide) ⟨8810792738031764162163250,156853697876420445125738496⟩ true 68 (by decide +kernel),
  paired .of729_600 0 (by decide) ⟨276629686960974305,4924686192529637376⟩
      .of81_73 0 (by decide) true 73 (by decide +kernel)]

private theorem c59049r3316Ok : Holds B 3316 59049 :=
  leaf (k:=32) (rs:=c59049r3316) good (by decide) (by decide +kernel)

private def c59049r21541 : List Token := [
  joint .b13824_11442Path 10 (by decide) ⟨9537071314179185345728306,26142282979403407520956416⟩ true 67 (by decide +kernel),
  joint .b13824_11442Path 11 (by decide) ⟨3179023771393061781910066,8714094326467802506985472⟩ false 67 (by decide +kernel),
  joint .b13824_11442Path 12 (by decide) ⟨264918647616088481825842,726174527205650208915456⟩ true 65 (by decide +kernel),
  paired .of729_76 0 (by decide) ⟨2839063010289014092,7782220156096217088⟩
      .of81_64 0 (by decide) false 77 (by decide +kernel),
  joint .b41472_22194Path 0 (by decide) ⟨5953946670153626483296306,16320498564797493858533376⟩ true 79 (by decide +kernel),
  joint .b41472_28338Path 0 (by decide) ⟨31754382240819341197665586,87042659012253300578844672⟩ false 83 (by decide +kernel),
  joint .b41472_37042Path 0 (by decide) ⟨7938595560204836069953330,21760664753063325144711168⟩ true 81 (by decide +kernel),
  joint .b41472_37042Path 0 (by decide) ⟨26792760015691321737203506,73442243541588722363400192⟩ false 78 (by decide +kernel)]

private theorem c59049r21541Ok : Holds B 21541 59049 :=
  leaf (k:=32) (rs:=c59049r21541) good (by decide) (by decide +kernel)

private def c59049r41224 : List Token := [
  joint .b13824_11442Path 10 (by decide) ⟨18251165640646987852713778,26142282979403407520956416⟩ true 67 (by decide +kernel),
  joint .b13824_11442Path 11 (by decide) ⟨6083721880215662617571890,8714094326467802506985472⟩ false 67 (by decide +kernel),
  joint .b13824_11442Path 12 (by decide) ⟨506976823351305218130994,726174527205650208915456⟩ true 65 (by decide +kernel),
  joint .b124416_23730Path 0 (by decide) ⟨121537203823140882993695026,174085318024506601157689344⟩ true 84 (by decide +kernel),
  joint .b41472_100Path 0 (by decide) ⟨273458708602066986817964338,391691965555139852604801024⟩ true 82 (by decide +kernel),
  paired .of729_357 0 (by decide) ⟨804909095652506636,1152921504606846976⟩
      .of81_73 0 (by decide) false 82 (by decide +kernel),
  joint .b41472_28338Path 0 (by decide) ⟨273458708602066984209311026,391691965555139852604801024⟩ false 82 (by decide +kernel),
  joint .b41472_100Path 0 (by decide) ⟨410188062903100476300347698,587537948332709778907201536⟩ false 81 (by decide +kernel),
  joint .b41472_37042Path 0 (by decide) ⟨51973045906373648697249586,74444235515566734698348544⟩ false 59 (by decide +kernel),
  joint .b41472_22194Path 0 (by decide) ⟨136729354301033492059916338,195845982777569926302400512⟩ false 81 (by decide +kernel),
  joint .b41472_33508Path 0 (by decide) ⟨364611611469422645635486258,522255954073519803473068032⟩ true 84 (by decide +kernel),
  joint .b41472_12772Path 0 (by decide) ⟨86524044518622756732703282,123933785976430968988237824⟩ true 74 (by decide +kernel)]

private theorem c59049r41224Ok : Holds B 41224 59049 :=
  leaf (k:=32) (rs:=c59049r41224) good (by decide) (by decide +kernel)

private def c59049r47785 : List Token := [
  joint .b41472_37042Path 0 (by decide) ⟨550312566160058391711538,680020773533228910772224⟩ true 76 (by decide +kernel),
  joint .b124416_42162Path 0 (by decide) ⟨79245009527048408380363570,97922991388784963151200256⟩ false 80 (by decide +kernel),
  joint .b41472_37042Path 0 (by decide) ⟨133725953576894189140168498,165245047968574625317650432⟩ true 76 (by decide +kernel),
  joint .b41472_19684Path 0 (by decide) ⟨158490019054096815458764594,195845982777569926302400512⟩ false 81 (by decide +kernel),
  joint .b41472_100Path 0 (by decide) ⟨422640050810924841221638450,522255954073519803473068032⟩ true 84 (by decide +kernel),
  joint .b41472_17586Path 8 (by decide) ⟨475470057162290446381353778,587537948332709778907201536⟩ true 81 (by decide +kernel)]

private theorem c59049r47785Ok : Holds B 47785 59049 :=
  leaf (k:=32) (rs:=c59049r47785) good (by decide) (by decide +kernel)

private def c59049r14980 : List Token := [
  paired .of729_212 0 (by decide) ⟨146249769024731764,576460752303423488⟩
      .of243_239 1 (by decide) false 80 (by decide +kernel),
  joint .b41472_19684Path 0 (by decide) ⟨6210836911097525275084594,24480747847196240787800064⟩ false 78 (by decide +kernel),
  joint .b41472_19684Path 1 (by decide) ⟨11790885698411708139418162,46475169741161613370589184⟩ false 71 (by decide +kernel),
  joint .b41472_37042Path 0 (by decide) ⟨1380185980243893986512690,5440166188265831286177792⟩ false 79 (by decide +kernel)]

private theorem c59049r14980Ok : Holds B 14980 59049 :=
  leaf (k:=32) (rs:=c59049r14980) good (by decide) (by decide +kernel)

private def c59049r54346 : List Token := [
  joint .b13824_11442Path 10 (by decide) ⟨24060561858292189524037426,26142282979403407520956416⟩ true 67 (by decide +kernel),
  joint .b13824_11442Path 11 (by decide) ⟨8020187286097396508013106,8714094326467802506985472⟩ false 67 (by decide +kernel),
  joint .b13824_11442Path 12 (by decide) ⟨668348940508116375667762,726174527205650208915456⟩ true 65 (by decide +kernel),
  joint .b41472_28338Path 0 (by decide) ⟨40055707512702254165091634,43521329506126650289422336⟩ true 82 (by decide +kernel),
  paired .of729_131 5 (by decide) ⟨9326196162193606,10133099161583616⟩
      .of81_28 1 (by decide) true 79 (by decide +kernel),
  paired .of729_131 0 (by decide) ⟨9326196162193606,10133099161583616⟩
      .of81_28 1 (by decide) true 81 (by decide +kernel),
  joint .b124416_6322Path 7 (by decide) ⟨48121123716584379623584306,52284565958806815041912832⟩ true 68 (by decide +kernel),
  joint .b124416_6322Path 6 (by decide) ⟨8020187286097396603930930,8714094326467802506985472⟩ true 67 (by decide +kernel),
  joint .b41472_31204Path 0 (by decide) ⟨240334245076213527196617010,261127977036759901736534016⟩ true 83 (by decide +kernel)]

private theorem c59049r54346Ok : Holds B 54346 59049 :=
  leaf (k:=32) (rs:=c59049r54346) good (by decide) (by decide +kernel)

private def c59049r4045 : List Token := [
  joint .b13824_11442Path 10 (by decide) ⟨1791209690652249783963442,26142282979403407520956416⟩ true 67 (by decide +kernel),
  joint .b13824_11442Path 11 (by decide) ⟨597069896884083261321778,8714094326467802506985472⟩ false 67 (by decide +kernel),
  joint .b13824_11442Path 12 (by decide) ⟨49755824740340271776818,726174527205650208915456⟩ true 65 (by decide +kernel),
  paired .of729_76 0 (by decide) ⟨533220001075320140,7782220156096217088⟩
      .of81_64 0 (by decide) false 77 (by decide +kernel),
  paired .of729_357 0 (by decide) ⟨315982222859448972,4611686018427387904⟩
      .of81_73 0 (by decide) true 84 (by decide +kernel),
  paired .of729_90 0 (by decide) ⟨157991111429724522,2305843009213693952⟩
      .of729_491 12 (by decide) true 83 (by decide +kernel)]

private theorem c59049r4045Ok : Holds B 4045 59049 :=
  leaf (k:=32) (rs:=c59049r4045) good (by decide) (by decide +kernel)

private def c59049r23728 : List Token := [
  joint .b13824_11442Path 10 (by decide) ⟨10505304017120052290948914,26142282979403407520956416⟩ true 67 (by decide +kernel),
  joint .b13824_11442Path 11 (by decide) ⟨3501768005706684096983602,8714094326467802506985472⟩ false 67 (by decide +kernel),
  joint .b13824_11442Path 12 (by decide) ⟨291814000475557008081970,726174527205650208915456⟩ true 65 (by decide +kernel),
  paired .of729_76 0 (by decide) ⟨3127293386440725836,7782220156096217088⟩
      .of81_64 0 (by decide) false 77 (by decide +kernel),
  paired .of729_600 0 (by decide) ⟨1853210895668578273,4611686018427387904⟩
      .of81_73 0 (by decide) true 84 (by decide +kernel),
  joint .b41472_37042Path 0 (by decide) ⟨614850898121338127634226,1530046740449765049237504⟩ true 74 (by decide +kernel),
  paired .of729_76 0 (by decide) ⟨18763760318644352076,46693320936577302528⟩
      .of81_64 0 (by decide) true 78 (by decide +kernel),
  joint .b124416_32946Path 3 (by decide) ⟨104934553279375040656938802,261127977036759901736534016⟩ false 83 (by decide +kernel),
  paired .of729_220 3 (by decide) ⟨390911673305090667,972777519512027136⟩
      .of729_328 0 (by decide) true 81 (by decide +kernel),
  paired .of729_87 0 (by decide) ⟨10858657591808073,27021597764222976⟩
      .of81_73 0 (by decide) true 78 (by decide +kernel),
  joint .b41472_12772Path 0 (by decide) ⟨1639602394990235062407730,4080124641199373464633344⟩ false 77 (by decide +kernel)]

private theorem c59049r23728Ok : Holds B 23728 59049 :=
  leaf (k:=32) (rs:=c59049r23728) good (by decide) (by decide +kernel)

private def c59049r43411 : List Token := [
  joint .b41472_37042Path 0 (by decide) ⟨255969616388837808197062450,348170636049013202315378688⟩ true 85 (by decide +kernel),
  joint .b41472_23140Path 0 (by decide) ⟨182228369479944103690801714,247867571952861937976475648⟩ true 75 (by decide +kernel),
  paired .of729_220 0 (by decide) ⟨34328200630836788924,46693320936577302528⟩
      .of81_64 0 (by decide) false 79 (by decide +kernel),
  joint .b124416_37554Path 0 (by decide) ⟨115316390061527128136430130,156853697876420445125738496⟩ true 68 (by decide +kernel),
  paired .of729_600 0 (by decide) ⟨3620552410283567585,4924686192529637376⟩
      .of81_73 0 (by decide) true 73 (by decide +kernel)]

private theorem c59049r43411Ok : Holds B 43411 59049 :=
  leaf (k:=32) (rs:=c59049r43411) good (by decide) (by decide +kernel)

private def c59049r30289 : List Token := [
  joint .b13824_11442Path 10 (by decide) ⟨13410002125942653126610738,26142282979403407520956416⟩ true 67 (by decide +kernel),
  joint .b13824_11442Path 11 (by decide) ⟨4470000708647551042204210,8714094326467802506985472⟩ false 67 (by decide +kernel),
  joint .b13824_11442Path 12 (by decide) ⟨372500059053962586850354,726174527205650208915456⟩ true 65 (by decide +kernel),
  joint .b13824_11442Path 12 (by decide) ⟨50230789856297308804711474,97922991388784963151200256⟩ false 80 (by decide +kernel),
  paired .of729_90 0 (by decide) ⟨4731240906543242730,9223372036854775808⟩
      .of729_491 12 (by decide) true 85 (by decide +kernel),
  joint .b41472_41138Path 3 (by decide) ⟨28254819294167235746835250,55081682656191541772550144⟩ false 76 (by decide +kernel),
  paired .of729_76 0 (by decide) ⟨1330661504965286996,2594073385365405696⟩
      .of81_28 0 (by decide) false 77 (by decide +kernel),
  joint .b41472_40420Path 0 (by decide) ⟨60345009566741937658152754,117640273407315333844303872⟩ false 66 (by decide +kernel),
  joint .b41472_2404Path 0 (by decide) ⟨8371798309382884606906930,16320498564797493858533376⟩ false 79 (by decide +kernel)]

private theorem c59049r30289Ok : Holds B 30289 59049 :=
  leaf (k:=32) (rs:=c59049r30289) good (by decide) (by decide +kernel)

private def c59049r17167 : List Token := [
  joint .b41472_40420Path 0 (by decide) ⟨48043336111707346944804658,165245047968574625317650432⟩ false 76 (by decide +kernel),
  joint .b41472_40420Path 6 (by decide) ⟨60804847266379610977018162,209138263835227260167651328⟩ false 70 (by decide +kernel),
  joint .b41472_28338Path 4 (by decide) ⟨6326694467385329638886194,21760664753063325144711168⟩ true 81 (by decide +kernel),
  paired .of729_212 0 (by decide) ⟨357950747845376631,1231171548132409344⟩
      .of243_189 24 (by decide) true 70 (by decide +kernel),
  lifted ⟨325814725149925041301,1120639702477855260672⟩ .of243_104 12 (by decide) true 72 (by decide +kernel),
  joint .b41472_12772Path 0 (by decide) ⟨170820750619403900079084082,587537948332709778907201536⟩ false 81 (by decide +kernel),
  joint .b41472_33508Path 0 (by decide) ⟨101227111478165274071175730,348170636049013202315378688⟩ false 85 (by decide +kernel),
  joint .b41472_28338Path 0 (by decide) ⟨170820750619403900119770418,587537948332709778907201536⟩ true 81 (by decide +kernel),
  paired .of729_600 0 (by decide) ⟨754200752661863521,2594073385365405696⟩
      .of81_73 0 (by decide) true 80 (by decide +kernel),
  paired .of729_600 0 (by decide) ⟨1431802991381506529,4924686192529637376⟩
      .of81_73 0 (by decide) true 73 (by decide +kernel)]

private theorem c59049r17167Ok : Holds B 17167 59049 :=
  leaf (k:=32) (rs:=c59049r17167) good (by decide) (by decide +kernel)

private def c59049r36850 : List Token := [
  joint .b13824_178Path 5 (by decide) ⟨217283990161169675170796338,348170636049013202315378688⟩ false 85 (by decide +kernel),
  joint .b41472_23140Path 0 (by decide) ⟨30555561116414485570818610,48961495694392481575600128⟩ true 79 (by decide +kernel),
  joint .b41472_41138Path 3 (by decide) ⟨34375006255966295943785266,55081682656191541772550144⟩ false 76 (by decide +kernel),
  paired .of729_76 0 (by decide) ⟨1618891881116998740,2594073385365405696⟩
      .of81_28 0 (by decide) false 77 (by decide +kernel),
  joint .b41472_37042Path 0 (by decide) ⟨1697531173134138051120946,2720083094132915643088896⟩ true 78 (by decide +kernel)]

private theorem c59049r36850Ok : Holds B 36850 59049 :=
  leaf (k:=32) (rs:=c59049r36850) good (by decide) (by decide +kernel)

private def c59049r56533 : List Token := [
  joint .b41472_17074Path 4 (by decide) ⟨333340868844174074677106482,348170636049013202315378688⟩ false 85 (by decide +kernel),
  joint .b41472_22194Path 0 (by decide) ⟨14831878258508477809952818,15491723247053871123529728⟩ true 71 (by decide +kernel),
  joint .b41472_41138Path 3 (by decide) ⟨52735567141363476534635314,55081682656191541772550144⟩ true 76 (by decide +kernel),
  joint .b41472_28338Path 0 (by decide) ⟨105471134282726954726155570,110163365312383083545100288⟩ true 77 (by decide +kernel),
  joint .b41472_29874Path 3 (by decide) ⟨35157044760908984911360306,36721121770794361181700096⟩ false 77 (by decide +kernel),
  joint .b41472_12772Path 0 (by decide) ⟨500011303266261118369960498,522255954073519803473068032⟩ true 84 (by decide +kernel),
  paired .of729_76 0 (by decide) ⟨9429854239469196620,9849372385059274752⟩
      .of81_64 0 (by decide) false 71 (by decide +kernel),
  paired .of729_76 15 (by decide) ⟨9429854239469196620,9849372385059274752⟩
      .of81_64 0 (by decide) true 73 (by decide +kernel),
  paired .of729_76 0 (by decide) ⟨119211984459462436300,124515522497539473408⟩
      .of81_64 0 (by decide) false 81 (by decide +kernel),
  joint .b41472_17586Path 8 (by decide) ⟨474620104272271310802127666,495735143905723875952951296⟩ true 76 (by decide +kernel)]

private theorem c59049r56533Ok : Holds B 56533 59049 :=
  leaf (k:=32) (rs:=c59049r56533) good (by decide) (by decide +kernel)

private def c177147r2533 : List Token := [
  joint .b41472_31204Path 18 (by decide) ⟨664778809899542222058034,46475169741161613370589184⟩ true 71 (by decide +kernel),
  joint .b41472_31204Path 13 (by decide) ⟨11966018578191759997052722,836553055340909040670605312⟩ false 72 (by decide +kernel),
  joint .b41472_2404Path 0 (by decide) ⟨3786123065755986561897010,264690615166459501149683712⟩ false 64 (by decide +kernel),
  joint .b41472_28338Path 0 (by decide) ⟨21885722136610443191602,1530046740449765049237504⟩ false 74 (by decide +kernel),
  joint .b41472_23140Path 0 (by decide) ⟨693259838700437410354,48466299163780426235904⟩ false 50 (by decide +kernel),
  joint .b124416_37554Path 0 (by decide) ⟨19920870638123651117298226,1392682544196052809261514752⟩ true 87 (by decide +kernel),
  paired .of729_76 0 (by decide) ⟨2110891409781101132,147573952589676412928⟩
      .of81_64 0 (by decide) false 86 (by decide +kernel)]

private theorem c177147r2533Ok : Holds B 2533 177147 :=
  leaf (k:=32) (rs:=c177147r2533) good (by decide) (by decide +kernel)

private def c177147r61582 : List Token := [
  paired .of729_548 0 (by decide) ⟨901796641517693628,2594073385365405696⟩
      .of81_28 0 (by decide) true 77 (by decide +kernel),
  joint .b41472_28338Path 0 (by decide) ⟨68083366692676112295224626,195845982777569926302400512⟩ false 81 (by decide +kernel),
  joint .b41472_28338Path 4 (by decide) ⟨136166733385352224590449458,391691965555139852604801024⟩ true 82 (by decide +kernel),
  joint .b41472_12772Path 0 (by decide) ⟨484148385370141244988887602,1392682544196052809261514752⟩ true 87 (by decide +kernel),
  joint .b124416_42162Path 0 (by decide) ⟨12765631254876770950075186,36721121770794361181700096⟩ false 77 (by decide +kernel),
  joint .b41472_22194Path 0 (by decide) ⟨290817037025161438327605298,836553055340909040670605312⟩ true 72 (by decide +kernel),
  paired .of729_76 0 (by decide) ⟨28857492528566195916,83010348331692982272⟩
      .of81_64 0 (by decide) true 82 (by decide +kernel)]

private theorem c177147r61582Ok : Holds B 61582 177147 :=
  leaf (k:=32) (rs:=c177147r61582) good (by decide) (by decide +kernel)

private def c177147r120631 : List Token := [
  joint .b41472_31204Path 18 (by decide) ⟨31648225304007284469117490,46475169741161613370589184⟩ true 71 (by decide +kernel),
  joint .b41472_31204Path 13 (by decide) ⟨569668055472131120444122930,836553055340909040670605312⟩ false 72 (by decide +kernel),
  joint .b41472_2404Path 0 (by decide) ⟨180246533176728987328352818,264690615166459501149683712⟩ false 64 (by decide +kernel),
  joint .b124416_60594Path 0 (by decide) ⟨948375900102158845179623218,1392682544196052809261514752⟩ false 87 (by decide +kernel),
  joint .b41472_33508Path 0 (by decide) ⟨948375900102158844653507122,1392682544196052809261514752⟩ true 87 (by decide +kernel),
  paired .of729_220 0 (by decide) ⟨71542754683899568700,105059972107298930688⟩
      .of81_64 0 (by decide) false 77 (by decide +kernel),
  joint .b41472_12772Path 0 (by decide) ⟨800192165711196524271931954,1175075896665419557814403072⟩ true 82 (by decide +kernel),
  joint .b13824_178Path 5 (by decide) ⟨948375900102158839344190258,1392682544196052809261514752⟩ false 87 (by decide +kernel),
  paired .of729_220 0 (by decide) ⟨95390339578532757828,140079962809731907584⟩
      .of81_28 0 (by decide) false 79 (by decide +kernel)]

private theorem c177147r120631Ok : Holds B 120631 177147 :=
  leaf (k:=32) (rs:=c177147r120631) good (by decide) (by decide +kernel)

private def c177147r15655 : List Token := [
  joint .b13824_11442Path 10 (by decide) ⟨6931210459350679246245682,78426848938210222562869248⟩ true 67 (by decide +kernel),
  joint .b13824_11442Path 11 (by decide) ⟨2310403486450226415415858,26142282979403407520956416⟩ false 67 (by decide +kernel),
  joint .b13824_11442Path 12 (by decide) ⟨192533623870852201284658,2178523581616950626746368⟩ true 65 (by decide +kernel),
  joint .b4608_1202Path 2 (by decide) ⟨2434005319058674760360242,27540841328095770886275072⟩ false 75 (by decide +kernel),
  joint .b41472_23140Path 0 (by decide) ⟨15385317572321498974949938,174085318024506601157689344⟩ false 84 (by decide +kernel),
  paired .of729_90 0 (by decide) ⟨611357592436532138,6917529027641081856⟩
      .of729_491 12 (by decide) true 83 (by decide +kernel)]

private theorem c177147r15655Ok : Holds B 15655 177147 :=
  leaf (k:=32) (rs:=c177147r15655) good (by decide) (by decide +kernel)

private def c177147r74704 : List Token := [
  joint .b41472_37042Path 0 (by decide) ⟨73413756913823699963203378,174085318024506601157689344⟩ true 84 (by decide +kernel),
  joint .b41472_22194Path 0 (by decide) ⟨247771429584154989118490674,587537948332709778907201536⟩ false 81 (by decide +kernel),
  joint .b41472_29874Path 0 (by decide) ⟨82590476528051663047409458,195845982777569926302400512⟩ false 81 (by decide +kernel),
  joint .b41472_37042Path 0 (by decide) ⟨34842857285271795346427698,82622523984287312658825216⟩ false 75 (by decide +kernel),
  joint .b41472_23140Path 0 (by decide) ⟨20438789127648018469426,48466299163780426235904⟩ false 50 (by decide +kernel),
  joint .b41472_15538Path 0 (by decide) ⟨1720634927667742999240498,4080124641199373464633344⟩ true 77 (by decide +kernel),
  joint .b13824_178Path 1 (by decide) ⟨293655027655294806270896434,696341272098026404630757376⟩ true 86 (by decide +kernel)]

private theorem c177147r74704Ok : Holds B 74704 177147 :=
  leaf (k:=32) (rs:=c177147r74704) good (by decide) (by decide +kernel)

private def c177147r133753 : List Token := [
  joint .b41472_17074Path 4 (by decide) ⟨65721098127662950178690866,87042659012253300578844672⟩ true 83 (by decide +kernel),
  joint .b41472_100Path 0 (by decide) ⟨216610064629748492290354,286883763834330946732032⟩ false 70 (by decide +kernel),
  joint .b41472_28338Path 4 (by decide) ⟨197163294382988850038491954,261127977036759901736534016⟩ false 83 (by decide +kernel),
  joint .b41472_23140Path 0 (by decide) ⟨385084559341775097729586,510015580149921683079168⟩ true 74 (by decide +kernel),
  joint .b41472_34660Path 0 (by decide) ⟨788653177531955385951928114,1044511908147039606946136064⟩ false 85 (by decide +kernel),
  joint .b41472_12772Path 0 (by decide) ⟨262884392510651795296260658,348170636049013202315378688⟩ true 85 (by decide +kernel)]

private theorem c177147r133753Ok : Holds B 133753 177147 :=
  leaf (k:=32) (rs:=c177147r133753) good (by decide) (by decide +kernel)

private def c177147r55021 : List Token := [
  joint .b13824_11442Path 10 (by decide) ⟨24359399112286284260216626,78426848938210222562869248⟩ true 67 (by decide +kernel),
  joint .b13824_11442Path 11 (by decide) ⟨8119799704095428086739506,26142282979403407520956416⟩ false 67 (by decide +kernel),
  joint .b13824_11442Path 12 (by decide) ⟨676649975341285673894962,2178523581616950626746368⟩ true 65 (by decide +kernel),
  joint .b41472_2404Path 0 (by decide) ⟨81106415699984450121929266,261127977036759901736534016⟩ true 83 (by decide +kernel),
  joint .b124416_32946Path 3 (by decide) ⟨6758867974998704409777970,21760664753063325144711168⟩ false 81 (by decide +kernel),
  paired .of729_90 0 (by decide) ⟨544474999136171158,1752976676930715648⟩
      .of81_28 0 (by decide) false 62 (by decide +kernel),
  paired .of729_76 0 (by decide) ⟨18355305320672897676,59096234310355648512⟩
      .of729_269 0 (by decide) true 72 (by decide +kernel),
  joint .b41472_12772Path 0 (by decide) ⟨519667181062107417577034290,1673106110681818081341210624⟩ true 73 (by decide +kernel)]

private theorem c177147r55021Ok : Holds B 55021 177147 :=
  leaf (k:=32) (rs:=c177147r55021) good (by decide) (by decide +kernel)

private def c177147r114070 : List Token := [
  joint .b41472_28338Path 0 (by decide) ⟨112099383141491833361229106,174085318024506601157689344⟩ false 84 (by decide +kernel),
  paired .of729_76 0 (by decide) ⟨8456455575731432532,13132496513412366336⟩
      .of81_28 0 (by decide) true 73 (by decide +kernel),
  paired .of729_600 0 (by decide) ⟨9513512522697861601,14774058577588912128⟩
      .of81_73 0 (by decide) true 73 (by decide +kernel)]

private theorem c177147r114070Ok : Holds B 114070 177147 :=
  leaf (k:=32) (rs:=c177147r114070) good (by decide) (by decide +kernel)

private def c177147r173119 : List Token := [
  joint .b41472_35506Path 9 (by decide) ⟨170127822482994033947980594,174085318024506601157689344⟩ true 84 (by decide +kernel),
  joint .b41472_12772Path 0 (by decide) ⟨510383467448982102791197234,522255954073519803473068032⟩ false 84 (by decide +kernel),
  joint .b4608_1202Path 2 (by decide) ⟨817535627424993078001082674,836553055340909040670605312⟩ false 72 (by decide +kernel),
  joint .b41472_19684Path 2 (by decide) ⟨107659012665019664555647282,110163365312383083545100288⟩ false 77 (by decide +kernel),
  joint .b13824_11442Path 12 (by decide) ⟨1361022579863952283559625778,1392682544196052809261514752⟩ false 87 (by decide +kernel),
  joint .b41472_22194Path 0 (by decide) ⟨645954075990117978329974834,660980191874298501270601728⟩ false 78 (by decide +kernel),
  joint .b41472_12772Path 0 (by decide) ⟨127595866862245526580793906,130563988518379950868267008⟩ true 82 (by decide +kernel),
  joint .b41472_22194Path 0 (by decide) ⟨630814527334099588352050,645488468627244630147072⟩ false 68 (by decide +kernel)]

private theorem c177147r173119Ok : Holds B 173119 177147 :=
  leaf (k:=32) (rs:=c177147r173119) good (by decide) (by decide +kernel)

private def c177147r30964 : List Token := [
  joint .b41472_30052Path 0 (by decide) ⟨7607431942992554550773554,43521329506126650289422336⟩ true 82 (by decide +kernel),
  joint .b41472_12772Path 0 (by decide) ⟨136933774973865979395478066,783383931110279705209602048⟩ true 83 (by decide +kernel),
  paired .of729_413 0 (by decide) ⟨50382030957225656,288230376151711744⟩
      .of243_27 0 (by decide) false 78 (by decide +kernel)]

private theorem c177147r30964Ok : Holds B 30964 177147 :=
  leaf (k:=32) (rs:=c177147r30964) good (by decide) (by decide +kernel)

private def c177147r90013 : List Token := [
  joint .b41472_2404Path 0 (by decide) ⟨691079430574003270226482,1360041547066457821544448⟩ true 77 (by decide +kernel),
  joint .b41472_12772Path 0 (by decide) ⟨398061752010625881132012082,783383931110279705209602048⟩ true 83 (by decide +kernel),
  paired .of729_656 0 (by decide) ⟨146458823007796237,288230376151711744⟩
      .of243_27 0 (by decide) false 78 (by decide +kernel)]

private theorem c177147r90013Ok : Holds B 90013 177147 :=
  leaf (k:=32) (rs:=c177147r90013) good (by decide) (by decide +kernel)

private def c177147r15709 : List Token := [
  joint .b41472_31204Path 0 (by decide) ⟨30876768549931526194088242,348170636049013202315378688⟩ true 85 (by decide +kernel),
  joint .b41472_41138Path 3 (by decide) ⟨14654403823502657531390770,165245047968574625317650432⟩ false 76 (by decide +kernel),
  joint .b41472_37042Path 0 (by decide) ⟨18546979839120551089262386,209138263835227260167651328⟩ true 70 (by decide +kernel),
  joint .b41472_33508Path 0 (by decide) ⟨46315152824897288377504306,522255954073519803473068032⟩ true 84 (by decide +kernel),
  paired .of729_220 0 (by decide) ⟨9585410527242820,108086391056891904⟩
      .of81_28 0 (by decide) false 75 (by decide +kernel)]

private theorem c177147r15709Ok : Holds B 15709 177147 :=
  leaf (k:=32) (rs:=c177147r15709) good (by decide) (by decide +kernel)

private def c177147r74758 : List Token := [
  paired .of729_220 0 (by decide) ⟨62278598036421003195,147573952589676412928⟩
      .of729_135 0 (by decide) true 87 (by decide +kernel)]

private theorem c177147r74758Ok : Holds B 74758 177147 :=
  leaf (k:=32) (rs:=c177147r74758) good (by decide) (by decide +kernel)

private def c177147r133807 : List Token := [
  joint .b41472_22194Path 0 (by decide) ⟨4109226967436567611836466,5440166188265831286177792⟩ false 79 (by decide +kernel),
  joint .b41472_40420Path 0 (by decide) ⟨249635538271771482416891698,330490095937149250635300864⟩ true 77 (by decide +kernel),
  paired .of729_220 0 (by decide) ⟨81643004565170756,108086391056891904⟩
      .of81_28 0 (by decide) false 75 (by decide +kernel)]

private theorem c177147r133807Ok : Holds B 133807 177147 :=
  leaf (k:=32) (rs:=c177147r133807) good (by decide) (by decide +kernel)

private def c177147r33934 : List Token := [
  joint .b41472_40420Path 0 (by decide) ⟨94964769485500141788088114,495735143905723875952951296⟩ false 76 (by decide +kernel),
  joint .b41472_12772Path 0 (by decide) ⟨133393585669618854846566962,696341272098026404630757376⟩ true 86 (by decide +kernel),
  paired .of729_220 0 (by decide) ⟨838569089090383862,4377498837804122112⟩
      .of243_88 17 (by decide) false 74 (by decide +kernel),
  paired .of729_76 0 (by decide) ⟨745394745858118988,3891110078048108544⟩
      .of81_64 0 (by decide) false 76 (by decide +kernel),
  joint .b41472_13490Path 3 (by decide) ⟨225101675817481817407007026,1175075896665419557814403072⟩ true 82 (by decide +kernel)]

private theorem c177147r33934Ok : Holds B 33934 177147 :=
  leaf (k:=32) (rs:=c177147r33934) good (by decide) (by decide +kernel)

private def c177147r92983 : List Token := [
  joint .b13824_11442Path 10 (by decide) ⟨41166006276914172222934834,78426848938210222562869248⟩ true 67 (by decide +kernel),
  joint .b13824_11442Path 11 (by decide) ⟨13722002092304724074312242,26142282979403407520956416⟩ false 67 (by decide +kernel),
  joint .b13824_11442Path 12 (by decide) ⟨1143500174358727006192690,2178523581616950626746368⟩ true 65 (by decide +kernel),
  paired .of729_600 0 (by decide) ⟨4841318965430096225,9223372036854775808⟩
      .of81_73 0 (by decide) true 85 (by decide +kernel),
  joint .b41472_100Path 0 (by decide) ⟨24394670386319509509523762,46475169741161613370589184⟩ true 71 (by decide +kernel),
  paired .of729_67 0 (by decide) ⟨40389879521925431,76948221758275584⟩
      .of243_22 0 (by decide) false 72 (by decide +kernel),
  paired .of729_256 17 (by decide) ⟨7978247806800084,15199648742375424⟩
      .of243_0 12 (by decide) true 76 (by decide +kernel),
  joint .b41472_23140Path 0 (by decide) ⟨25439807956161865224754,48466299163780426235904⟩ false 50 (by decide +kernel),
  lifted ⟨11154398896350941846561,21250649172913403461632⟩ .of729_719 18 (by decide) true 81 (by decide +kernel)]

private theorem c177147r92983Ok : Holds B 92983 177147 :=
  leaf (k:=32) (rs:=c177147r92983) good (by decide) (by decide +kernel)

private def c177147r152032 : List Token := [
  joint .b41472_33508Path 0 (by decide) ⟨1195242200803272915294130738,1392682544196052809261514752⟩ false 87 (by decide +kernel),
  joint .b41472_28338Path 0 (by decide) ⟨283636576948432928140518706,330490095937149250635300864⟩ true 77 (by decide +kernel),
  paired .of729_220 0 (by decide) ⟨120220852724046888636,140079962809731907584⟩
      .of81_64 0 (by decide) false 79 (by decide +kernel),
  joint .b124416_37554Path 0 (by decide) ⟨403849735537905477812171314,470561093629261335377215488⟩ true 68 (by decide +kernel),
  paired .of729_600 0 (by decide) ⟨12679543060739320289,14774058577588912128⟩
      .of81_73 0 (by decide) true 73 (by decide +kernel)]

private theorem c177147r152032Ok : Holds B 152032 177147 :=
  leaf (k:=32) (rs:=c177147r152032) good (by decide) (by decide +kernel)

private def c177147r22999 : List Token := [
  joint .b41472_28338Path 0 (by decide) ⟨90409556527765373090096434,696341272098026404630757376⟩ false 86 (by decide +kernel),
  paired .of729_600 0 (by decide) ⟨1918191751137520097,14774058577588912128⟩
      .of81_73 0 (by decide) true 73 (by decide +kernel)]

private theorem c177147r22999Ok : Holds B 22999 177147 :=
  leaf (k:=32) (rs:=c177147r22999) good (by decide) (by decide +kernel)

private def c177147r141097 : List Token := [
  joint .b13824_11442Path 10 (by decide) ⟨62467125741613245017788210,78426848938210222562869248⟩ true 67 (by decide +kernel),
  joint .b13824_11442Path 11 (by decide) ⟨20822375247204415005930034,26142282979403407520956416⟩ false 67 (by decide +kernel),
  joint .b13824_11442Path 12 (by decide) ⟨1735197937267034583827506,2178523581616950626746368⟩ true 65 (by decide +kernel),
  paired .of729_76 0 (by decide) ⟨235085835460994710732,295147905179352825856⟩
      .of81_64 0 (by decide) false 87 (by decide +kernel),
  paired .of729_76 0 (by decide) ⟨88157188297873016524,110680464442257309696⟩
      .of81_64 0 (by decide) true 84 (by decide +kernel),
  paired .of729_76 0 (by decide) ⟨258273012591424852,324259173170675712⟩
      .of81_28 0 (by decide) false 74 (by decide +kernel),
  paired .of729_76 15 (by decide) ⟨258273012591424852,324259173170675712⟩
      .of81_28 0 (by decide) true 76 (by decide +kernel)]

private theorem c177147r141097Ok : Holds B 141097 177147 :=
  leaf (k:=32) (rs:=c177147r141097) good (by decide) (by decide +kernel)

private def c177147r42682 : List Token := [
  joint .b41472_28338Path 4 (by decide) ⟨10486300561443852444158770,43521329506126650289422336⟩ false 82 (by decide +kernel),
  joint .b41472_37042Path 0 (by decide) ⟨167780808983101637947281202,696341272098026404630757376⟩ false 86 (by decide +kernel)]

private theorem c177147r42682Ok : Holds B 42682 177147 :=
  leaf (k:=32) (rs:=c177147r42682) good (by decide) (by decide +kernel)

private def c177147r101731 : List Token := [
  joint .b41472_22194Path 0 (by decide) ⟨71172641325317752078075954,123933785976430968988237824⟩ false 74 (by decide +kernel),
  joint .b41472_29874Path 4 (by decide) ⟨960830657891789653055137330,1673106110681818081341210624⟩ true 73 (by decide +kernel),
  joint .b41472_29874Path 3 (by decide) ⟨337411040357061935777935666,587537948332709778907201536⟩ false 81 (by decide +kernel),
  joint .b41472_29874Path 0 (by decide) ⟨399894566349110442403479346,696341272098026404630757376⟩ true 86 (by decide +kernel),
  joint .b41472_100Path 0 (by decide) ⟨164751484549346650114354,286883763834330946732032⟩ true 70 (by decide +kernel)]

private theorem c177147r101731Ok : Holds B 101731 177147 :=
  leaf (k:=32) (rs:=c177147r101731) good (by decide) (by decide +kernel)

private def c177147r160780 : List Token := [
  paired .of729_76 0 (by decide) ⟨33485005893448683604,36893488147419103232⟩
      .of81_28 0 (by decide) true 84 (by decide +kernel),
  joint .b41472_12772Path 0 (by decide) ⟨1012355129857152674886881842,1115404073787878720894140416⟩ false 74 (by decide +kernel),
  paired .of729_220 0 (by decide) ⟨40227378601120021948,44322175732766736384⟩
      .of81_64 0 (by decide) false 71 (by decide +kernel),
  joint .b41472_22194Path 0 (by decide) ⟨3703173771768276818462770,4080124641199373464633344⟩ false 77 (by decide +kernel),
  joint .b13824_11442Path 12 (by decide) ⟨14812695087073107002885170,16320498564797493858533376⟩ false 79 (by decide +kernel),
  joint .b41472_22194Path 0 (by decide) ⟨237003121393169711937751090,261127977036759901736534016⟩ true 83 (by decide +kernel),
  paired .of729_220 0 (by decide) ⟨1177207238441555260,1297036692682702848⟩
      .of81_64 0 (by decide) true 77 (by decide +kernel)]

private theorem c177147r160780Ok : Holds B 160780 177147 :=
  leaf (k:=32) (rs:=c177147r160780) good (by decide) (by decide +kernel)

private def c177147r60907 : List Token := [
  paired .of729_90 0 (by decide) ⟨792810842569859298,2305843009213693952⟩
      .of243_147 0 (by decide) false 83 (by decide +kernel),
  joint .b124416_6322Path 4 (by decide) ⟨460726746469375359741297202,1339996239280201224570273792⟩ false 60 (by decide +kernel),
  paired .of729_76 0 (by decide) ⟨76109840886706492756,221360928884514619392⟩
      .of81_28 0 (by decide) false 85 (by decide +kernel),
  joint .b124416_60594Path 0 (by decide) ⟨1052142440417830548043570,3060093480899530098475008⟩ false 75 (by decide +kernel),
  joint .b41472_33508Path 0 (by decide) ⟨89782821582321540133589554,261127977036759901736534016⟩ true 83 (by decide +kernel),
  joint .b13824_11442Path 12 (by decide) ⟨359131286329286155797890098,1044511908147039606946136064⟩ false 85 (by decide +kernel),
  joint .b41472_17586Path 8 (by decide) ⟨25251418570027932821228338,73442243541588722363400192⟩ true 78 (by decide +kernel)]

private theorem c177147r60907Ok : Holds B 60907 177147 :=
  leaf (k:=32) (rs:=c177147r60907) good (by decide) (by decide +kernel)

private def c177147r8419 : List Token := [
  joint .b4608_2738Path 2 (by decide) ⟨12411569126985273970456114,261127977036759901736534016⟩ false 83 (by decide +kernel),
  paired .of729_131 5 (by decide) ⟨1444896814295238,30399297484750848⟩
      .of81_28 1 (by decide) true 79 (by decide +kernel),
  paired .of729_131 0 (by decide) ⟨1444896814295238,30399297484750848⟩
      .of81_28 1 (by decide) true 81 (by decide +kernel),
  paired .of729_548 0 (by decide) ⟨328794297297405540,6917529027641081856⟩
      .of729_2 7 (by decide) true 80 (by decide +kernel)]

private theorem c177147r8419Ok : Holds B 8419 177147 :=
  leaf (k:=32) (rs:=c177147r8419) good (by decide) (by decide +kernel)

private def c177147r126517 : List Token := [
  paired .of729_76 0 (by decide) ⟨3293653543816528941,4611686018427387904⟩
      .of243_157 1 (by decide) true 81 (by decide +kernel),
  joint .b41472_41138Path 3 (by decide) ⟨236035122801106904559627058,330490095937149250635300864⟩ false 77 (by decide +kernel),
  paired .of729_220 0 (by decide) ⟨3126397699794595830,4377498837804122112⟩
      .of243_88 17 (by decide) false 74 (by decide +kernel),
  paired .of729_76 0 (by decide) ⟨14821440947174380236,20752587082923245568⟩
      .of81_64 0 (by decide) false 80 (by decide +kernel),
  joint .b41472_37042Path 0 (by decide) ⟨497325032403978333537423154,696341272098026404630757376⟩ false 86 (by decide +kernel),
  joint .b41472_37042Path 0 (by decide) ⟨99577317431716975289290546,139425509223484840111767552⟩ true 71 (by decide +kernel),
  joint .b41472_18610Path 0 (by decide) ⟨139872665363618906299058482,195845982777569926302400512⟩ false 81 (by decide +kernel),
  joint .b41472_37042Path 0 (by decide) ⟨248662516201989166752583474,348170636049013202315378688⟩ false 85 (by decide +kernel)]

private theorem c177147r126517Ok : Holds B 126517 177147 :=
  leaf (k:=32) (rs:=c177147r126517) good (by decide) (by decide +kernel)

private def c177147r28102 : List Token := [
  lifted ⟨1685619661366226164769,10625324586456701730816⟩ .of729_719 18 (by decide) false 80 (by decide +kernel),
  joint .b41472_22194Path 0 (by decide) ⟨93208024794906841770494002,587537948332709778907201536⟩ true 81 (by decide +kernel),
  paired .of729_220 0 (by decide) ⟨22222524832464895676,140079962809731907584⟩
      .of81_64 0 (by decide) false 79 (by decide +kernel),
  joint .b124416_37554Path 0 (by decide) ⟨74650616538010716437164594,470561093629261335377215488⟩ true 68 (by decide +kernel),
  paired .of729_600 0 (by decide) ⟨2343781915924031969,14774058577588912128⟩
      .of81_73 0 (by decide) true 73 (by decide +kernel)]

private theorem c177147r28102Ok : Holds B 28102 177147 :=
  leaf (k:=32) (rs:=c177147r28102) good (by decide) (by decide +kernel)

private def c177147r146200 : List Token := [
  paired .of729_76 0 (by decide) ⟨3806063101419572044,4611686018427387904⟩
      .of81_64 0 (by decide) false 81 (by decide +kernel),
  joint .b41472_22194Path 0 (by decide) ⟨3788281174609739804444722,4590140221349295147712512⟩ false 74 (by decide +kernel),
  joint .b41472_28338Path 0 (by decide) ⟨969799980700093388840068402,1175075896665419557814403072⟩ false 82 (by decide +kernel),
  joint .b41472_100Path 0 (by decide) ⟨1454699971050140083246483762,1762613844998129336721604608⟩ false 81 (by decide +kernel),
  joint .b41472_37042Path 0 (by decide) ⟨184318353489603399272091442,223332706546700204095045632⟩ false 59 (by decide +kernel),
  paired .of729_220 0 (by decide) ⟨115609166705619500732,140079962809731907584⟩
      .of81_64 0 (by decide) false 79 (by decide +kernel),
  joint .b124416_37554Path 0 (by decide) ⟨388358012290851606688641586,470561093629261335377215488⟩ true 68 (by decide +kernel),
  paired .of729_600 0 (by decide) ⟨12193154300983306721,14774058577588912128⟩
      .of81_73 0 (by decide) true 73 (by decide +kernel)]

private theorem c177147r146200Ok : Holds B 146200 177147 :=
  leaf (k:=32) (rs:=c177147r146200) good (by decide) (by decide +kernel)

private def c177147r93712 : List Token := [
  joint .b13824_11442Path 10 (by decide) ⟨41488750511227794538008370,78426848938210222562869248⟩ true 67 (by decide +kernel),
  joint .b13824_11442Path 11 (by decide) ⟨13829583503742598179336754,26142282979403407520956416⟩ false 67 (by decide +kernel),
  joint .b13824_11442Path 12 (by decide) ⟨1152465291978549848278066,2178523581616950626746368⟩ true 65 (by decide +kernel),
  joint .b4608_1202Path 2 (by decide) ⟨233111004244155071042756914,440653461249532334180401152⟩ false 79 (by decide +kernel),
  joint .b41472_12772Path 0 (by decide) ⟨69069927183453354518680114,130563988518379950868267008⟩ false 82 (by decide +kernel),
  joint .b4608_1202Path 21 (by decide) ⟨276279708733813411965711154,522255954073519803473068032⟩ false 84 (by decide +kernel),
  joint .b4608_1202Path 3 (by decide) ⟨138139854366906705982855474,261127977036759901736534016⟩ false 83 (by decide +kernel)]

private theorem c177147r93712Ok : Holds B 93712 177147 :=
  leaf (k:=32) (rs:=c177147r93712) good (by decide) (by decide +kernel)

private def c177147r152761 : List Token := [
  joint .b13824_11442Path 10 (by decide) ⟨67631033490631202058964786,78426848938210222562869248⟩ true 67 (by decide +kernel),
  joint .b13824_11442Path 11 (by decide) ⟨22543677830210400686322226,26142282979403407520956416⟩ false 67 (by decide +kernel),
  joint .b13824_11442Path 12 (by decide) ⟨1878639819184200057193522,2178523581616950626746368⟩ true 65 (by decide +kernel),
  paired .of729_170 0 (by decide) ⟨471864505766993406,547187354725515264⟩
      .of729_269 0 (by decide) true 71 (by decide +kernel),
  paired .of729_90 0 (by decide) ⟨1988433143643626538,2305843009213693952⟩
      .of729_491 12 (by decide) true 83 (by decide +kernel),
  joint .b41472_12772Path 0 (by decide) ⟨112591256689580004808102450,130563988518379950868267008⟩ false 82 (by decide +kernel),
  joint .b4608_1202Path 21 (by decide) ⟨450365026758320013123400498,522255954073519803473068032⟩ false 84 (by decide +kernel),
  joint .b4608_1202Path 3 (by decide) ⟨225182513379160006561700146,261127977036759901736534016⟩ false 83 (by decide +kernel)]

private theorem c177147r152761Ok : Holds B 152761 177147 :=
  leaf (k:=32) (rs:=c177147r152761) good (by decide) (by decide +kernel)

private def c177147r10606 : List Token := [
  joint .b13824_11442Path 10 (by decide) ⟨4695907799474850619625266,78426848938210222562869248⟩ true 67 (by decide +kernel),
  joint .b13824_11442Path 11 (by decide) ⟨1565302599824950206542386,26142282979403407520956416⟩ false 67 (by decide +kernel),
  joint .b13824_11442Path 12 (by decide) ⟨130441883318745850545202,2178523581616950626746368⟩ true 65 (by decide +kernel),
  joint .b41472_22194Path 0 (by decide) ⟨20847161750165714146297906,348170636049013202315378688⟩ false 85 (by decide +kernel),
  paired .of729_76 15 (by decide) ⟨1656783560924984148,27670116110564327424⟩
      .of81_28 0 (by decide) true 84 (by decide +kernel),
  joint .b41472_28338Path 0 (by decide) ⟨59365550452620334477174066,991470287811447751905902592⟩ true 77 (by decide +kernel),
  joint .b41472_28338Path 0 (by decide) ⟨31270742625248571238737202,522255954073519803473068032⟩ false 84 (by decide +kernel),
  paired .of729_76 0 (by decide) ⟨1769231273311982924,29548117155177824256⟩
      .of81_64 0 (by decide) false 71 (by decide +kernel),
  paired .of729_76 15 (by decide) ⟨1769231273311982924,29548117155177824256⟩
      .of81_64 0 (by decide) true 73 (by decide +kernel),
  joint .b41472_12772Path 0 (by decide) ⟨31270742625248577237848626,522255954073519803473068032⟩ true 84 (by decide +kernel)]

private theorem c177147r10606Ok : Holds B 10606 177147 :=
  leaf (k:=32) (rs:=c177147r10606) good (by decide) (by decide +kernel)

private def c177147r128704 : List Token := [
  joint .b41472_12772Path 0 (by decide) ⟨189720689337130886338744882,261127977036759901736534016⟩ true 83 (by decide +kernel),
  paired .of729_548 0 (by decide) ⟨107218814051384190556,147573952589676412928⟩
      .of243_189 25 (by decide) false 86 (by decide +kernel),
  paired .of729_76 0 (by decide) ⟨21467976043430532428,29548117155177824256⟩
      .of81_64 0 (by decide) false 71 (by decide +kernel),
  paired .of729_76 15 (by decide) ⟨21467976043430532428,29548117155177824256⟩
      .of81_64 0 (by decide) true 73 (by decide +kernel),
  joint .b41472_12772Path 0 (by decide) ⟨379441378674261779553227314,522255954073519803473068032⟩ true 84 (by decide +kernel)]

private theorem c177147r128704Ok : Holds B 128704 177147 :=
  leaf (k:=32) (rs:=c177147r128704) good (by decide) (by decide +kernel)

private def c177147r49972 : List Token := [
  joint .b41472_40420Path 0 (by decide) ⟨139846140538693249899054898,495735143905723875952951296⟩ false 76 (by decide +kernel),
  joint .b41472_37042Path 0 (by decide) ⟨392873656822007922852876082,1392682544196052809261514752⟩ false 87 (by decide +kernel)]

private theorem c177147r49972Ok : Holds B 49972 177147 :=
  leaf (k:=32) (rs:=c177147r49972) good (by decide) (by decide +kernel)

private def c177147r109021 : List Token := [
  joint .b41472_22194Path 0 (by decide) ⟨80353234833189893249828914,130563988518379950868267008⟩ true 82 (by decide +kernel),
  joint .b41472_23140Path 0 (by decide) ⟨135596083781007944845136434,220326730624766167090200576⟩ false 78 (by decide +kernel),
  paired .of729_76 0 (by decide) ⟨181643416416173622988,295147905179352825856⟩
      .of81_64 0 (by decide) true 87 (by decide +kernel),
  paired .of729_76 0 (by decide) ⟨18184851915077440844,29548117155177824256⟩
      .of81_64 0 (by decide) false 71 (by decide +kernel),
  paired .of729_76 15 (by decide) ⟨18184851915077440844,29548117155177824256⟩
      .of81_64 0 (by decide) true 73 (by decide +kernel),
  paired .of729_76 0 (by decide) ⟨229892448901719745996,373546567492618420224⟩
      .of81_64 0 (by decide) false 81 (by decide +kernel),
  joint .b41472_17586Path 8 (by decide) ⟨915273565521803644982528818,1487205431717171627858853888⟩ true 76 (by decide +kernel)]

private theorem c177147r109021Ok : Holds B 109021 177147 :=
  leaf (k:=32) (rs:=c177147r109021) good (by decide) (by decide +kernel)

private def c177147r168070 : List Token := [
  joint .b41472_22194Path 0 (by decide) ⟨123874564339316543539251250,130563988518379950868267008⟩ true 82 (by decide +kernel),
  paired .of729_76 0 (by decide) ⟨280026051475957898324,295147905179352825856⟩
      .of81_28 0 (by decide) false 87 (by decide +kernel),
  joint .b41472_12772Path 0 (by decide) ⟨61937282169658271758848562,65281994259189975434133504⟩ false 81 (by decide +kernel)]

private theorem c177147r168070Ok : Holds B 168070 177147 :=
  leaf (k:=32) (rs:=c177147r168070) good (by decide) (by decide +kernel)

private def c531441r149062 : List Token := [
  paired .of729_76 15 (by decide) ⟨10348186242490317652,36893488147419103232⟩
      .of81_28 0 (by decide) false 86 (by decide +kernel),
  joint .b41472_31204Path 0 (by decide) ⟨27466238710307741039479090,97922991388784963151200256⟩ false 80 (by decide +kernel),
  joint .b124416_60594Path 0 (by decide) ⟨34761958367733234755204914,123933785976430968988237824⟩ false 74 (by decide +kernel),
  paired .of729_90 0 (by decide) ⟨5174093121245158826,18446744073709551616⟩
      .of729_491 12 (by decide) true 86 (by decide +kernel),
  joint .b41472_23218Path 9 (by decide) ⟨292973212909949237534340658,1044511908147039606946136064⟩ true 85 (by decide +kernel),
  paired .of729_600 0 (by decide) ⟨12431845081233943009,44322175732766736384⟩
      .of81_73 0 (by decide) true 73 (by decide +kernel)]

private theorem c531441r149062Ok : Holds B 149062 531441 :=
  leaf (k:=32) (rs:=c531441r149062) good (by decide) (by decide +kernel)

private def c531441r326209 : List Token := [
  joint .b41472_31204Path 3 (by decide) ⟨160285962239740610048613682,261127977036759901736534016⟩ true 83 (by decide +kernel),
  joint .b41472_31204Path 0 (by decide) ⟨6678581759989192085358898,10880332376531662572355584⟩ true 80 (by decide +kernel),
  joint .b41472_12772Path 0 (by decide) ⟨1442573660157665488078148146,2350151793330839115628806144⟩ true 83 (by decide +kernel),
  paired .of729_170 0 (by decide) ⟨530765991210078562,864691128455135232⟩
      .of243_27 0 (by decide) false 78 (by decide +kernel)]

private theorem c531441r326209Ok : Holds B 326209 531441 :=
  leaf (k:=32) (rs:=c531441r326209) good (by decide) (by decide +kernel)

private def c531441r503356 : List Token := [
  joint .b4608_1202Path 2 (by decide) ⟨1056460341168184926915076402,1115404073787878720894140416⟩ false 74 (by decide +kernel),
  joint .b41472_12772Path 0 (by decide) ⟨1483971727511963463926452786,1566767862220559410419204096⟩ false 84 (by decide +kernel),
  joint .b4608_1202Path 2 (by decide) ⟨6521360130667808190964018,6885210332023942721568768⟩ true 73 (by decide +kernel),
  joint .b41472_12772Path 0 (by decide) ⟨2225957591267945193287750194,2350151793330839115628806144⟩ true 83 (by decide +kernel),
  paired .of729_170 0 (by decide) ⟨818996367361790306,864691128455135232⟩
      .of243_27 0 (by decide) false 78 (by decide +kernel)]

private theorem c531441r503356Ok : Holds B 503356 531441 :=
  leaf (k:=32) (rs:=c531441r503356) good (by decide) (by decide +kernel)

private def c531441r82048 : List Token := [
  joint .b124416_32946Path 3 (by decide) ⟨107507771297924724811339570,696341272098026404630757376⟩ false 86 (by decide +kernel),
  joint .b124416_32946Path 2 (by decide) ⟨53753885648962362405669682,348170636049013202315378688⟩ false 85 (by decide +kernel),
  joint .b41472_22194Path 0 (by decide) ⟨28701110330634933247281202,185900678964646453482356736⟩ false 73 (by decide +kernel),
  joint .b41472_12772Path 0 (by decide) ⟨483784970840661261703483954,3133535724441118820838408192⟩ true 85 (by decide +kernel),
  paired .of729_600 0 (by decide) ⟨6842877943667157473,44322175732766736384⟩
      .of81_73 0 (by decide) true 73 (by decide +kernel)]

private theorem c531441r82048Ok : Holds B 82048 531441 :=
  leaf (k:=32) (rs:=c531441r82048) good (by decide) (by decide +kernel)

private def c531441r259195 : List Token := [
  joint .b41472_2404Path 0 (by decide) ⟨1450688053101606684970488370,2974410863434343255717707776⟩ false 77 (by decide +kernel),
  joint .b41472_28338Path 0 (by decide) ⟨241781342183601114160129330,495735143905723875952951296⟩ true 76 (by decide +kernel),
  joint .b41472_12772Path 0 (by decide) ⟨1358486114655734106447188530,2785365088392105618523029504⟩ true 88 (by decide +kernel),
  joint .b41472_100Path 0 (by decide) ⟨419759274624307491653938,860651291502992840196096⟩ true 70 (by decide +kernel)]

private theorem c531441r259195Ok : Holds B 259195 531441 :=
  leaf (k:=32) (rs:=c531441r259195) good (by decide) (by decide +kernel)

private def c531441r436342 : List Token := [
  joint .b41472_40420Path 0 (by decide) ⟨1221079170456527218026891058,1487205431717171627858853888⟩ false 76 (by decide +kernel),
  joint .b41472_21682Path 10 (by decide) ⟨2572808787134740475855278642,3133535724441118820838408192⟩ false 85 (by decide +kernel),
  paired .of729_220 0 (by decide) ⟨60583250896659673898,73786976294838206464⟩
      .of243_206 0 (by decide) true 86 (by decide +kernel),
  paired .of729_220 0 (by decide) ⟨10782517066324439030,13132496513412366336⟩
      .of243_88 17 (by decide) false 74 (by decide +kernel),
  paired .of729_212 0 (by decide) ⟨9097748774711245431,11080543933191684096⟩
      .of243_189 24 (by decide) true 70 (by decide +kernel),
  lifted ⟨8280973106937169175701,10085757322300697346048⟩ .of243_104 12 (by decide) true 72 (by decide +kernel),
  joint .b41472_12772Path 0 (by decide) ⟨2442158340913054435970421298,2974410863434343255717707776⟩ false 77 (by decide +kernel),
  joint .b41472_12772Path 0 (by decide) ⟨2572808787134740475595756082,3133535724441118820838408192⟩ true 85 (by decide +kernel),
  paired .of729_600 0 (by decide) ⟨36390995098844981729,44322175732766736384⟩
      .of81_73 0 (by decide) true 73 (by decide +kernel)]

private theorem c531441r436342Ok : Holds B 436342 531441 :=
  leaf (k:=32) (rs:=c531441r436342) good (by decide) (by decide +kernel)

private def c531441r1858 : List Token := [
  direct ⟨31129325362,19327352832⟩ (fun t => .gate0 t) ⟨504093878443637,144115188075855872⟩ false 88,
  joint .b41472_22194Path 0 (by decide) ⟨4871400124565761225263154,1392682544196052809261514752⟩ true 87 (by decide +kernel),
  joint .b41472_23140Path 0 (by decide) ⟨14614200373697283562967602,4178047632588158427784544256⟩ true 87 (by decide +kernel),
  paired .of729_90 0 (by decide) ⟨387144098644714612,110680464442257309696⟩
      .of243_23 0 (by decide) false 87 (by decide +kernel)]

private theorem c531441r1858Ok : Holds B 1858 531441 :=
  leaf (k:=32) (rs:=c531441r1858) good (by decide) (by decide +kernel)

private def c531441r179005 : List Token := [
  joint .b13824_11442Path 10 (by decide) ⟨79249825925921605401612082,235280546814630667688607744⟩ true 67 (by decide +kernel),
  joint .b13824_11442Path 11 (by decide) ⟨26416608641973868467204658,78426848938210222562869248⟩ false 67 (by decide +kernel),
  joint .b13824_11442Path 12 (by decide) ⟨2201384053497822372267058,6535570744850851880239104⟩ true 65 (by decide +kernel),
  joint .b41472_37042Path 0 (by decide) ⟨117274728714145841282273074,348170636049013202315378688⟩ false 85 (by decide +kernel),
  joint .b41472_40420Path 0 (by decide) ⟨791604418820484424797407026,2350151793330839115628806144⟩ false 83 (by decide +kernel),
  joint .b41472_40420Path 1 (by decide) ⟨1502811513854513400201327154,4461616295151514883576561664⟩ false 76 (by decide +kernel),
  joint .b41472_100Path 0 (by decide) ⟨938197829713166725685856562,2785365088392105618523029504⟩ true 88 (by decide +kernel),
  joint .b41472_2404Path 0 (by decide) ⟨938197829713166725754425906,2785365088392105618523029504⟩ true 88 (by decide +kernel)]

private theorem c531441r179005Ok : Holds B 179005 531441 :=
  leaf (k:=32) (rs:=c531441r179005) good (by decide) (by decide +kernel)

private def c531441r356152 : List Token := [
  joint .b41472_28338Path 0 (by decide) ⟨1049992233287176088744191282,1566767862220559410419204096⟩ false 84 (by decide +kernel),
  joint .b41472_22194Path 0 (by decide) ⟨787494174965382066561222706,1175075896665419557814403072⟩ true 82 (by decide +kernel),
  joint .b41472_15538Path 9 (by decide) ⟨2099984466574352177640884530,3133535724441118820838408192⟩ false 85 (by decide +kernel),
  joint .b41472_15538Path 16 (by decide) ⟨233331607397150241960098098,348170636049013202315378688⟩ false 85 (by decide +kernel),
  paired .of729_90 0 (by decide) ⟨193161771858028438,288230376151711744⟩
      .of81_28 0 (by decide) false 80 (by decide +kernel),
  joint .b41472_37042Path 0 (by decide) ⟨7291612731160945029795634,10880332376531662572355584⟩ true 80 (by decide +kernel),
  joint .b13824_11442Path 12 (by decide) ⟨2099984466574352167374783538,3133535724441118820838408192⟩ false 85 (by decide +kernel),
  joint .b41472_17586Path 8 (by decide) ⟨147655157806009136760228658,220326730624766167090200576⟩ true 78 (by decide +kernel)]

private theorem c531441r356152Ok : Holds B 356152 531441 :=
  leaf (k:=32) (rs:=c531441r356152) good (by decide) (by decide +kernel)

private def c531441r119956 : List Token := [
  paired .of729_600 0 (by decide) ⟨8327600954530261097,36893488147419103232⟩
      .of81_28 0 (by decide) false 87 (by decide +kernel),
  joint .b41472_22194Path 0 (by decide) ⟨628712819891821660409563186,2785365088392105618523029504⟩ false 88 (by decide +kernel),
  joint .b41472_33508Path 0 (by decide) ⟨628712819891821665451807282,2785365088392105618523029504⟩ false 88 (by decide +kernel),
  paired .of729_170 0 (by decide) ⟨20585195230619846,91197892454252544⟩
      .of81_28 0 (by decide) false 70 (by decide +kernel)]

private theorem c531441r119956Ok : Holds B 119956 531441 :=
  leaf (k:=32) (rs:=c531441r119956) good (by decide) (by decide +kernel)

private def c531441r297103 : List Token := [
  joint .b41472_33508Path 0 (by decide) ⟨2335751774033785299703468594,4178047632588158427784544256⟩ false 87 (by decide +kernel),
  lifted ⟨31680660997637061899413,56668397794435742564352⟩ .of243_104 12 (by decide) true 84 (by decide +kernel),
  joint .b41472_22194Path 0 (by decide) ⟨7698400622425806041385010,13770420664047885443137536⟩ false 74 (by decide +kernel),
  joint .b41472_31204Path 0 (by decide) ⟨12165373823092631759374642,21760664753063325144711168⟩ true 81 (by decide +kernel),
  joint .b41472_22194Path 0 (by decide) ⟨194645981169482107986249778,348170636049013202315378688⟩ true 85 (by decide +kernel),
  joint .b13824_11442Path 12 (by decide) ⟨1751813830525338965059404850,3133535724441118820838408192⟩ false 85 (by decide +kernel),
  joint .b41472_17586Path 8 (by decide) ⟨123174409958812895972428594,220326730624766167090200576⟩ true 78 (by decide +kernel)]

private theorem c531441r297103Ok : Holds B 297103 531441 :=
  leaf (k:=32) (rs:=c531441r297103) good (by decide) (by decide +kernel)

private def c531441r474250 : List Token := [
  joint .b41472_37042Path 0 (by decide) ⟨155351429926243254517616434,174085318024506601157689344⟩ true 84 (by decide +kernel),
  paired .of729_220 0 (by decide) ⟨4115407464934541244,4611686018427387904⟩
      .of81_64 0 (by decide) true 82 (by decide +kernel),
  joint .b41472_23140Path 0 (by decide) ⟨129752048543228379304498,145398897491341278707712⟩ false 50 (by decide +kernel),
  joint .b41472_22194Path 0 (by decide) ⟨196616653500401619621251122,220326730624766167090200576⟩ false 78 (by decide +kernel),
  paired .of729_90 0 (by decide) ⟨125005501747386690538,140079962809731907584⟩
      .of729_491 12 (by decide) true 81 (by decide +kernel)]

private theorem c531441r474250Ok : Holds B 474250 531441 :=
  leaf (k:=32) (rs:=c531441r474250) good (by decide) (by decide +kernel)

private def c531441r67468 : List Token := [
  joint .b41472_12772Path 0 (by decide) ⟨88403758345989844045173298,696341272098026404630757376⟩ false 86 (by decide +kernel),
  paired .of729_220 0 (by decide) ⟨28102797936118394230,221360928884514619392⟩
      .of243_22 0 (by decide) true 86 (by decide +kernel),
  joint .b41472_22194Path 0 (by decide) ⟨223772013313286792638761010,1762613844998129336721604608⟩ true 81 (by decide +kernel),
  paired .of729_220 0 (by decide) ⟨53351405456849764028,420239888429195722752⟩
      .of81_64 0 (by decide) false 79 (by decide +kernel),
  joint .b124416_37554Path 0 (by decide) ⟨179219748455624346520990258,1411683280887784006131646464⟩ true 68 (by decide +kernel),
  paired .of729_600 0 (by decide) ⟨5626906044277123553,44322175732766736384⟩
      .of81_73 0 (by decide) true 73 (by decide +kernel)]

private theorem c531441r67468Ok : Holds B 67468 531441 :=
  leaf (k:=32) (rs:=c531441r67468) good (by decide) (by decide +kernel)

private def c531441r244615 : List Token := [
  joint .b41472_23140Path 0 (by decide) ⟨1282070062847994583151579698,2785365088392105618523029504⟩ false 88 (by decide +kernel),
  paired .of729_87 0 (by decide) ⟨2122703629811595848,4611686018427387904⟩
      .of729_155 10 (by decide) true 87 (by decide +kernel),
  joint .b41472_33508Path 0 (by decide) ⟨1282070062847994583453569586,2785365088392105618523029504⟩ true 88 (by decide +kernel),
  joint .b41472_23140Path 0 (by decide) ⟨320517515711998648709321266,696341272098026404630757376⟩ false 86 (by decide +kernel),
  paired .of729_90 0 (by decide) ⟨50944887115478300842,110680464442257309696⟩
      .of27_13 23 (by decide) false 87 (by decide +kernel)]

private theorem c531441r244615Ok : Holds B 244615 531441 :=
  leaf (k:=32) (rs:=c531441r244615) good (by decide) (by decide +kernel)

private def c531441r87151 : List Token := [
  joint .b41472_22194Path 0 (by decide) ⟨28548543957775483289077810,174085318024506601157689344⟩ true 84 (by decide +kernel),
  paired .of729_220 0 (by decide) ⟨2153620180282568694,13132496513412366336⟩
      .of243_88 17 (by decide) false 74 (by decide +kernel),
  paired .of729_76 0 (by decide) ⟨10209754928746992332,62257761248769736704⟩
      .of81_64 0 (by decide) false 80 (by decide +kernel),
  joint .b41472_22194Path 0 (by decide) ⟨289054007572476768072894514,1762613844998129336721604608⟩ true 81 (by decide +kernel),
  joint .b41472_28338Path 0 (by decide) ⟨162592879259518182023062834,991470287811447751905902592⟩ false 77 (by decide +kernel),
  paired .of729_76 0 (by decide) ⟨96803602287378890188,590295810358705651712⟩
      .of81_64 0 (by decide) true 88 (by decide +kernel)]

private theorem c531441r87151Ok : Holds B 87151 531441 :=
  leaf (k:=32) (rs:=c531441r87151) good (by decide) (by decide +kernel)

private def c531441r264298 : List Token := [
  joint .b41472_22194Path 0 (by decide) ⟨129865474948916525582649394,261127977036759901736534016⟩ true 83 (by decide +kernel),
  joint .b41472_40420Path 0 (by decide) ⟨1038923799591332204803934002,2089023816294079213892272128⟩ true 86 (by decide +kernel),
  joint .b13824_4274Path 1 (by decide) ⟨876591955905186548039922226,1762613844998129336721604608⟩ true 81 (by decide +kernel),
  joint .b13824_4274Path 8 (by decide) ⟨173153966598555367514058802,348170636049013202315378688⟩ true 85 (by decide +kernel),
  joint .b41472_37042Path 0 (by decide) ⟨32466368737229131096510258,65281994259189975434133504⟩ true 81 (by decide +kernel),
  joint .b41472_12772Path 0 (by decide) ⟨1558385699386998296968729138,3133535724441118820838408192⟩ false 85 (by decide +kernel)]

private theorem c531441r264298Ok : Holds B 264298 531441 :=
  leaf (k:=32) (rs:=c531441r264298) good (by decide) (by decide +kernel)

private def c531441r441445 : List Token := [
  joint .b41472_22194Path 0 (by decide) ⟨578421690563119536261957682,696341272098026404630757376⟩ true 86 (by decide +kernel),
  paired .of729_220 0 (by decide) ⟨10908617855890812918,13132496513412366336⟩
      .of243_88 17 (by decide) false 74 (by decide +kernel),
  paired .of729_76 0 (by decide) ⟨51714929094593483468,62257761248769736704⟩
      .of81_64 0 (by decide) false 80 (by decide +kernel),
  joint .b41472_22194Path 0 (by decide) ⟨1464129904237896325887297586,1762613844998129336721604608⟩ true 81 (by decide +kernel),
  paired .of729_220 0 (by decide) ⟨349075771388506013372,420239888429195722752⟩
      .of81_64 0 (by decide) false 79 (by decide +kernel),
  paired .of729_76 0 (by decide) ⟨45968825861860874188,55340232221128654848⟩
      .of81_64 0 (by decide) true 83 (by decide +kernel),
  paired .of729_600 0 (by decide) ⟨36816585263631493601,44322175732766736384⟩
      .of81_73 0 (by decide) true 73 (by decide +kernel)]

private theorem c531441r441445Ok : Holds B 441445 531441 :=
  leaf (k:=32) (rs:=c531441r441445) good (by decide) (by decide +kernel)

private def c531441r34663 : List Token := [
  joint .b41472_22194Path 0 (by decide) ⟨86226517160977625679792178,1321960383748597002541203456⟩ false 79 (by decide +kernel),
  paired .of729_90 0 (by decide) ⟨225602235417248618,3458764513820540928⟩
      .of2187_888 0 (by decide) true 82 (by decide +kernel),
  joint .b124416_106674Path 4 (by decide) ⟨8516199225775568077398322,130563988518379950868267008⟩ false 82 (by decide +kernel),
  joint .b41472_37042Path 0 (by decide) ⟨181678916816545452001578802,2785365088392105618523029504⟩ false 88 (by decide +kernel),
  joint .b4608_1202Path 21 (by decide) ⟨102194390709306810808021810,1566767862220559410419204096⟩ false 84 (by decide +kernel),
  joint .b4608_1202Path 3 (by decide) ⟨51097195354653405404010802,783383931110279705209602048⟩ false 83 (by decide +kernel)]

private theorem c531441r34663Ok : Holds B 34663 531441 :=
  leaf (k:=32) (rs:=c531441r34663) good (by decide) (by decide +kernel)

private def c531441r211810 : List Token := [
  joint .b41472_22194Path 0 (by decide) ⟨526879978410509959860193330,1321960383748597002541203456⟩ false 79 (by decide +kernel),
  paired .of729_90 0 (by decide) ⟨1378523740024095594,3458764513820540928⟩
      .of2187_888 0 (by decide) true 82 (by decide +kernel),
  joint .b41472_28338Path 0 (by decide) ⟨16939299717416085972274,42501298345826806923264⟩ false 72 (by decide +kernel),
  joint .b4608_2738Path 1 (by decide) ⟨351253318940339967106069042,881306922499064668360802304⟩ false 80 (by decide +kernel),
  joint .b4608_2738Path 5 (by decide) ⟨832600459710435477584756530,2089023816294079213892272128⟩ true 86 (by decide +kernel),
  joint .b41472_22194Path 0 (by decide) ⟨555066973140290318746388530,1392682544196052809261514752⟩ false 87 (by decide +kernel)]

private theorem c531441r211810Ok : Holds B 211810 531441 :=
  leaf (k:=32) (rs:=c531441r211810) good (by decide) (by decide +kernel)

private def c531441r388957 : List Token := [
  joint .b41472_22194Path 0 (by decide) ⟨967533439660042294040594482,1321960383748597002541203456⟩ false 79 (by decide +kernel),
  paired .of729_90 0 (by decide) ⟨2531445244630942570,3458764513820540928⟩
      .of2187_888 0 (by decide) true 82 (by decide +kernel),
  paired .of729_67 0 (by decide) ⟨42238393783629390,57711166318706688⟩
      .of729_476 0 (by decide) false 70 (by decide +kernel),
  joint .b41472_12772Path 0 (by decide) ⟨2293412597712692906728133170,3133535724441118820838408192⟩ true 85 (by decide +kernel),
  joint .b41472_22194Path 0 (by decide) ⟨127411810984038491905722418,174085318024506601157689344⟩ true 84 (by decide +kernel),
  joint .b41472_9316Path 4 (by decide) ⟨3440118896569039281936249394,4700303586661678231257612288⟩ false 84 (by decide +kernel)]

private theorem c531441r388957Ok : Holds B 388957 531441 :=
  leaf (k:=32) (rs:=c531441r388957) good (by decide) (by decide +kernel)

private def c531441r69655 : List Token := [
  joint .b41472_12772Path 0 (by decide) ⟨182538720577560152441131570,1392682544196052809261514752⟩ false 87 (by decide +kernel),
  joint .b41472_30052Path 1 (by decide) ⟨462051136461949131883463218,3525227689996258673443209216⟩ false 82 (by decide +kernel),
  joint .b41472_30052Path 0 (by decide) ⟨34226010108292528287663922,261127977036759901736534016⟩ true 83 (by decide +kernel)]

private theorem c531441r69655Ok : Holds B 69655 531441 :=
  leaf (k:=32) (rs:=c531441r69655) good (by decide) (by decide +kernel)

private def c531441r246802 : List Token := [
  joint .b41472_12772Path 0 (by decide) ⟨363806007361637487496434226,783383931110279705209602048⟩ true 83 (by decide +kernel),
  joint .b41472_12772Path 0 (by decide) ⟨1293532470619155511087239730,2785365088392105618523029504⟩ false 88 (by decide +kernel),
  joint .b41472_41138Path 3 (by decide) ⟨460441978067072445114460978,991470287811447751905902592⟩ true 77 (by decide +kernel),
  paired .of729_220 0 (by decide) ⟨102800724555584232892,221360928884514619392⟩
      .of81_64 0 (by decide) false 86 (by decide +kernel),
  joint .b41472_28338Path 0 (by decide) ⟨582746878491138563340068146,1254829583011363561005907968⟩ false 71 (by decide +kernel),
  joint .b41472_23140Path 0 (by decide) ⟨2455690549691053040575746610,5287841534994388010164813824⟩ true 81 (by decide +kernel),
  joint .b41472_30052Path 1 (by decide) ⟨1637127033127368689697866290,3525227689996258673443209216⟩ false 82 (by decide +kernel),
  joint .b41472_30052Path 0 (by decide) ⟨121268669120545828866508594,261127977036759901736534016⟩ true 83 (by decide +kernel)]

private theorem c531441r246802Ok : Holds B 246802 531441 :=
  leaf (k:=32) (rs:=c531441r246802) good (by decide) (by decide +kernel)

private def c531441r423949 : List Token := [
  paired .of729_259 0 (by decide) ⟨459863804297975101,576460752303423488⟩
      .of81_37 0 (by decide) false 88 (by decide +kernel),
  paired .of729_259 4 (by decide) ⟨459863804297975101,576460752303423488⟩
      .of81_37 0 (by decide) true 87 (by decide +kernel),
  paired .of729_76 0 (by decide) ⟨18624484074067991636,23346660468288651264⟩
      .of81_28 0 (by decide) false 77 (by decide +kernel),
  joint .b41472_30052Path 1 (by decide) ⟨2812202929792788247512269362,3525227689996258673443209216⟩ false 82 (by decide +kernel),
  joint .b41472_30052Path 0 (by decide) ⟨208311328132799129445353266,261127977036759901736534016⟩ true 83 (by decide +kernel)]

private theorem c531441r423949Ok : Holds B 423949 531441 :=
  leaf (k:=32) (rs:=c531441r423949) good (by decide) (by decide +kernel)

private def c1594323r421762 : List Token := [
  joint .b13824_11442Path 10 (by decide) ⟨186723655952357836321099570,705841640443892003065823232⟩ true 67 (by decide +kernel),
  joint .b13824_11442Path 11 (by decide) ⟨62241218650785945440367154,235280546814630667688607744⟩ false 67 (by decide +kernel),
  joint .b13824_11442Path 12 (by decide) ⟨5186768220898828786697266,19606712234552555640717312⟩ true 65 (by decide +kernel),
  joint .b41472_22194Path 0 (by decide) ⟨2947366789749373052335032370,11141460353568422474092118016⟩ true 90 (by decide +kernel),
  joint .b41472_41138Path 3 (by decide) ⟨393425974681511160831519538,1487205431717171627858853888⟩ false 76 (by decide +kernel),
  paired .of729_114 0 (by decide) ⟨4879909736827633526,18446744073709551616⟩
      .of243_157 2 (by decide) false 86 (by decide +kernel)]

private theorem c1594323r421762Ok : Holds B 421762 1594323 :=
  leaf (k:=32) (rs:=c1594323r421762) good (by decide) (by decide +kernel)

private def c1594323r953203 : List Token := [
  joint .b13824_11442Path 10 (by decide) ⟨422004202766988504009707314,705841640443892003065823232⟩ true 67 (by decide +kernel),
  joint .b13824_11442Path 11 (by decide) ⟨140668067588996168003236402,235280546814630667688607744⟩ false 67 (by decide +kernel),
  joint .b13824_11442Path 12 (by decide) ⟨11722338965749680666936370,19606712234552555640717312⟩ true 65 (by decide +kernel),
  paired .of729_76 0 (by decide) ⟨44115297712256602964,73786976294838206464⟩
      .of81_28 0 (by decide) false 85 (by decide +kernel),
  joint .b41472_22194Path 0 (by decide) ⟨351273528330759520940853298,587537948332709778907201536⟩ false 81 (by decide +kernel),
  joint .b124416_20146Path 1 (by decide) ⟨2810188226646076167661310002,4700303586661678231257612288⟩ true 84 (by decide +kernel),
  joint .b41472_41138Path 3 (by decide) ⟨889161118587235036784470834,1487205431717171627858853888⟩ false 76 (by decide +kernel),
  paired .of729_357 0 (by decide) ⟨11028824428064150732,18446744073709551616⟩
      .of243_157 2 (by decide) false 86 (by decide +kernel)]

private theorem c1594323r953203Ok : Holds B 953203 1594323 :=
  leaf (k:=32) (rs:=c1594323r953203) good (by decide) (by decide +kernel)

private def c1594323r1484644 : List Token := [
  lifted ⟨52770014574491651916949,56668397794435742564352⟩ .of243_104 12 (by decide) true 84 (by decide +kernel),
  joint .b41472_15538Path 9 (by decide) ⟨3327504044756947056007432498,3573323304747203265520730112⟩ false 63 (by decide +kernel),
  joint .b41472_15538Path 0 (by decide) ⟨69323000932436397000154930,74444235515566734698348544⟩ true 59 (by decide +kernel),
  joint .b124416_31410Path 10 (by decide) ⟨10375007025461654696825981746,11141460353568422474092118016⟩ true 90 (by decide +kernel),
  joint .b41472_17586Path 8 (by decide) ⟨14772226799924895066456591154,15863524604983164030494441472⟩ true 81 (by decide +kernel)]

private theorem c1594323r1484644Ok : Holds B 1484644 1594323 :=
  leaf (k:=32) (rs:=c1594323r1484644) good (by decide) (by decide +kernel)

private theorem node19683r6907 : Holds B 6907 19683 :=
  split (r:=6907) (m:=19683) c59049r6907Ok c59049r26590Ok c59049r46273Ok

private theorem node19683r13468 : Holds B 13468 19683 :=
  split (r:=13468) (m:=19683) c59049r13468Ok c59049r33151Ok c59049r52834Ok

private theorem node6561r346 : Holds B 346 6561 :=
  split (r:=346) (m:=6561) c19683r346Ok node19683r6907 node19683r13468

private theorem node59049r2533 : Holds B 2533 59049 :=
  split (r:=2533) (m:=59049) c177147r2533Ok c177147r61582Ok c177147r120631Ok

private theorem node19683r2533 : Holds B 2533 19683 :=
  split (r:=2533) (m:=19683) node59049r2533 c59049r22216Ok c59049r41899Ok

private theorem node19683r9094 : Holds B 9094 19683 :=
  split (r:=9094) (m:=19683) c59049r9094Ok c59049r28777Ok c59049r48460Ok

private theorem node59049r15655 : Holds B 15655 59049 :=
  split (r:=15655) (m:=59049) c177147r15655Ok c177147r74704Ok c177147r133753Ok

private theorem node59049r55021 : Holds B 55021 59049 :=
  split (r:=55021) (m:=59049) c177147r55021Ok c177147r114070Ok c177147r173119Ok

private theorem node19683r15655 : Holds B 15655 19683 :=
  split (r:=15655) (m:=19683) node59049r15655 c59049r35338Ok node59049r55021

private theorem node6561r2533 : Holds B 2533 6561 :=
  split (r:=2533) (m:=6561) node19683r2533 node19683r9094 node19683r15655

private theorem node177147r149062 : Holds B 149062 177147 :=
  split (r:=149062) (m:=177147) c531441r149062Ok c531441r326209Ok c531441r503356Ok

private theorem node59049r30964 : Holds B 30964 59049 :=
  split (r:=30964) (m:=59049) c177147r30964Ok c177147r90013Ok node177147r149062

private theorem node19683r11281 : Holds B 11281 19683 :=
  split (r:=11281) (m:=19683) c59049r11281Ok node59049r30964 c59049r50647Ok

private theorem node6561r4720 : Holds B 4720 6561 :=
  split (r:=4720) (m:=6561) c19683r4720Ok node19683r11281 c19683r17842Ok

private theorem node2187r346 : Holds B 346 2187 :=
  split (r:=346) (m:=2187) node6561r346 node6561r2533 node6561r4720

private theorem node19683r3262 : Holds B 3262 19683 :=
  split (r:=3262) (m:=19683) c59049r3262Ok c59049r22945Ok c59049r42628Ok

private theorem node19683r9823 : Holds B 9823 19683 :=
  split (r:=9823) (m:=19683) c59049r9823Ok c59049r29506Ok c59049r49189Ok

private theorem node19683r16384 : Holds B 16384 19683 :=
  split (r:=16384) (m:=19683) c59049r16384Ok c59049r36067Ok c59049r55750Ok

private theorem node6561r3262 : Holds B 3262 6561 :=
  split (r:=3262) (m:=6561) node19683r3262 node19683r9823 node19683r16384

private theorem node2187r1075 : Holds B 1075 2187 :=
  split (r:=1075) (m:=2187) c6561r1075Ok node6561r3262 c6561r5449Ok

private theorem node6561r1804 : Holds B 1804 6561 :=
  split (r:=1804) (m:=6561) c19683r1804Ok c19683r8365Ok c19683r14926Ok

private theorem node6561r6178 : Holds B 6178 6561 :=
  split (r:=6178) (m:=6561) c19683r6178Ok c19683r12739Ok c19683r19300Ok

private theorem node2187r1804 : Holds B 1804 2187 :=
  split (r:=1804) (m:=2187) node6561r1804 c6561r3991Ok node6561r6178

theorem minus : Holds B 346 729 :=
  split (r:=346) (m:=729) node2187r346 node2187r1075 node2187r1804

private theorem node19683r9148 : Holds B 9148 19683 :=
  split (r:=9148) (m:=19683) c59049r9148Ok c59049r28831Ok c59049r48514Ok

private theorem node59049r15709 : Holds B 15709 59049 :=
  split (r:=15709) (m:=59049) c177147r15709Ok c177147r74758Ok c177147r133807Ok

private theorem node19683r15709 : Holds B 15709 19683 :=
  split (r:=15709) (m:=19683) node59049r15709 c59049r35392Ok c59049r55075Ok

private theorem node6561r2587 : Holds B 2587 6561 :=
  split (r:=2587) (m:=6561) c19683r2587Ok node19683r9148 node19683r15709

private theorem node2187r400 : Holds B 400 2187 :=
  split (r:=400) (m:=2187) c6561r400Ok node6561r2587 c6561r4774Ok

private theorem node59049r33934 : Holds B 33934 59049 :=
  split (r:=33934) (m:=59049) c177147r33934Ok c177147r92983Ok c177147r152032Ok

private theorem node19683r14251 : Holds B 14251 19683 :=
  split (r:=14251) (m:=19683) c59049r14251Ok node59049r33934 c59049r53617Ok

private theorem node6561r1129 : Holds B 1129 6561 :=
  split (r:=1129) (m:=6561) c19683r1129Ok c19683r7690Ok node19683r14251

private theorem node177147r82048 : Holds B 82048 177147 :=
  split (r:=82048) (m:=177147) c531441r82048Ok c531441r259195Ok c531441r436342Ok

private theorem node59049r22999 : Holds B 22999 59049 :=
  split (r:=22999) (m:=59049) c177147r22999Ok node177147r82048 c177147r141097Ok

private theorem node59049r42682 : Holds B 42682 59049 :=
  split (r:=42682) (m:=59049) c177147r42682Ok c177147r101731Ok c177147r160780Ok

private theorem node19683r3316 : Holds B 3316 19683 :=
  split (r:=3316) (m:=19683) c59049r3316Ok node59049r22999 node59049r42682

private theorem node6561r3316 : Holds B 3316 6561 :=
  split (r:=3316) (m:=6561) node19683r3316 c19683r9877Ok c19683r16438Ok

private theorem node2187r1129 : Holds B 1129 2187 :=
  split (r:=1129) (m:=2187) node6561r1129 node6561r3316 c6561r5503Ok

private theorem node177147r1858 : Holds B 1858 177147 :=
  split (r:=1858) (m:=177147) c531441r1858Ok c531441r179005Ok c531441r356152Ok

private theorem node177147r119956 : Holds B 119956 177147 :=
  split (r:=119956) (m:=177147) c531441r119956Ok c531441r297103Ok c531441r474250Ok

private theorem node59049r1858 : Holds B 1858 59049 :=
  split (r:=1858) (m:=59049) node177147r1858 c177147r60907Ok node177147r119956

private theorem node19683r1858 : Holds B 1858 19683 :=
  split (r:=1858) (m:=19683) node59049r1858 c59049r21541Ok c59049r41224Ok

private theorem node531441r421762 : Holds B 421762 531441 :=
  split (r:=421762) (m:=531441) c1594323r421762Ok c1594323r953203Ok c1594323r1484644Ok

private theorem node177147r67468 : Holds B 67468 177147 :=
  split (r:=67468) (m:=177147) c531441r67468Ok c531441r244615Ok node531441r421762

private theorem node59049r8419 : Holds B 8419 59049 :=
  split (r:=8419) (m:=59049) c177147r8419Ok node177147r67468 c177147r126517Ok

private theorem node177147r87151 : Holds B 87151 177147 :=
  split (r:=87151) (m:=177147) c531441r87151Ok c531441r264298Ok c531441r441445Ok

private theorem node59049r28102 : Holds B 28102 59049 :=
  split (r:=28102) (m:=59049) c177147r28102Ok node177147r87151 c177147r146200Ok

private theorem node19683r8419 : Holds B 8419 19683 :=
  split (r:=8419) (m:=19683) node59049r8419 node59049r28102 c59049r47785Ok

private theorem node177147r34663 : Holds B 34663 177147 :=
  split (r:=34663) (m:=177147) c531441r34663Ok c531441r211810Ok c531441r388957Ok

private theorem node59049r34663 : Holds B 34663 59049 :=
  split (r:=34663) (m:=59049) node177147r34663 c177147r93712Ok c177147r152761Ok

private theorem node19683r14980 : Holds B 14980 19683 :=
  split (r:=14980) (m:=19683) c59049r14980Ok node59049r34663 c59049r54346Ok

private theorem node6561r1858 : Holds B 1858 6561 :=
  split (r:=1858) (m:=6561) node19683r1858 node19683r8419 node19683r14980

private theorem node19683r4045 : Holds B 4045 19683 :=
  split (r:=4045) (m:=19683) c59049r4045Ok c59049r23728Ok c59049r43411Ok

private theorem node177147r69655 : Holds B 69655 177147 :=
  split (r:=69655) (m:=177147) c531441r69655Ok c531441r246802Ok c531441r423949Ok

private theorem node59049r10606 : Holds B 10606 59049 :=
  split (r:=10606) (m:=59049) c177147r10606Ok node177147r69655 c177147r128704Ok

private theorem node59049r49972 : Holds B 49972 59049 :=
  split (r:=49972) (m:=59049) c177147r49972Ok c177147r109021Ok c177147r168070Ok

private theorem node19683r10606 : Holds B 10606 19683 :=
  split (r:=10606) (m:=19683) node59049r10606 c59049r30289Ok node59049r49972

private theorem node19683r17167 : Holds B 17167 19683 :=
  split (r:=17167) (m:=19683) c59049r17167Ok c59049r36850Ok c59049r56533Ok

private theorem node6561r4045 : Holds B 4045 6561 :=
  split (r:=4045) (m:=6561) node19683r4045 node19683r10606 node19683r17167

private theorem node2187r1858 : Holds B 1858 2187 :=
  split (r:=1858) (m:=2187) node6561r1858 node6561r4045 c6561r6232Ok

theorem plus : Holds B 400 729 :=
  split (r:=400) (m:=729) node2187r400 node2187r1129 node2187r1858

theorem neighbours (r : ℕ) (h : r=346 ∨ r=373 ∨ r=400) :
    Holds B r 729 := by
  rcases h with rfl|rfl|rfl
  · exact minus
  · exact center
  exact plus

theorem entire (r n : ℕ) (h : r=346 ∨ r=373 ∨ r=400)
    {P : ℕ → Prop} (inv : ∀ z, P z ↔ P (shortcutStep z)) :
    Below rank P (value B (r+729*n)) → Q P (value B (r+729*n)) :=
  PowerThreadTernary.use_covered (neighbours r h n) inv

theorem joined (r n : ℕ) (h : r=346 ∨ r=373 ∨ r=400) :
    PowerThreadLine.Joined (value B (r+729*n)) :=
  PowerThreadLine.by_rank.mpr (fun _ inv => entire r n h inv)

theorem avoids {j : ℕ} (s : PowerThreadLine.Separated j) (r n : ℕ)
    (h : r=346 ∨ r=373 ∨ r=400) : parent j ≠ value B (r+729*n) := by
  intro e
  apply s.2
  rw [e]
  exact joined r n h

#print axioms good
#print axioms center
#print axioms minus
#print axioms plus
#print axioms neighbours
#print axioms entire
#print axioms joined
#print axioms avoids
end CollatzConjecture.PowerThreadSides
