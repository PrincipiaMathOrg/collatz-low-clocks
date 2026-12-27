import Collatz.Community.Ledger.Row314PromotionFamilies
import Collatz.Community.Ledger.Row314RequestedPromotion
import Collatz.Community.Ledger.Row314OppositeAnchorSixDonor

namespace CollatzConjecture.Row314RequestedPaths
open ThreeHeightSixGateCertificates
open Row314OppositeAnchorSixDonor (miss)
open Row314RequestedPromotion (CheapSix)
open Row314RequestedPromotion (Ready R)
open private replay Legal from Collatz.Community.Ledger.Row314FootCore
open private mod_val from Collatz.Community.Ledger.ThreeHeightSixGateCertificates
set_option maxRecDepth 70000
set_option maxHeartbeats 45000000
set_option exponentiation.threshold 2048

private def Fits (f g : Form) : Prop :=
  Safe g ∧ g.constant%4608=946 ∧ g.slope%4608=0 ∧
    g.constant % Nat.gcd 362797056 g.slope ≠ 610846642 % Nat.gcd 362797056 g.slope ∧
    g.constant % Nat.gcd 5804752896 g.slope ≠ 7422300082 % Nat.gcd 5804752896 g.slope ∧
    2^94*g.constant < 2^128*f.constant ∧ 2^94*g.slope ≤ 2^128*f.slope
private instance (f g : Form) : Decidable (Fits f g) := by unfold Fits; infer_instance

/-- A ticket is affordable only if it is certified at the cheap price,
and is disjoint from both incoming families that could be repriced. -/
private theorem chain {f : Form} {j : ℕ} {gs : List Gate}
    (legs : Legal f j gs) (fit : ∀ g ∈ gs, Fits f g.form)
    (donor : ∀ g ∈ gs, ∀ t, CheapSix (value g.form t)) (t : ℕ) : Ready (value f t) := by
  intro P inv buy
  apply replay inv legs t
  intro g mem
  obtain ⟨safe,row,flat,m29,m40,c,s⟩ := fit g mem
  have six := mod_val g.form t _ _ row flat
  apply buy _ (ThreeRow224Price.live_of_cheap (safe_at safe t).1 (Or.inr (by omega))) six
  · refine ⟨donor g mem t,?_⟩
    intro h
    rcases h.2.2.2 with ⟨u,eq⟩|⟨u,eq⟩
    · exact miss (w:=t) (t:=u) m29 eq
    · exact miss (w:=t) (t:=u) m40 eq
  unfold value
  rw [Nat.mul_add,Nat.mul_add,← Nat.mul_assoc,← Nat.mul_assoc (2^128)]
  exact Nat.add_lt_add_of_lt_of_le c (Nat.mul_le_mul_right t s)

open Row314PromotionPaths (Family)

private def d29_5g : List Gate := [
    ⟨⟨2399237629757362,1424967069597696⟩,44,false⟩,
    ⟨⟨44222747991687817138,26264993026824732672⟩,55,false⟩,
    ⟨⟨19654554662972362162,11673330234144325632⟩,57,false⟩]

private theorem d29_5 (u : ℕ) : Ready (17792197998994+10567230160896*u) := by
  refine chain (f:=⟨17792197998994,10567230160896⟩) (j:=29) (gs:=d29_5g) (by decide +kernel) (by decide +kernel) ?_ u
  intro g mem t
  simp only [d29_5g,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl
  · change CheapSix (2399237629757362+1424967069597696*t)
    refine CheapSix.own ⟨by omega,_,.breplace243_168,Row314IndependentOwnOne.replace243_168[0]'(by decide +kernel),
     List.getElem_mem (by decide +kernel),127116182+75497472*t,?_⟩
    change 2399237629757362+1424967069597696*t=31934386+18874368*(127116182+75497472*t)
    omega
  · change CheapSix (44222747991687817138+26264993026824732672*t)
    refine CheapSix.own ⟨by omega,_,.breplace243_168,Row314IndependentOwnOne.replace243_168[1]'(by decide +kernel),
     List.getElem_mem (by decide +kernel),127116182+75497472*t,?_⟩
    change 44222747991687817138+26264993026824732672*t=588614723506+347892350976*(127116182+75497472*t)
    omega
  · change CheapSix (19654554662972362162+11673330234144325632*t)
    refine CheapSix.own ⟨by omega,_,.breplace243_168,Row314IndependentOwnOne.replace243_168[2]'(by decide +kernel),
     List.getElem_mem (by decide +kernel),127116182+75497472*t,?_⟩
    change 19654554662972362162+11673330234144325632*t=261606542770+154618822656*(127116182+75497472*t)
    omega

private def d29_6g : List Gate := [
    ⟨⟨22111373995849074610,13132496513412366336⟩,54,false⟩,
    ⟨⟨3582042587327550091186,2127464435172803346432⟩,55,true⟩,
    ⟨⟨24875295745330207666,14774058577588912128⟩,51,false⟩]

private theorem d29_6 (u : ℕ) : Ready (180146004739858+106993205379072*u) := by
  refine chain (f:=⟨180146004739858,106993205379072⟩) (j:=26) (gs:=d29_6g) (by decide +kernel) (by decide +kernel) ?_ u
  intro g mem t
  simp only [d29_6g,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl
  · change CheapSix (22111373995849074610+13132496513412366336*t)
    refine CheapSix.own ⟨by omega,_,.breplace2187_1429,Row314IndependentOwnOne.replace2187_1429[0]'(by decide +kernel),
     List.getElem_mem (by decide +kernel),143005705+84934656*t,?_⟩
    change 22111373995849074610+13132496513412366336*t=255657822130+154618822656*(143005705+84934656*t)
    omega
  · change CheapSix (3582042587327550091186+2127464435172803346432*t)
    refine CheapSix.own ⟨by omega,_,.breplace2187_1429,Row314IndependentOwnOne.replace2187_1429[1]'(by decide +kernel),
     List.getElem_mem (by decide +kernel),143005705+84934656*t,?_⟩
    change 3582042587327550091186+2127464435172803346432*t=41416567189426+25048249270272*(143005705+84934656*t)
    omega
  · change CheapSix (24875295745330207666+14774058577588912128*t)
    refine CheapSix.own ⟨by omega,_,.breplace2187_1429,Row314IndependentOwnOne.replace2187_1429[6]'(by decide +kernel),
     List.getElem_mem (by decide +kernel),143005705+84934656*t,?_⟩
    change 24875295745330207666+14774058577588912128*t=287615048626+173946175488*(143005705+84934656*t)
    omega

private def d29_9g : List Gate := [
    ⟨⟨26206072896689115058,15564440312192434176⟩,59,false⟩,
    ⟨⟨145753686078539698,86566749478060032⟩,42,true⟩]

private theorem d29_9 (u : ℕ) : Ready (142337584061074+84537841287168*u) := by
  refine chain (f:=⟨142337584061074,84537841287168⟩) (j:=32) (gs:=d29_9g) (by decide +kernel) (by decide +kernel) ?_ u
  intro g mem t
  simp only [d29_9g,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl
  · change CheapSix (26206072896689115058+15564440312192434176*t)
    refine CheapSix.own ⟨by omega,_,.breplace729_7,Row314IndependentOwnOne.replace729_7[0]'(by decide +kernel),
     List.getElem_mem (by decide +kernel),338976489+201326592*t,?_⟩
    change 26206072896689115058+15564440312192434176*t=78066847666+77309411328*(338976489+201326592*t)
    omega
  · change CheapSix (145753686078539698+86566749478060032*t)
    refine CheapSix.own ⟨by omega,_,.breplace729_7,Row314IndependentOwnOne.replace729_7[11]'(by decide +kernel),
     List.getElem_mem (by decide +kernel),338976489+201326592*t,?_⟩
    change 145753686078539698+86566749478060032*t=434194354+429981696*(338976489+201326592*t)
    omega

private def d29_10g : List Gate := [
    ⟨⟨57581703141162418,34199209670344704⟩,47,true⟩,
    ⟨⟨553408526820069298,328683126924509184⟩,36,false⟩,
    ⟨⟨12437647878491104690,7387029288794456064⟩,50,true⟩,
    ⟨⟨49750591513964420530,29548117155177824256⟩,52,true⟩,
    ⟨⟨7370458002068802994,4377498837804122112⟩,54,false⟩]

private theorem d29_10 (u : ℕ) : Ready (40032445516498+23776267862016*u) := by
  refine chain (f:=⟨40032445516498,23776267862016⟩) (j:=27) (gs:=d29_10g) (by decide +kernel) (by decide +kernel) ?_ u
  intro g mem t
  simp only [d29_10g,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl
  · change CheapSix (57581703141162418+34199209670344704*t)
    refine CheapSix.own ⟨by omega,_,.breplace729_593,Row314IndependentOwnOne.replace729_593[0]'(by decide +kernel),
     List.getElem_mem (by decide +kernel),95337136+56623104*t,?_⟩
    change 57581703141162418+34199209670344704*t=1095400882+603979776*(95337136+56623104*t)
    omega
  · change CheapSix (553408526820069298+328683126924509184*t)
    refine CheapSix.own ⟨by omega,_,.breplace729_593,Row314IndependentOwnOne.replace729_593[1]'(by decide +kernel),
     List.getElem_mem (by decide +kernel),95337136+56623104*t,?_⟩
    change 553408526820069298+328683126924509184*t=10527723442+5804752896*(95337136+56623104*t)
    omega
  · change CheapSix (12437647878491104690+7387029288794456064*t)
    refine CheapSix.own ⟨by omega,_,.breplace729_593,Row314IndependentOwnOne.replace729_593[2]'(by decide +kernel),
     List.getElem_mem (by decide +kernel),95337136+56623104*t,?_⟩
    change 12437647878491104690+7387029288794456064*t=236606612914+130459631616*(95337136+56623104*t)
    omega
  · change CheapSix (49750591513964420530+29548117155177824256*t)
    refine CheapSix.own ⟨by omega,_,.breplace729_593,Row314IndependentOwnOne.replace729_593[3]'(by decide +kernel),
     List.getElem_mem (by decide +kernel),95337136+56623104*t,?_⟩
    change 49750591513964420530+29548117155177824256*t=946426453426+521838526464*(95337136+56623104*t)
    omega
  · change CheapSix (7370458002068802994+4377498837804122112*t)
    refine CheapSix.own ⟨by omega,_,.breplace729_593,Row314IndependentOwnOne.replace729_593[4]'(by decide +kernel),
     List.getElem_mem (by decide +kernel),95337136+56623104*t,?_⟩
    change 7370458002068802994+4377498837804122112*t=140211326386+77309411328*(95337136+56623104*t)
    omega

private def d29_14g : List Gate := [
    ⟨⟨460653625128596914,273593677362757632⟩,50,false⟩,
    ⟨⟨4913638668038367154,2918332558536081408⟩,55,true⟩,
    ⟨⟨4913638668038311858,2918332558536081408⟩,55,true⟩]

private theorem d29_14 (u : ℕ) : Ready (63261148470418+37572373905408*u) := by
  refine chain (f:=⟨63261148470418,37572373905408⟩) (j:=34) (gs:=d29_14g) (by decide +kernel) (by decide +kernel) ?_ u
  intro g mem t
  simp only [d29_14g,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl
  · change CheapSix (460653625128596914+273593677362757632*t)
    refine CheapSix.own ⟨by omega,_,.breplace243_122,Row314IndependentOwnOne.replace243_122[0]'(by decide +kernel),
     List.getElem_mem (by decide +kernel),254232365+150994944*t,?_⟩
    change 460653625128596914+273593677362757632*t=4534646194+1811939328*(254232365+150994944*t)
    omega
  · change CheapSix (4913638668038367154+2918332558536081408*t)
    refine CheapSix.own ⟨by omega,_,.breplace243_122,Row314IndependentOwnOne.replace243_122[1]'(by decide +kernel),
     List.getElem_mem (by decide +kernel),254232365+150994944*t,?_⟩
    change 4913638668038367154+2918332558536081408*t=48369559474+19327352832*(254232365+150994944*t)
    omega
  · change CheapSix (4913638668038311858+2918332558536081408*t)
    refine CheapSix.own ⟨by omega,_,.breplace729_5,Row314IndependentOwnOne.replace729_5[7]'(by decide +kernel),
     List.getElem_mem (by decide +kernel),677952979+402653184*t,?_⟩
    change 4913638668038311858+2918332558536081408*t=7298879410+7247757312*(677952979+402653184*t)
    omega

private def d29_15r0g : List Gate := [
    ⟨⟨2843540895855538,5066549580791808⟩,49,false⟩]

private theorem d29_15r0 (u : ℕ) : Ready (7907643558802+14089640214528*u) := by
  refine chain (f:=⟨7907643558802,14089640214528⟩) (j:=31) (gs:=d29_15r0g) (by decide +kernel) (by decide +kernel) ?_ u
  intro g mem t
  simp only [d29_15r0g,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · change CheapSix (2843540895855538+5066549580791808*t)
    refine CheapSix.own ⟨by omega,_,.breplace729_162,Row314IndependentOwnOne.replace729_162[0]'(by decide +kernel),
     List.getElem_mem (by decide +kernel),18832026+33554432*t,?_⟩
    change 2843540895855538+5066549580791808*t=184578994+150994944*(18832026+33554432*t)
    omega

private def d29_15r2g : List Gate := [
    ⟨⟨1592637597801714610,1297036692682702848⟩,57,false⟩,
    ⟨⟨4535284409365046194,3693514644397228032⟩,49,true⟩,
    ⟨⟨5375151892582226866,4377498837804122112⟩,54,true⟩,
    ⟨⟨14333738380154764210,11673330234144325632⟩,57,false⟩,
    ⟨⟨43001215140464645554,35019990702432976896⟩,57,true⟩]

private theorem d29_15r2 (u : ℕ) : Ready (17300737035154+14089640214528*u) := by
  refine chain (f:=⟨17300737035154,14089640214528⟩) (j:=31) (gs:=d29_15r2g) (by decide +kernel) (by decide +kernel) ?_ u
  intro g mem t
  simp only [d29_15r2g,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl
  · change CheapSix (1592637597801714610+1297036692682702848*t)
    refine CheapSix.own ⟨by omega,_,.breplace729_163,Row314IndependentOwnOne.replace729_163[13]'(by decide +kernel),
     List.getElem_mem (by decide +kernel),164806593+134217728*t,?_⟩
    change 1592637597801714610+1297036692682702848*t=11826303922+9663676416*(164806593+134217728*t)
    omega
  · change CheapSix (4535284409365046194+3693514644397228032*t)
    refine CheapSix.own ⟨by omega,_,.breplace729_163,Row314IndependentOwnOne.replace729_163[8]'(by decide +kernel),
     List.getElem_mem (by decide +kernel),164806593+134217728*t,?_⟩
    change 4535284409365046194+3693514644397228032*t=33677255602+27518828544*(164806593+134217728*t)
    omega
  · change CheapSix (5375151892582226866+4377498837804122112*t)
    refine CheapSix.own ⟨by omega,_,.breplace729_169,Row314IndependentOwnOne.replace729_169[12]'(by decide +kernel),
     List.getElem_mem (by decide +kernel),23732149567+19327352832*t,?_⟩
    change 5375151892582226866+4377498837804122112*t=279042994+226492416*(23732149567+19327352832*t)
    omega
  · change CheapSix (14333738380154764210+11673330234144325632*t)
    refine CheapSix.own ⟨by omega,_,.breplace729_415,Row314IndependentOwnOne.replace729_415[14]'(by decide +kernel),
     List.getElem_mem (by decide +kernel),2636905506+2147483648*t,?_⟩
    change 14333738380154764210+11673330234144325632*t=8531344306+5435817984*(2636905506+2147483648*t)
    omega
  · change CheapSix (43001215140464645554+35019990702432976896*t)
    refine CheapSix.own ⟨by omega,_,.breplace729_17,Row314IndependentOwnOne.replace729_17[8]'(by decide +kernel),
     List.getElem_mem (by decide +kernel),4449778043+3623878656*t,?_⟩
    change 43001215140464645554+35019990702432976896*t=9890911666+9663676416*(4449778043+3623878656*t)
    omega

private def d29_15r1g : List Gate := [
    ⟨⟨163166067220304818,547187354725515264⟩,51,false⟩,
    ⟨⟨140975482078346352562,472769874482845188096⟩,56,true⟩]

private theorem d29_15r1 (u : ℕ) : Ready (12604190296978+42268920643584*u) := by
  refine chain (f:=⟨12604190296978,42268920643584⟩) (j:=31) (gs:=d29_15r1g) (by decide +kernel) (by decide +kernel) ?_ u
  intro g mem t
  simp only [d29_15r1g,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl
  · change CheapSix (163166067220304818+547187354725515264*t)
    refine CheapSix.own ⟨by omega,_,.breplace729_648,Row314IndependentOwnOne.replace729_648[0]'(by decide +kernel),
     List.getElem_mem (by decide +kernel),30016836+100663296*t,?_⟩
    change 163166067220304818+547187354725515264*t=10268726194+5435817984*(30016836+100663296*t)
    omega
  · change CheapSix (140975482078346352562+472769874482845188096*t)
    refine CheapSix.own ⟨by omega,_,.breplace729_438,Row314IndependentOwnOne.replace729_438[11]'(by decide +kernel),
     List.getElem_mem (by decide +kernel),1280718415+4294967296*t,?_⟩
    change 140975482078346352562+472769874482845188096*t=176232601522+110075314176*(1280718415+4294967296*t)
    omega

private def d29_15r4g : List Gate := [
    ⟨⟨1638219150842942386,2594073385365405696⟩,58,false⟩,
    ⟨⟨78634519239749756338,124515522497539473408⟩,62,false⟩,
    ⟨⟨153583045390136242,243194379878006784⟩,53,true⟩,
    ⟨⟨86390463031968178,136796838681378816⟩,49,true⟩,
    ⟨⟨22115958536250981298,35019990702432976896⟩,57,false⟩,
    ⟨⟨66347875608753296818,105059972107298930688⟩,57,true⟩]

private theorem d29_15r4 (u : ℕ) : Ready (26693830511506+42268920643584*u) := by
  refine chain (f:=⟨26693830511506,42268920643584⟩) (j:=31) (gs:=d29_15r4g) (by decide +kernel) (by decide +kernel) ?_ u
  intro g mem t
  simp only [d29_15r4g,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl
  · change CheapSix (1638219150842942386+2594073385365405696*t)
    refine CheapSix.own ⟨by omega,_,.breplace729_271,Row314IndependentOwnOne.replace729_271[17]'(by decide +kernel),
     List.getElem_mem (by decide +kernel),169523385+268435456*t,?_⟩
    change 1638219150842942386+2594073385365405696*t=13257954226+9663676416*(169523385+268435456*t)
    omega
  · change CheapSix (78634519239749756338+124515522497539473408*t)
    refine CheapSix.own ⟨by omega,_,.breplace729_162,Row314IndependentOwnOne.replace729_162[4]'(by decide +kernel),
     List.getElem_mem (by decide +kernel),1017140317+1610612736*t,?_⟩
    change 78634519239749756338+124515522497539473408*t=94504445362+77309411328*(1017140317+1610612736*t)
    omega
  · change CheapSix (153583045390136242+243194379878006784*t)
    refine CheapSix.own ⟨by omega,_,.breplace729_162,Row314IndependentOwnOne.replace729_162[0]'(by decide +kernel),
     List.getElem_mem (by decide +kernel),1017140317+1610612736*t,?_⟩
    change 153583045390136242+243194379878006784*t=184578994+150994944*(1017140317+1610612736*t)
    omega
  · change CheapSix (86390463031968178+136796838681378816*t)
    refine CheapSix.own ⟨by omega,_,.breplace243_81,Row314IndependentOwnOne.replace243_81[43]'(by decide +kernel),
     List.getElem_mem (by decide +kernel),1525710476+2415919104*t,?_⟩
    change 86390463031968178+136796838681378816*t=75530674+56623104*(1525710476+2415919104*t)
    omega
  · change CheapSix (22115958536250981298+35019990702432976896*t)
    refine CheapSix.own ⟨by omega,_,.breplace729_658,Row314IndependentOwnOne.replace729_658[28]'(by decide +kernel),
     List.getElem_mem (by decide +kernel),4068561270+6442450944*t,?_⟩
    change 22115958536250981298+35019990702432976896*t=15779101618+5435817984*(4068561270+6442450944*t)
    omega
  · change CheapSix (66347875608753296818+105059972107298930688*t)
    refine CheapSix.own ⟨by omega,_,.breplace729_17,Row314IndependentOwnOne.replace729_17[8]'(by decide +kernel),
     List.getElem_mem (by decide +kernel),6865697147+10871635968*t,?_⟩
    change 66347875608753296818+105059972107298930688*t=9890911666+9663676416*(6865697147+10871635968*t)
    omega

private def d29_15r7g : List Gate := [
    ⟨⟨263978818518773170,273593677362757632⟩,50,true⟩,
    ⟨⟨703943516049657778,729583139634020352⟩,53,false⟩,
    ⟨⟨30034923351452081074,31128880624384868352⟩,60,true⟩,
    ⟨⟨90104770054355614642,93386641873154605056⟩,60,false⟩]

private theorem d29_15r7 (u : ℕ) : Ready (40783470726034+42268920643584*u) := by
  refine chain (f:=⟨40783470726034,42268920643584⟩) (j:=31) (gs:=d29_15r7g) (by decide +kernel) (by decide +kernel) ?_ u
  intro g mem t
  simp only [d29_15r7g,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl
  · change CheapSix (263978818518773170+273593677362757632*t)
    refine CheapSix.own ⟨by omega,_,.breplace729_227,Row314IndependentOwnOne.replace729_227[0]'(by decide +kernel),
     List.getElem_mem (by decide +kernel),66304479154+68719476736*t,?_⟩
    change 263978818518773170+273593677362757632*t=9203122+3981312*(66304479154+68719476736*t)
    omega
  · change CheapSix (703943516049657778+729583139634020352*t)
    refine CheapSix.own ⟨by omega,_,.breplace243_164,Row314IndependentOwnOne.replace243_164[0]'(by decide +kernel),
     List.getElem_mem (by decide +kernel),4662033689+4831838208*t,?_⟩
    change 703943516049657778+729583139634020352*t=252989362+150994944*(4662033689+4831838208*t)
    omega
  · change CheapSix (30034923351452081074+31128880624384868352*t)
    refine CheapSix.own ⟨by omega,_,.breplace729_584,Row314IndependentOwnOne.replace729_584[20]'(by decide +kernel),
     List.getElem_mem (by decide +kernel),12432089839+12884901888*t,?_⟩
    change 30034923351452081074+31128880624384868352*t=6767696818+2415919104*(12432089839+12884901888*t)
    omega
  · change CheapSix (90104770054355614642+93386641873154605056*t)
    refine CheapSix.own ⟨by omega,_,.btickets243_161,Row314JointOwnOne.tickets243_161[0]'(by decide +kernel),
     List.getElem_mem (by decide +kernel),4773922499250+4947802324992*t,?_⟩
    change 90104770054355614642+93386641873154605056*t=31390642+18874368*(4773922499250+4947802324992*t)
    omega

private theorem d29_15 (t : ℕ) : Ready (7907643558802+4696546738176*t) := by
  by_cases h0 : t%3=0
  · have eq : 7907643558802+4696546738176*t=7907643558802+14089640214528*(t/3) := by omega
    rw [eq]
    exact d29_15r0 (t/3)
  by_cases h2 : t%3=2
  · have eq : 7907643558802+4696546738176*t=17300737035154+14089640214528*(t/3) := by omega
    rw [eq]
    exact d29_15r2 (t/3)
  by_cases h1 : t%9=1
  · have eq : 7907643558802+4696546738176*t=12604190296978+42268920643584*(t/9) := by omega
    rw [eq]
    exact d29_15r1 (t/9)
  by_cases h4 : t%9=4
  · have eq : 7907643558802+4696546738176*t=26693830511506+42268920643584*(t/9) := by omega
    rw [eq]
    exact d29_15r4 (t/9)
  by_cases h7 : t%9=7
  · have eq : 7907643558802+4696546738176*t=40783470726034+42268920643584*(t/9) := by omega
    rw [eq]
    exact d29_15r7 (t/9)
  omega

private def d29_16g : List Gate := [
    ⟨⟨345490218921522610,205195258022068224⟩,48,false⟩,
    ⟨⟨18656471821762221490,11080543933191684096⟩,49,false⟩,
    ⟨⟨5527843502744361394,3283124128353091584⟩,52,false⟩,
    ⟨⟨12437647881174813106,7387029288794456064⟩,50,true⟩,
    ⟨⟨12437647881174799282,7387029288794456064⟩,50,false⟩,
    ⟨⟨2332058977720273330,1385067991648960512⟩,46,true⟩,
    ⟨⟨132668244065860900786,78794979080474198016⟩,55,false⟩,
    ⟨⟨149251774574093406130,88644351465533472768⟩,52,true⟩,
    ⟨⟨298503549148191294898,177288702931066945536⟩,53,true⟩,
    ⟨⟨1194014196592763932594,709154811724267782144⟩,55,false⟩,
    ⟨⟨1036470656764552114,615585774066204672⟩,48,true⟩]

private theorem d29_16 (u : ℕ) : Ready (5004055690642+2972033482752*u) := by
  refine chain (f:=⟨5004055690642,2972033482752⟩) (j:=24) (gs:=d29_16g) (by decide +kernel) (by decide +kernel) ?_ u
  intro g mem t
  simp only [d29_16g,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · change CheapSix (345490218921522610+205195258022068224*t)
    refine CheapSix.own ⟨by omega,_,.breplace729_167,Row314IndependentOwnOne.replace729_167[0]'(by decide +kernel),
     List.getElem_mem (by decide +kernel),11917141+7077888*t,?_⟩
    change 345490218921522610+205195258022068224*t=35637982642+28991029248*(11917141+7077888*t)
    omega
  · change CheapSix (18656471821762221490+11080543933191684096*t)
    refine CheapSix.own ⟨by omega,_,.breplace729_167,Row314IndependentOwnOne.replace729_167[1]'(by decide +kernel),
     List.getElem_mem (by decide +kernel),11917141+7077888*t,?_⟩
    change 18656471821762221490+11080543933191684096*t=1924451063218+1565515579392*(11917141+7077888*t)
    omega
  · change CheapSix (5527843502744361394+3283124128353091584*t)
    refine CheapSix.own ⟨by omega,_,.breplace729_167,Row314IndependentOwnOne.replace729_167[2]'(by decide +kernel),
     List.getElem_mem (by decide +kernel),11917141+7077888*t,?_⟩
    change 5527843502744361394+3283124128353091584*t=570207721906+463856467968*(11917141+7077888*t)
    omega
  · change CheapSix (12437647881174813106+7387029288794456064*t)
    refine CheapSix.own ⟨by omega,_,.breplace729_167,Row314IndependentOwnOne.replace729_167[3]'(by decide +kernel),
     List.getElem_mem (by decide +kernel),11917141+7077888*t,?_⟩
    change 12437647881174813106+7387029288794456064*t=1282967374258+1043677052928*(11917141+7077888*t)
    omega
  · change CheapSix (12437647881174799282+7387029288794456064*t)
    refine CheapSix.own ⟨by omega,_,.breplace729_167,Row314IndependentOwnOne.replace729_167[4]'(by decide +kernel),
     List.getElem_mem (by decide +kernel),11917141+7077888*t,?_⟩
    change 12437647881174799282+7387029288794456064*t=1282967360434+1043677052928*(11917141+7077888*t)
    omega
  · change CheapSix (2332058977720273330+1385067991648960512*t)
    refine CheapSix.own ⟨by omega,_,.breplace729_167,Row314IndependentOwnOne.replace729_167[7]'(by decide +kernel),
     List.getElem_mem (by decide +kernel),11917141+7077888*t,?_⟩
    change 2332058977720273330+1385067991648960512*t=240556378546+195689447424*(11917141+7077888*t)
    omega
  · change CheapSix (132668244065860900786+78794979080474198016*t)
    refine CheapSix.own ⟨by omega,_,.breplace729_61,Row314IndependentOwnOne.replace729_61[25]'(by decide +kernel),
     List.getElem_mem (by decide +kernel),9152365231+5435817984*t,?_⟩
    change 132668244065860900786+78794979080474198016*t=15711262642+14495514624*(9152365231+5435817984*t)
    omega
  · change CheapSix (149251774574093406130+88644351465533472768*t)
    refine CheapSix.own ⟨by omega,_,.btickets81_37,Row314JointOwnOne.tickets81_37[0]'(by decide +kernel),
     List.getElem_mem (by decide +kernel),7907643560519+4696546738176*t,?_⟩
    change 149251774574093406130+88644351465533472768*t=27529138+18874368*(7907643560519+4696546738176*t)
    omega
  · change CheapSix (298503549148191294898+177288702931066945536*t)
    refine CheapSix.own ⟨by omega,_,.breplace729_70,Row314IndependentOwnOne.replace729_70[6]'(by decide +kernel),
     List.getElem_mem (by decide +kernel),1317940593419+782757789696*t,?_⟩
    change 298503549148191294898+177288702931066945536*t=248284594+226492416*(1317940593419+782757789696*t)
    omega
  · change CheapSix (1194014196592763932594+709154811724267782144*t)
    refine CheapSix.own ⟨by omega,_,.breplace243_130,Row314IndependentOwnOne.replace243_130[0]'(by decide +kernel),
     List.getElem_mem (by decide +kernel),494227722531+293534171136*t,?_⟩
    change 1194014196592763932594+709154811724267782144*t=3709800370+2415919104*(494227722531+293534171136*t)
    omega
  · change CheapSix (1036470656764552114+615585774066204672*t)
    refine CheapSix.own ⟨by omega,_,.breplace729_167,Row314IndependentOwnOne.replace729_167[13]'(by decide +kernel),
     List.getElem_mem (by decide +kernel),11917141+7077888*t,?_⟩
    change 1036470656764552114+615585774066204672*t=106913932210+86973087744*(11917141+7077888*t)
    omega

private def d29_17g : List Gate := [
    ⟨⟨6397967017065394,3799912185593856⟩,47,true⟩,
    ⟨⟨153551208409570738,91197892454252544⟩,50,true⟩]

private theorem d29_17 (u : ℕ) : Ready (8896099005586+5283615080448*u) := by
  refine chain (f:=⟨8896099005586,5283615080448⟩) (j:=28) (gs:=d29_17g) (by decide +kernel) (by decide +kernel) ?_ u
  intro g mem t
  simp only [d29_17g,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl
  · change CheapSix (6397967017065394+3799912185593856*t)
    refine CheapSix.own ⟨by omega,_,.btickets729_459,Row314JointOwnOne.tickets729_459[0]'(by decide +kernel),
     List.getElem_mem (by decide +kernel),21186029+12582912*t,?_⟩
    change 6397967017065394+3799912185593856*t=492190642+301989888*(21186029+12582912*t)
    omega
  · change CheapSix (153551208409570738+91197892454252544*t)
    refine CheapSix.own ⟨by omega,_,.btickets729_459,Row314JointOwnOne.tickets729_459[1]'(by decide +kernel),
     List.getElem_mem (by decide +kernel),21186029+12582912*t,?_⟩
    change 153551208409570738+91197892454252544*t=11812576690+7247757312*(21186029+12582912*t)
    omega

private def d40_5g : List Gate := [
    ⟨⟨179114518570664711602,140079962809731907584⟩,59,false⟩,
    ⟨⟨1910554864753756853170,1494186269970473680896⟩,64,true⟩]

private theorem d40_5 (u : ℕ) : Ready (5188563825210514+4057816381784064*u) := by
  refine chain (f:=⟨5188563825210514,4057816381784064⟩) (j:=36) (gs:=d40_5g) (by decide +kernel) (by decide +kernel) ?_ u
  intro g mem t
  simp only [d40_5g,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl
  · change CheapSix (179114518570664711602+140079962809731907584*t)
    refine CheapSix.own ⟨by omega,_,.breplace729_94,Row314IndependentOwnOne.replace729_94[0]'(by decide +kernel),
     List.getElem_mem (by decide +kernel),12356547746+9663676416*t,?_⟩
    change 179114518570664711602+140079962809731907584*t=16367474098+14495514624*(12356547746+9663676416*t)
    omega
  · change CheapSix (1910554864753756853170+1494186269970473680896*t)
    refine CheapSix.own ⟨by omega,_,.breplace729_94,Row314IndependentOwnOne.replace729_94[6]'(by decide +kernel),
     List.getElem_mem (by decide +kernel),12356547746+9663676416*t,?_⟩
    change 1910554864753756853170+1494186269970473680896*t=174586319794+154618822656*(12356547746+9663676416*t)
    omega

private def d40_6g : List Gate := [
    ⟨⟨787124349187491250,615585774066204672⟩,48,false⟩]

private theorem d40_6 (u : ℕ) : Ready (2918567151680914+2282521714753536*u) := by
  refine chain (f:=⟨2918567151680914,2282521714753536⟩) (j:=32) (gs:=d40_6g) (by decide +kernel) (by decide +kernel) ?_ u
  intro g mem t
  simp only [d40_6g,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · change CheapSix (787124349187491250+615585774066204672*t)
    refine CheapSix.own ⟨by omega,_,.btickets243_68,Row314JointOwnOne.tickets243_68[0]'(by decide +kernel),
     List.getElem_mem (by decide +kernel),20851674322+16307453952*t,?_⟩
    change 787124349187491250+615585774066204672*t=48334258+37748736*(20851674322+16307453952*t)
    omega

private def d40_7g : List Gate := [
    ⟨⟨7463104940440572850,5836665117072162816⟩,56,false⟩,
    ⟨⟨179114518570573749682,140079962809731907584⟩,59,false⟩,
    ⟨⟨8597496891387539995570,6723838214867131564032⟩,63,true⟩,
    ⟨⟨1328272339253217202,1038800993736720384⟩,44,true⟩]

private theorem d40_7 (u : ℕ) : Ready (1297140956301970+1014454095446016*u) := by
  refine chain (f:=⟨1297140956301970,1014454095446016⟩) (j:=34) (gs:=d40_7g) (by decide +kernel) (by decide +kernel) ?_ u
  intro g mem t
  simp only [d40_7g,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl
  · change CheapSix (7463104940440572850+5836665117072162816*t)
    refine CheapSix.own ⟨by omega,_,.breplace729_569,Row314IndependentOwnOne.replace729_569[0]'(by decide +kernel),
     List.getElem_mem (by decide +kernel),3089136935+2415919104*t,?_⟩
    change 7463104940440572850+5836665117072162816*t=4302066610+2415919104*(3089136935+2415919104*t)
    omega
  · change CheapSix (179114518570573749682+140079962809731907584*t)
    refine CheapSix.own ⟨by omega,_,.breplace729_569,Row314IndependentOwnOne.replace729_569[1]'(by decide +kernel),
     List.getElem_mem (by decide +kernel),3089136935+2415919104*t,?_⟩
    change 179114518570573749682+140079962809731907584*t=103249599922+57982058496*(3089136935+2415919104*t)
    omega
  · change CheapSix (8597496891387539995570+6723838214867131564032*t)
    refine CheapSix.own ⟨by omega,_,.breplace729_569,Row314IndependentOwnOne.replace729_569[2]'(by decide +kernel),
     List.getElem_mem (by decide +kernel),3089136935+2415919104*t,?_⟩
    change 8597496891387539995570+6723838214867131564032*t=4955980807090+2783138807808*(3089136935+2415919104*t)
    omega
  · change CheapSix (1328272339253217202+1038800993736720384*t)
    refine CheapSix.own ⟨by omega,_,.breplace729_569,Row314IndependentOwnOne.replace729_569[3]'(by decide +kernel),
     List.getElem_mem (by decide +kernel),3089136935+2415919104*t,?_⟩
    change 1328272339253217202+1038800993736720384*t=765675442+429981696*(3089136935+2415919104*t)
    omega

private def d40_8g : List Gate := [
    ⟨⟨12593989586989878706,9849372385059274752⟩,52,true⟩,
    ⟨⟨4722746095121191858,3693514644397228032⟩,49,true⟩]

private theorem d40_8 (u : ℕ) : Ready (45602611744978+35664401793024*u) := by
  refine chain (f:=⟨45602611744978,35664401793024⟩) (j:=26) (gs:=d40_8g) (by decide +kernel) (by decide +kernel) ?_ u
  intro g mem t
  simp only [d40_8g,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl
  · change CheapSix (12593989586989878706+9849372385059274752*t)
    refine CheapSix.own ⟨by omega,_,.breplace243_73,Row314IndependentOwnOne.replace243_73[39]'(by decide +kernel),
     List.getElem_mem (by decide +kernel),325807410+254803968*t,?_⟩
    change 12593989586989878706+9849372385059274752*t=50289708466+38654705664*(325807410+254803968*t)
    omega
  · change CheapSix (4722746095121191858+3693514644397228032*t)
    refine CheapSix.own ⟨by omega,_,.breplace243_73,Row314IndependentOwnOne.replace243_73[46]'(by decide +kernel),
     List.getElem_mem (by decide +kernel),325807410+254803968*t,?_⟩
    change 4722746095121191858+3693514644397228032*t=18858628018+14495514624*(325807410+254803968*t)
    omega

private def d40_9g : List Gate := [
    ⟨⟨4722746095121191858,3693514644397228032⟩,49,false⟩,
    ⟨⟨12593989586989878706,9849372385059274752⟩,52,false⟩,
    ⟨⟨1328272339253217202,1038800993736720384⟩,44,false⟩,
    ⟨⟨8597496891387539995570,6723838214867131564032⟩,63,false⟩,
    ⟨⟨179114518570573749682,140079962809731907584⟩,59,true⟩,
    ⟨⟨7463104940440572850,5836665117072162816⟩,56,true⟩]

private theorem d40_9 (u : ℕ) : Ready (144126772922386+112717121716224*u) := by
  refine chain (f:=⟨144126772922386,112717121716224⟩) (j:=34) (gs:=d40_9g) (by decide +kernel) (by decide +kernel) ?_ u
  intro g mem t
  simp only [d40_9g,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl
  · change CheapSix (4722746095121191858+3693514644397228032*t)
    refine CheapSix.own ⟨by omega,_,.breplace243_73,Row314IndependentOwnOne.replace243_73[46]'(by decide +kernel),
     List.getElem_mem (by decide +kernel),325807410+254803968*t,?_⟩
    change 4722746095121191858+3693514644397228032*t=18858628018+14495514624*(325807410+254803968*t)
    omega
  · change CheapSix (12593989586989878706+9849372385059274752*t)
    refine CheapSix.own ⟨by omega,_,.breplace243_73,Row314IndependentOwnOne.replace243_73[39]'(by decide +kernel),
     List.getElem_mem (by decide +kernel),325807410+254803968*t,?_⟩
    change 12593989586989878706+9849372385059274752*t=50289708466+38654705664*(325807410+254803968*t)
    omega
  · change CheapSix (1328272339253217202+1038800993736720384*t)
    refine CheapSix.own ⟨by omega,_,.breplace729_569,Row314IndependentOwnOne.replace729_569[3]'(by decide +kernel),
     List.getElem_mem (by decide +kernel),3089136935+2415919104*t,?_⟩
    change 1328272339253217202+1038800993736720384*t=765675442+429981696*(3089136935+2415919104*t)
    omega
  · change CheapSix (8597496891387539995570+6723838214867131564032*t)
    refine CheapSix.own ⟨by omega,_,.breplace729_569,Row314IndependentOwnOne.replace729_569[2]'(by decide +kernel),
     List.getElem_mem (by decide +kernel),3089136935+2415919104*t,?_⟩
    change 8597496891387539995570+6723838214867131564032*t=4955980807090+2783138807808*(3089136935+2415919104*t)
    omega
  · change CheapSix (179114518570573749682+140079962809731907584*t)
    refine CheapSix.own ⟨by omega,_,.breplace729_569,Row314IndependentOwnOne.replace729_569[1]'(by decide +kernel),
     List.getElem_mem (by decide +kernel),3089136935+2415919104*t,?_⟩
    change 179114518570573749682+140079962809731907584*t=103249599922+57982058496*(3089136935+2415919104*t)
    omega
  · change CheapSix (7463104940440572850+5836665117072162816*t)
    refine CheapSix.own ⟨by omega,_,.breplace729_569,Row314IndependentOwnOne.replace729_569[0]'(by decide +kernel),
     List.getElem_mem (by decide +kernel),3089136935+2415919104*t,?_⟩
    change 7463104940440572850+5836665117072162816*t=4302066610+2415919104*(3089136935+2415919104*t)
    omega

private def d40_10g : List Gate := [
    ⟨⟨1865776235098771378,1459166279268040704⟩,54,false⟩,
    ⟨⟨268671777854223219634,210119944214597861376⟩,58,false⟩,
    ⟨⟨33583972231777177522,26264993026824732672⟩,55,false⟩,
    ⟨⟨85009429711685980594,66483263599150104576⟩,50,false⟩,
    ⟨⟨179114518569479206834,140079962809731907584⟩,59,true⟩]

private theorem d40_10 (u : ℕ) : Ready (96084515281042+75144747810816*u) := by
  refine chain (f:=⟨96084515281042,75144747810816⟩) (j:=35) (gs:=d40_10g) (by decide +kernel) (by decide +kernel) ?_ u
  intro g mem t
  simp only [d40_10g,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl
  · change CheapSix (1865776235098771378+1459166279268040704*t)
    refine CheapSix.own ⟨by omega,_,.breplace729_23,Row314IndependentOwnOne.replace729_23[0]'(by decide +kernel),
     List.getElem_mem (by decide +kernel),128714038+100663296*t,?_⟩
    change 1865776235098771378+1459166279268040704*t=14955679666+14495514624*(128714038+100663296*t)
    omega
  · change CheapSix (268671777854223219634+210119944214597861376*t)
    refine CheapSix.own ⟨by omega,_,.breplace729_519,Row314IndependentOwnOne.replace729_519[0]'(by decide +kernel),
     List.getElem_mem (by decide +kernel),444835718892+347892350976*t,?_⟩
    change 268671777854223219634+210119944214597861376*t=1034091442+603979776*(444835718892+347892350976*t)
    omega
  · change CheapSix (33583972231777177522+26264993026824732672*t)
    refine CheapSix.own ⟨by omega,_,.breplace729_512,Row314IndependentOwnOne.replace729_512[0]'(by decide +kernel),
     List.getElem_mem (by decide +kernel),444835718892+347892350976*t,?_⟩
    change 33583972231777177522+26264993026824732672*t=128536498+75497472*(444835718892+347892350976*t)
    omega
  · change CheapSix (85009429711685980594+66483263599150104576*t)
    refine CheapSix.own ⟨by omega,_,.breplace729_512,Row314IndependentOwnOne.replace729_512[1]'(by decide +kernel),
     List.getElem_mem (by decide +kernel),444835718892+347892350976*t,?_⟩
    change 85009429711685980594+66483263599150104576*t=325358002+191102976*(444835718892+347892350976*t)
    omega
  · change CheapSix (179114518569479206834+140079962809731907584*t)
    refine CheapSix.own ⟨by omega,_,.breplace729_208,Row314IndependentOwnOne.replace729_208[0]'(by decide +kernel),
     List.getElem_mem (by decide +kernel),9267410809+7247757312*t,?_⟩
    change 179114518569479206834+140079962809731907584*t=24845645746+19327352832*(9267410809+7247757312*t)
    omega

private def d40_16g : List Gate := [
    ⟨⟨77740676369774002,60798594969501696⟩,51,false⟩,
    ⟨⟨27672340367951794,21641687369515008⟩,40,true⟩]

private theorem d40_16 (u : ℕ) : Ready (27023769890578+21134460321792*u) := by
  refine chain (f:=⟨27023769890578,21134460321792⟩) (j:=30) (gs:=d40_16g) (by decide +kernel) (by decide +kernel) ?_ u
  intro g mem t
  simp only [d40_16g,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl
  · change CheapSix (77740676369774002+60798594969501696*t)
    refine CheapSix.own ⟨by omega,_,.breplace729_320,Row314IndependentOwnOne.replace729_320[0]'(by decide +kernel),
     List.getElem_mem (by decide +kernel),64357018+50331648*t,?_⟩
    change 77740676369774002+60798594969501696*t=1738438066+1207959552*(64357018+50331648*t)
    omega
  · change CheapSix (27672340367951794+21641687369515008*t)
    refine CheapSix.own ⟨by omega,_,.breplace729_320,Row314IndependentOwnOne.replace729_320[6]'(by decide +kernel),
     List.getElem_mem (by decide +kernel),64357018+50331648*t,?_⟩
    change 27672340367951794+21641687369515008*t=618809266+429981696*(64357018+50331648*t)
    omega

private def d40_19g : List Gate := [
    ⟨⟨119409678904974088114,93386641873154605056⟩,60,false⟩,
    ⟨⟨110689361472735154,86566749478060032⟩,42,true⟩]

private theorem d40_19 (u : ℕ) : Ready (108095079563218+84537841287168*u) := by
  refine chain (f:=⟨108095079563218,84537841287168⟩) (j:=32) (gs:=d40_19g) (by decide +kernel) (by decide +kernel) ?_ u
  intro g mem t
  simp only [d40_19g,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl
  · change CheapSix (119409678904974088114+93386641873154605056*t)
    refine CheapSix.own ⟨by omega,_,.breplace243_67,Row314IndependentOwnOne.replace243_67[0]'(by decide +kernel),
     List.getElem_mem (by decide +kernel),772284232+603979776*t,?_⟩
    change 119409678904974088114+93386641873154605056*t=197340927922+154618822656*(772284232+603979776*t)
    omega
  · change CheapSix (110689361472735154+86566749478060032*t)
    refine CheapSix.own ⟨by omega,_,.breplace243_67,Row314IndependentOwnOne.replace243_67[27]'(by decide +kernel),
     List.getElem_mem (by decide +kernel),772284232+603979776*t,?_⟩
    change 110689361472735154+86566749478060032*t=182929330+143327232*(772284232+603979776*t)
    omega

theorem ready {b : ℕ} (hit : Family b) : Ready b := by
  cases hit with
  | d29_5 t => exact d29_5 t
  | d29_6 t => exact d29_6 t
  | d29_9 t => exact d29_9 t
  | d29_10 t => exact d29_10 t
  | d29_14 t => exact d29_14 t
  | d29_15 t => exact d29_15 t
  | d29_16 t => exact d29_16 t
  | d29_17 t => exact d29_17 t
  | d40_5 t => exact d40_5 t
  | d40_6 t => exact d40_6 t
  | d40_7 t => exact d40_7 t
  | d40_8 t => exact d40_8 t
  | d40_9 t => exact d40_9 t
  | d40_10 t => exact d40_10 t
  | d40_16 t => exact d40_16 t
  | d40_19 t => exact d40_19 t

theorem retained {b} (m : Family b) : Row314RequestedPromotion.Buyer b := by
  have paid := Row314PromotionSources.eligible (Row314PromotionFamilies.listed m)
    (Row314PromotionPaths.ready m)
  refine ⟨paid.one,paid.direct,paid.interior,?_,ready m⟩
  intro a low edge
  have prior := paid.funding a (Row314RequestedPromotion.subset low) edge
  exact ⟨low,prior.2⟩

theorem outside {h} (cb : Row314RequestedPromotion.Callback h) :
    ¬Family (Row314CommonRank.parent h) :=
  fun m => Row314RequestedPromotion.outside cb (Row314PromotionFamilies.unmarked m) (retained m)

#print axioms ready
#print axioms retained
#print axioms outside
end CollatzConjecture.Row314RequestedPaths
