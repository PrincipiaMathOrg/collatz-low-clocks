import Collatz.Community.Ledger.TriplingLowerFirstHeightOneSandwich

/-! The height-48 sign reduces to one original-budget comparison on its
cofactor progression. -/

namespace CollatzConjecture.TriplingLowerFirstHeightFortyEight
open TriplingAffineRoute
open private join from Collatz.Community.Ledger.TriplingLowerFirstShortTwo
open private buy terminal upper from Collatz.Community.Ledger.TriplingLowerFirstShortCofactor
open private residue from Collatz.Community.Ledger.TriplingLowerFirstShortCrest
open private geometry from Collatz.Community.Ledger.TriplingLowerFirstTernaryReturn

private abbrev axis0 : Form := (3112932200442425678379665882473155243178003,3178828148885691643853424575651009708163072)

private abbrev axis1 : Form := (9972630940968142029223138601028501733638127,10183736076581554138340975898850720066043904)

private abbrev axis2 : Form := (2431567568803500833810487291092048934202627,2483040084371755194295724852602479493251072)

private abbrev axis3 : Form := (6924268584600594171280645450023842472787949,7070844615261756002506185224793779494453248)

private abbrev axis4 : Form := (769363176066732685697849494447093608087550,785649401695750666945131691643753277161472)

private abbrev axis5 : Form := (5497053312106694411269734314211412524300307,6357656297771383287706849151302019416326144)

private abbrev axis6 : Form := (17610432998404307632978870525166541783171055,20367472153163108276681951797701440132087808)

private abbrev axis7 : Form := (4293847632082317229532280930543908554140931,4966080168743510388591449705204958986502144)

private abbrev axis8 : Form := (12227402046046911173160284368619177093627885,14141689230523512005012370449587558988906496)

private abbrev axis9 : Form := (1358600227338545685906698263179908565958654,1571298803391501333890263383287506554322944)

private abbrev axis10 : Form := (4702346274885271500306378170298660097259539,6357656297771383287706849151302019416326144)

private abbrev axis11 : Form := (4648751507658432076681661361075880986673150,6285195213566005335561053533150026217291776)

private abbrev axis12 : Form := (27238778365186125449306609537553990156235,36827315704488312513053048045800934866944)

private abbrev axis13 : Form := (3673087610989378430958349717393288680828167,4966080168743510388591449705204958986502144)

private abbrev axis14 : Form := (41838763568925888690134952249682928880058349,56566756922094048020049481798350235955625984)

private abbrev axis15 : Form := (1523518125999579856452953594647650389096467,6357656297771383287706849151302019416326144)

private abbrev axis16 : Form := (13711663133996218708076582351828853501868202,57218906679942449589361642361718174746935296)

private abbrev axis17 : Form := (30128166065909660247238584269155195682815,125725136747920421460999702454947161309184)

private abbrev axis18 : Form := (54802814822159526097018141207,228692691503821008993326727168)

private abbrev axis19 : Form := (2318225163221002767416309738560402816137235,12715312595542766575413698302604038832652288)

private abbrev axis20 : Form := (2291803302571180075846266286144621155188734,12570390427132010671122107066300052434583552)

private abbrev axis21 : Form := (716309502490620514529117923062868606975,3928910523372513170656240701717098790912)

private abbrev axis22 : Form := (1810807547710562035236556077941429060889863,9932160337487020777182899410409917973004288)

private abbrev axis23 : Form := (20626229723140620682616396575301590396698605,113133513844188096040098963596700471911251968)

private abbrev axis24 : Form := (7086467386549540233196446602036917378381843,12715312595542766575413698302604038832652288)

private abbrev axis25 : Form := (22702301036695084702149358474591901816193007,40734944306326216553363903595402880264175616)

private abbrev axis26 : Form := (5535367674268194826680143356845148300766467,9932160337487020777182899410409917973004288)

private abbrev axis27 : Form := (15762824353677789174413376981016066840854509,28283378461047024010024740899175117977812992)

private abbrev axis28 : Form := (1751424928186421019379264109001785204539390,3142597606783002667780526766575013108645888)

private abbrev axis29 : Form := (728811088778156945489597450734897962055699,12715312595542766575413698302604038832652288)

private abbrev axis30 : Form := (720504499179678741956002902857114600865790,12570390427132010671122107066300052434583552)

private abbrev axis31 : Form := (16886824199523720514593818035713623457739,294618525635906500104424384366407478935552)

private abbrev axis32 : Form := (569287505524684438088693651640189314264327,9932160337487020777182899410409917973004288)

private abbrev axis33 : Form := (6484540492617108677604026125714031407792109,113133513844188096040098963596700471911251968)

private abbrev axis34 : Form := (10265295535435231877049871177687927086544915,25430625191085533150827396605208077665304576)

private abbrev axis35 : Form := (10148297319528686745297583202582153926803454,25140780854264021342244214132600104869167104)

private abbrev axis36 : Form := (237850718426453595592912106310519232659403,589237051271813000208848768732814957871104)

private abbrev axis37 : Form := (8018407758639950020975868209447627794017543,19864320674974041554365798820819835946008576)

private abbrev axis38 : Form := (91334675875758180707678248823239385341231085,226267027688376192080197927193400943822503936)

private abbrev axis39 : Form := (8675881460992386055123158889862422232463379,25430625191085533150827396605208077665304576)

private abbrev axis40 : Form := (78082933148931474496108430008761800092170410,228875626719769798357446569446872698987741184)

private abbrev axis41 : Form := (171568944907320134390863249530970752155647,502900546991681685843998809819788645236736)

private abbrev axis42 : Form := (312082092763958161214510709271,914770766015284035973306908672)

private abbrev axis43 : Form := (46821819247620685781364253797674538730420243,50861250382171066301654793210416155330609152)

private abbrev axis44 : Form := (46288169797533217424773641018194804676231166,50281561708528042684488428265200209738334208)

private abbrev axis45 : Form := (964336870781942029682784187879058430754756,1047532535594334222593508922191671036215296)

private abbrev axis46 : Form := (36573368728915134755376704014376141966404871,39728641349948083108731597641639671892017152)

private abbrev axis47 : Form := (416593528177798956822962769163753242086080493,452534055376752384160395854386801887645007872)

private abbrev axis48 : Form := (22980608130977998452463569480291965919197203,50861250382171066301654793210416155330609152)

private abbrev axis49 : Form := (73620981419602855393854237968845502146412527,162939777225304866213455614381611521056702464)

private abbrev axis50 : Form := (473305994722097862842076880601712632528895,1047532535594334222593508922191671036215296)

private abbrev axis51 : Form := (51117047429986569186944303104984964313120749,113133513844188096040098963596700471911251968)

private abbrev axis52 : Form := (5679671936665174354104922567220551590346750,12570390427132010671122107066300052434583552)

private abbrev axis53 : Form := (99272483704234597904945759295916198915110931,101722500764342132603309586420832310661218304)

private abbrev axis54 : Form := (98141030309452761443152332666682520968888318,100563123417056085368976856530400419476668416)

private abbrev axis55 : Form := (575045099469449774080970699218842896302027,589237051271813000208848768732814957871104)

private abbrev axis56 : Form := (77543530121049095461256164082317053605047559,79457282699896166217463195283279343784034304)

private abbrev axis57 : Form := (883269272785074852988370994000142688719994861,905068110753504768320791708773603775290015744)

private abbrev axis58 : Form := (48411233322063531603290966085500043584501779,101722500764342132603309586420832310661218304)

private abbrev axis59 : Form := (47859468600924718758663904401482311230554110,100563123417056085368976856530400419476668416)

private abbrev axis60 : Form := (239337762395455692130527847468597627584511,502900546991681685843998809819788645236736)

private abbrev axis61 : Form := (37814888771101012352524566440677381713030407,79457282699896166217463195283279343784034304)

private abbrev axis62 : Form := (430735217408322468827975139613340801074986989,905068110753504768320791708773603775290015744)

private abbrev axis63 : Form := (3907639237663848589343022026385907670218771,12715312595542766575413698302604038832652288)

private abbrev axis64 : Form := (3863102105962681409736529669432127709511678,12570390427132010671122107066300052434583552)

private abbrev axis65 : Form := (3052327589896439632384418504242668807515399,9932160337487020777182899410409917973004288)

private abbrev axis66 : Form := (1207423317912184660861148010777505955839,3928910523372513170656240701717098790912)

private abbrev axis67 : Form := (26827097958074176456503678259945331316007,87294377966194518549459076849305919684608)

private abbrev axis68 : Form := (34767918953664132687628767024889149385605101,113133513844188096040098963596700471911251968)

private abbrev axis69 : Form := (5364513478892458660887283394777314172029660,17455927136175424851782794958953454680082898)

private abbrev axis70 : Form := (5364513478892458660887283394777314172029659,17455927136175424851782794958953454680082898)

private abbrev axis71 : Form := (16093540436677375982661850184331942516088979,52367781408526274555348384876860364040248694)

private abbrev axis72 : Form := (48280621310032127947985550552995827548266939,157103344225578823666045154630581092120746082)

private abbrev axis73 : Form := (21391194056535152630536857192466461065115667,50861250382171066301654793210416155330609152)

private abbrev axis74 : Form := (68529113381312078324683750019420142113390575,162939777225304866213455614381611521056702464)

private abbrev axis75 : Form := (6609675287549390270513478975638516793343,15715642093490052682624962806868395163648)

private abbrev axis76 : Form := (132148859810101505244398819085022414607146397,314206688451157647332090309261162184241492164)

private abbrev axis77 : Form := (14683206645566833916044313231669157178571822,34911854272350849703565589917906909360165796)

private theorem link0 {P : ℕ→Prop} (hp : ∀ n,P n↔P (shortcutStep n)) (n : ℕ) :
    P (value axis1 n) ↔ P (value axis3 n) :=
  join hp axis1 axis3 108 52 (by decide) n

private theorem link1 {P : ℕ→Prop} (hp : ∀ n,P n↔P (shortcutStep n)) (n : ℕ) :
    P (value axis4 n) ↔ P (value axis2 n) :=
  join hp axis4 axis2 50 58 (by decide) n

private theorem link2 {P : ℕ→Prop} (hp : ∀ n,P n↔P (shortcutStep n)) (n : ℕ) :
    P (value axis6 n) ↔ P (value axis8 n) :=
  join hp axis6 axis8 109 53 (by decide) n

private theorem link3 {P : ℕ→Prop} (hp : ∀ n,P n↔P (shortcutStep n)) (n : ℕ) :
    P (value axis9 n) ↔ P (value axis7 n) :=
  join hp axis9 axis7 50 58 (by decide) n

private theorem link4 {P : ℕ→Prop} (hp : ∀ n,P n↔P (shortcutStep n)) (n : ℕ) :
    P (value axis13 n) ↔ P (value axis11 n) :=
  join hp axis13 axis11 6 0 (by decide) n

private theorem link5 {P : ℕ→Prop} (hp : ∀ n,P n↔P (shortcutStep n)) (n : ℕ) :
    P (value axis14 n) ↔ P (value axis12 n) :=
  join hp axis14 axis12 55 46 (by decide) n

private theorem link6 {P : ℕ→Prop} (hp : ∀ n,P n↔P (shortcutStep n)) (n : ℕ) :
    P (value axis15 n) ↔ P (value axis17 n) :=
  join hp axis15 axis17 120 108 (by decide) n

private theorem link7 {P : ℕ→Prop} (hp : ∀ n,P n↔P (shortcutStep n)) (n : ℕ) :
    P (value axis16 n) ↔ P (value axis18 n) :=
  join hp axis16 axis18 51 0 (by decide) n

private theorem link8 {P : ℕ→Prop} (hp : ∀ n,P n↔P (shortcutStep n)) (n : ℕ) :
    P (value axis22 n) ↔ P (value axis20 n) :=
  join hp axis22 axis20 6 0 (by decide) n

private theorem link9 {P : ℕ→Prop} (hp : ∀ n,P n↔P (shortcutStep n)) (n : ℕ) :
    P (value axis23 n) ↔ P (value axis21 n) :=
  join hp axis23 axis21 56 103 (by decide) n

private theorem link10 {P : ℕ→Prop} (hp : ∀ n,P n↔P (shortcutStep n)) (n : ℕ) :
    P (value axis25 n) ↔ P (value axis27 n) :=
  join hp axis25 axis27 110 54 (by decide) n

private theorem link11 {P : ℕ→Prop} (hp : ∀ n,P n↔P (shortcutStep n)) (n : ℕ) :
    P (value axis28 n) ↔ P (value axis26 n) :=
  join hp axis28 axis26 50 58 (by decide) n

private theorem link12 {P : ℕ→Prop} (hp : ∀ n,P n↔P (shortcutStep n)) (n : ℕ) :
    P (value axis32 n) ↔ P (value axis30 n) :=
  join hp axis32 axis30 6 0 (by decide) n

private theorem link13 {P : ℕ→Prop} (hp : ∀ n,P n↔P (shortcutStep n)) (n : ℕ) :
    P (value axis33 n) ↔ P (value axis31 n) :=
  join hp axis33 axis31 56 49 (by decide) n

private theorem link14 {P : ℕ→Prop} (hp : ∀ n,P n↔P (shortcutStep n)) (n : ℕ) :
    P (value axis37 n) ↔ P (value axis35 n) :=
  join hp axis37 axis35 6 0 (by decide) n

private theorem link15 {P : ℕ→Prop} (hp : ∀ n,P n↔P (shortcutStep n)) (n : ℕ) :
    P (value axis38 n) ↔ P (value axis36 n) :=
  join hp axis38 axis36 57 50 (by decide) n

private theorem link16 {P : ℕ→Prop} (hp : ∀ n,P n↔P (shortcutStep n)) (n : ℕ) :
    P (value axis39 n) ↔ P (value axis41 n) :=
  join hp axis39 axis41 122 110 (by decide) n

private theorem link17 {P : ℕ→Prop} (hp : ∀ n,P n↔P (shortcutStep n)) (n : ℕ) :
    P (value axis40 n) ↔ P (value axis42 n) :=
  join hp axis40 axis42 51 0 (by decide) n

private theorem link18 {P : ℕ→Prop} (hp : ∀ n,P n↔P (shortcutStep n)) (n : ℕ) :
    P (value axis46 n) ↔ P (value axis44 n) :=
  join hp axis46 axis44 6 0 (by decide) n

private theorem link19 {P : ℕ→Prop} (hp : ∀ n,P n↔P (shortcutStep n)) (n : ℕ) :
    P (value axis47 n) ↔ P (value axis45 n) :=
  join hp axis47 axis45 58 54 (by decide) n

private theorem link20 {P : ℕ→Prop} (hp : ∀ n,P n↔P (shortcutStep n)) (n : ℕ) :
    P (value axis49 n) ↔ P (value axis51 n) :=
  join hp axis49 axis51 112 56 (by decide) n

private theorem link21 {P : ℕ→Prop} (hp : ∀ n,P n↔P (shortcutStep n)) (n : ℕ) :
    P (value axis52 n) ↔ P (value axis50 n) :=
  join hp axis52 axis50 56 54 (by decide) n

private theorem link22 {P : ℕ→Prop} (hp : ∀ n,P n↔P (shortcutStep n)) (n : ℕ) :
    P (value axis56 n) ↔ P (value axis54 n) :=
  join hp axis56 axis54 6 0 (by decide) n

private theorem link23 {P : ℕ→Prop} (hp : ∀ n,P n↔P (shortcutStep n)) (n : ℕ) :
    P (value axis57 n) ↔ P (value axis55 n) :=
  join hp axis57 axis55 59 50 (by decide) n

private theorem link24 {P : ℕ→Prop} (hp : ∀ n,P n↔P (shortcutStep n)) (n : ℕ) :
    P (value axis61 n) ↔ P (value axis59 n) :=
  join hp axis61 axis59 6 0 (by decide) n

private theorem link25 {P : ℕ→Prop} (hp : ∀ n,P n↔P (shortcutStep n)) (n : ℕ) :
    P (value axis62 n) ↔ P (value axis60 n) :=
  join hp axis62 axis60 59 110 (by decide) n

private theorem link26 {P : ℕ→Prop} (hp : ∀ n,P n↔P (shortcutStep n)) (n : ℕ) :
    P (value axis65 n) ↔ P (value axis64 n) :=
  join hp axis65 axis64 6 0 (by decide) n

private theorem link27 {P : ℕ→Prop} (hp : ∀ n,P n↔P (shortcutStep n)) (n : ℕ) :
    P (value axis68 n) ↔ P (value axis71 n) :=
  join hp axis68 axis71 55 0 (by decide) n

private theorem link28 {P : ℕ→Prop} (hp : ∀ n,P n↔P (shortcutStep n)) (n : ℕ) :
    P (value axis70 n) ↔ P (value axis66 n) :=
  join hp axis70 axis66 1 103 (by decide) n

private theorem link29 {P : ℕ→Prop} (hp : ∀ n,P n↔P (shortcutStep n)) (n : ℕ) :
    P (value axis72 n) ↔ P (value axis67 n) :=
  join hp axis72 axis67 0 51 (by decide) n

private theorem link30 {P : ℕ→Prop} (hp : ∀ n,P n↔P (shortcutStep n)) (n : ℕ) :
    P (value axis74 n) ↔ P (value axis76 n) :=
  join hp axis74 axis76 110 0 (by decide) n

private theorem link31 {P : ℕ→Prop} (hp : ∀ n,P n↔P (shortcutStep n)) (n : ℕ) :
    P (value axis77 n) ↔ P (value axis75 n) :=
  join hp axis77 axis75 0 103 (by decide) n

private theorem gate0 {P : ℕ→Prop} {W : ℕ→ℕ} (hw : TriplingRaisedWeightCompatible W) (n : ℕ)
    (below : TriplingAgreementBelowWith W P (value axis0 n)) :
    P (value axis4 n) ↔ P (value (upper axis4) n) :=
  buy hw axis0 axis4 (by decide) n below

private theorem gate1 {P : ℕ→Prop} {W : ℕ→ℕ} (hw : TriplingRaisedWeightCompatible W) (n : ℕ)
    (below : TriplingAgreementBelowWith W P (value axis5 n)) :
    P (value axis9 n) ↔ P (value (upper axis9) n) :=
  buy hw axis5 axis9 (by decide) n below

private theorem gate2 {P : ℕ→Prop} {W : ℕ→ℕ} (hw : TriplingRaisedWeightCompatible W) (n : ℕ)
    (below : TriplingAgreementBelowWith W P (value axis10 n)) :
    P (value axis11 n) ↔ P (value (upper axis11) n) :=
  buy hw axis10 axis11 (by decide) n below

private theorem gate3 {P : ℕ→Prop} {W : ℕ→ℕ} (hw : TriplingRaisedWeightCompatible W) (n : ℕ)
    (below : TriplingAgreementBelowWith W P (value axis19 n)) :
    P (value axis20 n) ↔ P (value (upper axis20) n) :=
  buy hw axis19 axis20 (by decide) n below

private theorem gate4 {P : ℕ→Prop} {W : ℕ→ℕ} (hw : TriplingRaisedWeightCompatible W) (n : ℕ)
    (below : TriplingAgreementBelowWith W P (value axis24 n)) :
    P (value axis28 n) ↔ P (value (upper axis28) n) :=
  buy hw axis24 axis28 (by decide) n below

private theorem gate5 {P : ℕ→Prop} {W : ℕ→ℕ} (hw : TriplingRaisedWeightCompatible W) (n : ℕ)
    (below : TriplingAgreementBelowWith W P (value axis29 n)) :
    P (value axis30 n) ↔ P (value (upper axis30) n) :=
  buy hw axis29 axis30 (by decide) n below

private theorem gate6 {P : ℕ→Prop} {W : ℕ→ℕ} (hw : TriplingRaisedWeightCompatible W) (n : ℕ)
    (below : TriplingAgreementBelowWith W P (value axis34 n)) :
    P (value axis35 n) ↔ P (value (upper axis35) n) :=
  buy hw axis34 axis35 (by decide) n below

private theorem gate7 {P : ℕ→Prop} {W : ℕ→ℕ} (hw : TriplingRaisedWeightCompatible W) (n : ℕ)
    (below : TriplingAgreementBelowWith W P (value axis43 n)) :
    P (value axis44 n) ↔ P (value (upper axis44) n) :=
  buy hw axis43 axis44 (by decide) n below

private theorem gate8 {P : ℕ→Prop} {W : ℕ→ℕ} (hw : TriplingRaisedWeightCompatible W) (n : ℕ)
    (below : TriplingAgreementBelowWith W P (value axis48 n)) :
    P (value axis52 n) ↔ P (value (upper axis52) n) :=
  buy hw axis48 axis52 (by decide) n below

private theorem gate9 {P : ℕ→Prop} {W : ℕ→ℕ} (hw : TriplingRaisedWeightCompatible W) (n : ℕ)
    (below : TriplingAgreementBelowWith W P (value axis53 n)) :
    P (value axis54 n) ↔ P (value (upper axis54) n) :=
  buy hw axis53 axis54 (by decide) n below

private theorem gate10 {P : ℕ→Prop} {W : ℕ→ℕ} (hw : TriplingRaisedWeightCompatible W) (n : ℕ)
    (below : TriplingAgreementBelowWith W P (value axis58 n)) :
    P (value axis59 n) ↔ P (value (upper axis59) n) :=
  buy hw axis58 axis59 (by decide) n below

private theorem gate11 {P : ℕ→Prop} {W : ℕ→ℕ} (hw : TriplingRaisedWeightCompatible W) (n : ℕ)
    (below : TriplingAgreementBelowWith W P (value axis63 n)) :
    P (value axis64 n) ↔ P (value (upper axis64) n) :=
  buy hw axis63 axis64 (by decide) n below

private theorem payment0 {P : ℕ→Prop} (hp : ∀ n,P n↔P (shortcutStep n)) {W : ℕ→ℕ} (hw : TriplingRaisedWeightCompatible W) (n : ℕ)
    (below : TriplingAgreementBelowWith W P (value axis10 n)) : P (value axis12 n) ↔ P 1 :=
  terminal hp hw axis10 axis12 (by decide) n below

private theorem payment1 {P : ℕ→Prop} (hp : ∀ n,P n↔P (shortcutStep n)) {W : ℕ→ℕ} (hw : TriplingRaisedWeightCompatible W) (n : ℕ)
    (below : TriplingAgreementBelowWith W P (value axis15 n)) : P (value axis17 n) ↔ P 1 :=
  terminal hp hw axis15 axis17 (by decide) n below

private theorem payment2 {P : ℕ→Prop} (hp : ∀ n,P n↔P (shortcutStep n)) {W : ℕ→ℕ} (hw : TriplingRaisedWeightCompatible W) (n : ℕ)
    (below : TriplingAgreementBelowWith W P (value axis15 n)) : P (value axis18 n) ↔ P 1 :=
  terminal hp hw axis15 axis18 (by decide) n below

private theorem payment3 {P : ℕ→Prop} (hp : ∀ n,P n↔P (shortcutStep n)) {W : ℕ→ℕ} (hw : TriplingRaisedWeightCompatible W) (n : ℕ)
    (below : TriplingAgreementBelowWith W P (value axis19 n)) : P (value axis21 n) ↔ P 1 :=
  terminal hp hw axis19 axis21 (by decide) n below

private theorem payment4 {P : ℕ→Prop} (hp : ∀ n,P n↔P (shortcutStep n)) {W : ℕ→ℕ} (hw : TriplingRaisedWeightCompatible W) (n : ℕ)
    (below : TriplingAgreementBelowWith W P (value axis29 n)) : P (value axis31 n) ↔ P 1 :=
  terminal hp hw axis29 axis31 (by decide) n below

private theorem payment5 {P : ℕ→Prop} (hp : ∀ n,P n↔P (shortcutStep n)) {W : ℕ→ℕ} (hw : TriplingRaisedWeightCompatible W) (n : ℕ)
    (below : TriplingAgreementBelowWith W P (value axis34 n)) : P (value axis36 n) ↔ P 1 :=
  terminal hp hw axis34 axis36 (by decide) n below

private theorem payment6 {P : ℕ→Prop} (hp : ∀ n,P n↔P (shortcutStep n)) {W : ℕ→ℕ} (hw : TriplingRaisedWeightCompatible W) (n : ℕ)
    (below : TriplingAgreementBelowWith W P (value axis39 n)) : P (value axis41 n) ↔ P 1 :=
  terminal hp hw axis39 axis41 (by decide) n below

private theorem payment7 {P : ℕ→Prop} (hp : ∀ n,P n↔P (shortcutStep n)) {W : ℕ→ℕ} (hw : TriplingRaisedWeightCompatible W) (n : ℕ)
    (below : TriplingAgreementBelowWith W P (value axis39 n)) : P (value axis42 n) ↔ P 1 :=
  terminal hp hw axis39 axis42 (by decide) n below

private theorem payment8 {P : ℕ→Prop} (hp : ∀ n,P n↔P (shortcutStep n)) {W : ℕ→ℕ} (hw : TriplingRaisedWeightCompatible W) (n : ℕ)
    (below : TriplingAgreementBelowWith W P (value axis43 n)) : P (value axis45 n) ↔ P 1 :=
  terminal hp hw axis43 axis45 (by decide) n below

private theorem payment9 {P : ℕ→Prop} (hp : ∀ n,P n↔P (shortcutStep n)) {W : ℕ→ℕ} (hw : TriplingRaisedWeightCompatible W) (n : ℕ)
    (below : TriplingAgreementBelowWith W P (value axis48 n)) : P (value axis50 n) ↔ P 1 :=
  terminal hp hw axis48 axis50 (by decide) n below

private theorem payment10 {P : ℕ→Prop} (hp : ∀ n,P n↔P (shortcutStep n)) {W : ℕ→ℕ} (hw : TriplingRaisedWeightCompatible W) (n : ℕ)
    (below : TriplingAgreementBelowWith W P (value axis53 n)) : P (value axis55 n) ↔ P 1 :=
  terminal hp hw axis53 axis55 (by decide) n below

private theorem payment11 {P : ℕ→Prop} (hp : ∀ n,P n↔P (shortcutStep n)) {W : ℕ→ℕ} (hw : TriplingRaisedWeightCompatible W) (n : ℕ)
    (below : TriplingAgreementBelowWith W P (value axis58 n)) : P (value axis60 n) ↔ P 1 :=
  terminal hp hw axis58 axis60 (by decide) n below

private theorem payment12 {P : ℕ→Prop} (hp : ∀ n,P n↔P (shortcutStep n)) {W : ℕ→ℕ} (hw : TriplingRaisedWeightCompatible W) (n : ℕ)
    (below : TriplingAgreementBelowWith W P (value axis63 n)) : P (value axis66 n) ↔ P 1 :=
  terminal hp hw axis63 axis66 (by decide) n below

private theorem payment13 {P : ℕ→Prop} (hp : ∀ n,P n↔P (shortcutStep n)) {W : ℕ→ℕ} (hw : TriplingRaisedWeightCompatible W) (n : ℕ)
    (below : TriplingAgreementBelowWith W P (value axis63 n)) : P (value axis67 n) ↔ P 1 :=
  terminal hp hw axis63 axis67 (by decide) n below

private theorem payment14 {P : ℕ→Prop} (hp : ∀ n,P n↔P (shortcutStep n)) {W : ℕ→ℕ} (hw : TriplingRaisedWeightCompatible W) (n : ℕ)
    (below : TriplingAgreementBelowWith W P (value axis73 n)) : P (value axis75 n) ↔ P 1 :=
  terminal hp hw axis73 axis75 (by decide) n below

private def Sector (m r : ℕ) : Prop := ∀ {P : ℕ→Prop} {W : ℕ→ℕ},
    (∀ n,P n↔P (shortcutStep n)) → TriplingRaisedWeightCompatible W →
    ∀ {k v B c Y u : ℕ}, v=935833603+1549681956*k → 2048*(2^40*v)=81*B+509 →
    512*c=3^31*v+35 → 65536*Y=3^36*v+18745 → Y=2^48*u → u%m=r →
    TriplingAgreementBelowWith W P B →
    ((∀ t : ℕ, 64*t+19=3^36*u → t%4=2 → (P t↔P (9*t-1))) → (P B↔P (9*B-1)))

private theorem labels {P : ℕ→Prop} {W : ℕ→ℕ} (hp : ∀ n,P n↔P (shortcutStep n))
    (hw : TriplingRaisedWeightCompatible W) {k v B c : ℕ}
    (physical : v=935833603+1549681956*k) (parent : 2048*(2^40*v)=81*B+509)
    (cv : 512*c=3^31*v+35) (below : TriplingAgreementBelowWith W P B) :
    (P (18*c-5)↔P 1) ∧ ((P B↔P (9*B-1))↔(P (18*c-1)↔P 1)) ∧
    ((P B↔P (9*B-1))↔(P (81*(2^40*v)-17)↔P 1)) := by
  obtain ⟨_,_,lo,_,_,hi⟩:=TriplingLowerFirstSmallGap.transfer hp hw physical parent cv below
  have tr : (2^40*v)%729=1 := by
    rw [physical,Nat.mul_add,←Nat.mul_assoc,Nat.add_mod,Nat.mul_mod (2^40*1549681956)]
    norm_num
  refine ⟨lo,hi.trans ⟨fun e=>e.symm.trans lo,fun e=>lo.trans e.symm⟩,?_⟩
  exact geometry hp hw tr (show 16∣2^40*v from ⟨2^36*v,by ring⟩) parent (le_refl B) below


private theorem sector16_7 : Sector 16 7 := by
  intro P W hp hw k v B c Y u phy par cv axis fac ur below reduce
  have up : u=7+16*(u/16) := by rw [←ur];exact (Nat.mod_add_div _ _).symm
  have lin : 58149737003040059690390169*k+35115868553438286631605099=73786976294838206464*(u/16) := by
    linarith only [phy,axis,fac,up]
  have kr : k%73786976294838206464=72257399180890235741 := residue (r:=72257399180890235741) (by decide) lin (by decide)
  let n:=k/73786976294838206464
  have kk : k=72257399180890235741+73786976294838206464*n := by rw [←kr];exact (Nat.mod_add_div _ _).symm
  clear_value n





  have bb : B=value axis0 n := by dsimp only [axis0,value];linarith only [phy,par,kk]
  have bd : TriplingAgreementBelowWith W P (value axis0 n) := bb ▸ below
  have eq_lo : 18*c-5=value axis2 n := by
    apply Nat.sub_eq_of_eq_add
    dsimp only [axis2,value]
    linarith only [phy,cv,kk]
  have eq_big : 81*(2^40*v)-17=value axis1 n := by
    apply Nat.sub_eq_of_eq_add
    dsimp only [axis1,value]
    linarith only [phy,kk]
  have route0 : P (value axis1 n)↔P (value axis2 n) :=
    (link0 hp n).trans ((gate0 hw n bd).symm.trans ((link1 hp n)))
  have mid:=(labels hp hw phy par cv below).1
  rw [eq_lo] at mid
  have answer:=(labels hp hw phy par cv below).2.2
  rw [eq_big] at answer
  exact answer.mpr (route0.trans mid)

private theorem sector32_19 : Sector 32 19 := by
  intro P W hp hw k v B c Y u phy par cv axis fac ur below reduce
  have up : u=19+32*(u/32) := by rw [←ur];exact (Nat.mod_add_div _ _).symm
  have lin : 58149737003040059690390169*k+35115813213206065502950251=147573952589676412928*(u/32) := by
    linarith only [phy,axis,fac,up]
  have kr : k%147573952589676412928=127597631402018890589 := residue (r:=127597631402018890589) (by decide) lin (by decide)
  let n:=k/147573952589676412928
  have kk : k=127597631402018890589+147573952589676412928*n := by rw [←kr];exact (Nat.mod_add_div _ _).symm
  clear_value n





  have bb : B=value axis5 n := by dsimp only [axis5,value];linarith only [phy,par,kk]
  have bd : TriplingAgreementBelowWith W P (value axis5 n) := bb ▸ below
  have eq_lo : 18*c-5=value axis7 n := by
    apply Nat.sub_eq_of_eq_add
    dsimp only [axis7,value]
    linarith only [phy,cv,kk]
  have eq_big : 81*(2^40*v)-17=value axis6 n := by
    apply Nat.sub_eq_of_eq_add
    dsimp only [axis6,value]
    linarith only [phy,kk]
  have route0 : P (value axis6 n)↔P (value axis7 n) :=
    (link2 hp n).trans ((gate1 hw n bd).symm.trans ((link3 hp n)))
  have mid:=(labels hp hw phy par cv below).1
  rw [eq_lo] at mid
  have answer:=(labels hp hw phy par cv below).2.2
  rw [eq_big] at answer
  exact answer.mpr (route0.trans mid)

private theorem sector32_15 : Sector 32 15 := by
  intro P W hp hw k v B c Y u phy par cv axis fac ur below reduce
  have up : u=15+32*(u/32) := by rw [←ur];exact (Nat.mod_add_div _ _).symm
  have lin : 58149737003040059690390169*k+35115831659950139212501867=147573952589676412928*(u/32) := by
    linarith only [phy,axis,fac,up]
  have kr : k%147573952589676412928=109150887328309338973 := residue (r:=109150887328309338973) (by decide) lin (by decide)
  let n:=k/147573952589676412928
  have kk : k=109150887328309338973+147573952589676412928*n := by rw [←kr];exact (Nat.mod_add_div _ _).symm
  clear_value n





  have bb : B=value axis10 n := by dsimp only [axis10,value];linarith only [phy,par,kk]
  have bd : TriplingAgreementBelowWith W P (value axis10 n) := bb ▸ below
  have eq_hi : 18*c-1=value axis13 n := by
    apply Nat.sub_eq_of_eq_add
    dsimp only [axis13,value]
    linarith only [phy,cv,kk]
  have route0 : P (value axis13 n)↔P (value axis12 n) :=
    (link4 hp n).trans ((gate2 hw n bd).trans ((link5 hp n)))
  have mid:=payment0 hp hw n bd
  have answer:=(labels hp hw phy par cv below).2.1
  rw [eq_hi] at answer
  exact answer.mpr (route0.trans mid)

private theorem sector32_31 : Sector 32 31 := by
  intro P W hp hw k v B c Y u phy par cv axis fac ur below reduce
  have up : u=31+32*(u/32) := by rw [←ur];exact (Nat.mod_add_div _ _).symm
  have lin : 58149737003040059690390169*k+35115757872973844374295403=147573952589676412928*(u/32) := by
    linarith only [phy,axis,fac,up]
  have kr : k%147573952589676412928=35363911033471132509 := residue (r:=35363911033471132509) (by decide) lin (by decide)
  let n:=k/147573952589676412928
  have kk : k=35363911033471132509+147573952589676412928*n := by rw [←kr];exact (Nat.mod_add_div _ _).symm
  clear_value n




  have bb : B=value axis15 n := by dsimp only [axis15,value];linarith only [phy,par,kk]
  have bd : TriplingAgreementBelowWith W P (value axis15 n) := bb ▸ below
  have route0 : P (value axis15 n)↔P (value axis17 n) :=
    (link6 hp n)
  have mid:=payment1 hp hw n bd
  have qu : 9*B-1=value axis16 n := by
    apply Nat.sub_eq_of_eq_add
    rw [bb];dsimp only [axis15,axis16,value];ring
  have rhs:=(link7 hp n).trans
    (payment2 hp hw n bd)
  rw [qu,bb]
  exact (route0.trans mid).trans rhs.symm

private theorem sector64_3 : Sector 64 3 := by
  intro P W hp hw k v B c Y u phy par cv axis fac ur below reduce
  have up : u=3+64*(u/64) := by rw [←ur];exact (Nat.mod_add_div _ _).symm
  have lin : 58149737003040059690390169*k+35115887000182360341156715=295147905179352825856*(u/64) := by
    linarith only [phy,axis,fac,up]
  have kr : k%295147905179352825856=53810655107180684125 := residue (r:=53810655107180684125) (by decide) lin (by decide)
  let n:=k/295147905179352825856
  have kk : k=53810655107180684125+295147905179352825856*n := by rw [←kr];exact (Nat.mod_add_div _ _).symm
  clear_value n





  have bb : B=value axis19 n := by dsimp only [axis19,value];linarith only [phy,par,kk]
  have bd : TriplingAgreementBelowWith W P (value axis19 n) := bb ▸ below
  have eq_hi : 18*c-1=value axis22 n := by
    apply Nat.sub_eq_of_eq_add
    dsimp only [axis22,value]
    linarith only [phy,cv,kk]
  have route0 : P (value axis22 n)↔P (value axis21 n) :=
    (link8 hp n).trans ((gate3 hw n bd).trans ((link9 hp n)))
  have mid:=payment3 hp hw n bd
  have answer:=(labels hp hw phy par cv below).2.1
  rw [eq_hi] at answer
  exact answer.mpr (route0.trans mid)

private theorem sector64_27 : Sector 64 27 := by
  intro P W hp hw k v B c Y u phy par cv axis fac ur below reduce
  have up : u=27+64*(u/64) := by rw [←ur];exact (Nat.mod_add_div _ _).symm
  have lin : 58149737003040059690390169*k+35115776319717918083847019=295147905179352825856*(u/64) := by
    linarith only [phy,axis,fac,up]
  have kr : k%295147905179352825856=164491119549437993821 := residue (r:=164491119549437993821) (by decide) lin (by decide)
  let n:=k/295147905179352825856
  have kk : k=164491119549437993821+295147905179352825856*n := by rw [←kr];exact (Nat.mod_add_div _ _).symm
  clear_value n





  have bb : B=value axis24 n := by dsimp only [axis24,value];linarith only [phy,par,kk]
  have bd : TriplingAgreementBelowWith W P (value axis24 n) := bb ▸ below
  have eq_lo : 18*c-5=value axis26 n := by
    apply Nat.sub_eq_of_eq_add
    dsimp only [axis26,value]
    linarith only [phy,cv,kk]
  have eq_big : 81*(2^40*v)-17=value axis25 n := by
    apply Nat.sub_eq_of_eq_add
    dsimp only [axis25,value]
    linarith only [phy,kk]
  have route0 : P (value axis25 n)↔P (value axis26 n) :=
    (link10 hp n).trans ((gate4 hw n bd).symm.trans ((link11 hp n)))
  have mid:=(labels hp hw phy par cv below).1
  rw [eq_lo] at mid
  have answer:=(labels hp hw phy par cv below).2.2
  rw [eq_big] at answer
  exact answer.mpr (route0.trans mid)

private theorem sector64_59 : Sector 64 59 := by
  intro P W hp hw k v B c Y u phy par cv axis fac ur below reduce
  have up : u=59+64*(u/64) := by rw [←ur];exact (Nat.mod_add_div _ _).symm
  have lin : 58149737003040059690390169*k+35115628745765328407434091=295147905179352825856*(u/64) := by
    linarith only [phy,axis,fac,up]
  have kr : k%295147905179352825856=16917166959761580893 := residue (r:=16917166959761580893) (by decide) lin (by decide)
  let n:=k/295147905179352825856
  have kk : k=16917166959761580893+295147905179352825856*n := by rw [←kr];exact (Nat.mod_add_div _ _).symm
  clear_value n





  have bb : B=value axis29 n := by dsimp only [axis29,value];linarith only [phy,par,kk]
  have bd : TriplingAgreementBelowWith W P (value axis29 n) := bb ▸ below
  have eq_hi : 18*c-1=value axis32 n := by
    apply Nat.sub_eq_of_eq_add
    dsimp only [axis32,value]
    linarith only [phy,cv,kk]
  have route0 : P (value axis32 n)↔P (value axis31 n) :=
    (link12 hp n).trans ((gate5 hw n bd).trans ((link13 hp n)))
  have mid:=payment4 hp hw n bd
  have answer:=(labels hp hw phy par cv below).2.1
  rw [eq_hi] at answer
  exact answer.mpr (route0.trans mid)

private theorem sector128_43 : Sector 128 43 := by
  intro P W hp hw k v B c Y u phy par cv axis fac ur below reduce
  have up : u=43+128*(u/128) := by rw [←ur];exact (Nat.mod_add_div _ _).symm
  have lin : 58149737003040059690390169*k+35115702532741623245640555=590295810358705651712*(u/128) := by
    linarith only [phy,axis,fac,up]
  have kr : k%590295810358705651712=238278095844276200285 := residue (r:=238278095844276200285) (by decide) lin (by decide)
  let n:=k/590295810358705651712
  have kk : k=238278095844276200285+590295810358705651712*n := by rw [←kr];exact (Nat.mod_add_div _ _).symm
  clear_value n





  have bb : B=value axis34 n := by dsimp only [axis34,value];linarith only [phy,par,kk]
  have bd : TriplingAgreementBelowWith W P (value axis34 n) := bb ▸ below
  have eq_hi : 18*c-1=value axis37 n := by
    apply Nat.sub_eq_of_eq_add
    dsimp only [axis37,value]
    linarith only [phy,cv,kk]
  have route0 : P (value axis37 n)↔P (value axis36 n) :=
    (link14 hp n).trans ((gate6 hw n bd).trans ((link15 hp n)))
  have mid:=payment5 hp hw n bd
  have answer:=(labels hp hw phy par cv below).2.1
  rw [eq_hi] at answer
  exact answer.mpr (route0.trans mid)

private theorem sector128_99 : Sector 128 99 := by
  intro P W hp hw k v B c Y u phy par cv axis fac ur below reduce
  have up : u=99+128*(u/128) := by rw [←ur];exact (Nat.mod_add_div _ _).symm
  have lin : 58149737003040059690390169*k+35115444278324591311917931=590295810358705651712*(u/128) := by
    linarith only [phy,axis,fac,up]
  have kr : k%590295810358705651712=201384607696857097053 := residue (r:=201384607696857097053) (by decide) lin (by decide)
  let n:=k/590295810358705651712
  have kk : k=201384607696857097053+590295810358705651712*n := by rw [←kr];exact (Nat.mod_add_div _ _).symm
  clear_value n




  have bb : B=value axis39 n := by dsimp only [axis39,value];linarith only [phy,par,kk]
  have bd : TriplingAgreementBelowWith W P (value axis39 n) := bb ▸ below
  have route0 : P (value axis39 n)↔P (value axis41 n) :=
    (link16 hp n)
  have mid:=payment6 hp hw n bd
  have qu : 9*B-1=value axis40 n := by
    apply Nat.sub_eq_of_eq_add
    rw [bb];dsimp only [axis39,axis40,value];ring
  have rhs:=(link17 hp n).trans
    (payment7 hp hw n bd)
  rw [qu,bb]
  exact (route0.trans mid).trans rhs.symm

private theorem sector256_163 : Sector 256 163 := by
  intro P W hp hw k v B c Y u phy par cv axis fac ur below reduce
  have up : u=163+256*(u/256) := by rw [←ur];exact (Nat.mod_add_div _ _).symm
  have lin : 58149737003040059690390169*k+35115149130419411959092075=1180591620717411303424*(u/256) := by
    linarith only [phy,axis,fac,up]
  have kr : k%1180591620717411303424=1086828323234915574621 := residue (r:=1086828323234915574621) (by decide) lin (by decide)
  let n:=k/1180591620717411303424
  have kk : k=1086828323234915574621+1180591620717411303424*n := by rw [←kr];exact (Nat.mod_add_div _ _).symm
  clear_value n





  have bb : B=value axis43 n := by dsimp only [axis43,value];linarith only [phy,par,kk]
  have bd : TriplingAgreementBelowWith W P (value axis43 n) := bb ▸ below
  have eq_hi : 18*c-1=value axis46 n := by
    apply Nat.sub_eq_of_eq_add
    dsimp only [axis46,value]
    linarith only [phy,cv,kk]
  have route0 : P (value axis46 n)↔P (value axis45 n) :=
    (link18 hp n).trans ((gate7 hw n bd).trans ((link19 hp n)))
  have mid:=payment8 hp hw n bd
  have answer:=(labels hp hw phy par cv below).2.1
  rw [eq_hi] at answer
  exact answer.mpr (route0.trans mid)

private theorem sector256_235 : Sector 256 235 := by
  intro P W hp hw k v B c Y u phy par cv axis fac ur below reduce
  have up : u=235+256*(u/256) := by rw [←ur];exact (Nat.mod_add_div _ _).symm
  have lin : 58149737003040059690390169*k+35114817089026085187162987=1180591620717411303424*(u/256) := by
    linarith only [phy,axis,fac,up]
  have kr : k%1180591620717411303424=533426001023629026141 := residue (r:=533426001023629026141) (by decide) lin (by decide)
  let n:=k/1180591620717411303424
  have kk : k=533426001023629026141+1180591620717411303424*n := by rw [←kr];exact (Nat.mod_add_div _ _).symm
  clear_value n





  have bb : B=value axis48 n := by dsimp only [axis48,value];linarith only [phy,par,kk]
  have bd : TriplingAgreementBelowWith W P (value axis48 n) := bb ▸ below
  have eq_big : 81*(2^40*v)-17=value axis49 n := by
    apply Nat.sub_eq_of_eq_add
    dsimp only [axis49,value]
    linarith only [phy,kk]
  have route0 : P (value axis49 n)↔P (value axis50 n) :=
    (link20 hp n).trans ((gate8 hw n bd).symm.trans ((link21 hp n)))
  have mid:=payment9 hp hw n bd
  have answer:=(labels hp hw phy par cv below).2.2
  rw [eq_big] at answer
  exact answer.mpr (route0.trans mid)

private theorem sector512_363 : Sector 512 363 := by
  intro P W hp hw k v B c Y u phy par cv axis fac ur below reduce
  have up : u=363+512*(u/512) := by rw [←ur];exact (Nat.mod_add_div _ _).symm
  have lin : 58149737003040059690390169*k+35114226793215726481511275=2361183241434822606848*(u/512) := by
    linarith only [phy,axis,fac,up]
  have kr : k%2361183241434822606848=2304313432099745981277 := residue (r:=2304313432099745981277) (by decide) lin (by decide)
  let n:=k/2361183241434822606848
  have kk : k=2304313432099745981277+2361183241434822606848*n := by rw [←kr];exact (Nat.mod_add_div _ _).symm
  clear_value n





  have bb : B=value axis53 n := by dsimp only [axis53,value];linarith only [phy,par,kk]
  have bd : TriplingAgreementBelowWith W P (value axis53 n) := bb ▸ below
  have eq_hi : 18*c-1=value axis56 n := by
    apply Nat.sub_eq_of_eq_add
    dsimp only [axis56,value]
    linarith only [phy,cv,kk]
  have route0 : P (value axis56 n)↔P (value axis55 n) :=
    (link22 hp n).trans ((gate9 hw n bd).trans ((link23 hp n)))
  have mid:=payment10 hp hw n bd
  have answer:=(labels hp hw phy par cv below).2.1
  rw [eq_hi] at answer
  exact answer.mpr (route0.trans mid)

private theorem sector512_107 : Sector 512 107 := by
  intro P W hp hw k v B c Y u phy par cv axis fac ur below reduce
  have up : u=107+512*(u/512) := by rw [←ur];exact (Nat.mod_add_div _ _).symm
  have lin : 58149737003040059690390169*k+35115407384836443892814699=2361183241434822606848*(u/512) := by
    linarith only [phy,axis,fac,up]
  have kr : k%2361183241434822606848=1123721811382334677853 := residue (r:=1123721811382334677853) (by decide) lin (by decide)
  let n:=k/2361183241434822606848
  have kk : k=1123721811382334677853+2361183241434822606848*n := by rw [←kr];exact (Nat.mod_add_div _ _).symm
  clear_value n





  have bb : B=value axis58 n := by dsimp only [axis58,value];linarith only [phy,par,kk]
  have bd : TriplingAgreementBelowWith W P (value axis58 n) := bb ▸ below
  have eq_hi : 18*c-1=value axis61 n := by
    apply Nat.sub_eq_of_eq_add
    dsimp only [axis61,value]
    linarith only [phy,cv,kk]
  have route0 : P (value axis61 n)↔P (value axis60 n) :=
    (link24 hp n).trans ((gate10 hw n bd).trans ((link25 hp n)))
  have mid:=payment11 hp hw n bd
  have answer:=(labels hp hw phy par cv below).2.1
  rw [eq_hi] at answer
  exact answer.mpr (route0.trans mid)

private theorem sector64_11 : Sector 64 11 := by
  intro P W hp hw k v B c Y u phy par cv axis fac ur below reduce
  have up : u=11+64*(u/64) := by rw [←ur];exact (Nat.mod_add_div _ _).symm
  have lin : 58149737003040059690390169*k+35115850106694212922053483=295147905179352825856*(u/64) := by
    linarith only [phy,axis,fac,up]
  have kr : k%295147905179352825856=90704143254599787357 := residue (r:=90704143254599787357) (by decide) lin (by decide)
  let n:=k/295147905179352825856
  have kk : k=90704143254599787357+295147905179352825856*n := by rw [←kr];exact (Nat.mod_add_div _ _).symm
  clear_value n










  have bb : B=value axis63 n := by dsimp only [axis63,value];linarith only [phy,par,kk]
  have bd : TriplingAgreementBelowWith W P (value axis63 n) := bb ▸ below
  have eq_hi : 18*c-1=value axis65 n := by
    apply Nat.sub_eq_of_eq_add
    dsimp only [axis65,value]
    linarith only [phy,cv,kk]
  let z:=value axis69 n
  have zp : 0<z := by dsimp only [z,axis69,value];positivity
  have eq_z1 : z-1=value axis70 n := by apply Nat.sub_eq_of_eq_add;dsimp only [z,axis69,axis70,value];ring
  have eq_z3 : 3*z-1=value axis71 n := by apply Nat.sub_eq_of_eq_add;dsimp only [z,axis69,axis71,value];ring
  have eq_z9 : 9*z-1=value axis72 n := by apply Nat.sub_eq_of_eq_add;dsimp only [z,axis69,axis72,value];ring
  have route0 : P (value axis65 n)↔P (value axis71 n) :=
    (link26 hp n).trans ((gate11 hw n bd).trans ((link27 hp n)))
  have route1 : P (value axis70 n)↔P (value axis66 n) :=
    (link28 hp n)
  have route2 : P (value axis72 n)↔P (value axis67 n) :=
    (link29 hp n)
  have p1:=route1.trans (payment12 hp hw n bd)
  have p9:=route2.trans (payment13 hp hw n bd)
  have mid : P (value axis71 n)↔P 1 := by
    obtain left|right:=TriplingLowerFirstHeightOneSandwich.neighbors hp zp
    · rw [eq_z1,eq_z3] at left;exact left.symm.trans p1
    · rw [eq_z9,eq_z3] at right;exact right.symm.trans p9
  have answer:=(labels hp hw phy par cv below).2.1
  rw [eq_hi] at answer
  exact answer.mpr (route0.trans mid)

private theorem sector256_35 : Sector 256 35 := by
  intro P W hp hw k v B c Y u phy par cv axis fac ur below reduce
  have up : u=35+256*(u/256) := by rw [←ur];exact (Nat.mod_add_div _ _).symm
  have lin : 58149737003040059690390169*k+35115739426229770664743787=1180591620717411303424*(u/256) := by
    linarith only [phy,axis,fac,up]
  have kr : k%1180591620717411303424=496532512876209922909 := residue (r:=496532512876209922909) (by decide) lin (by decide)
  let n:=k/1180591620717411303424
  have kk : k=496532512876209922909+1180591620717411303424*n := by rw [←kr];exact (Nat.mod_add_div _ _).symm
  clear_value n





  have bb : B=value axis73 n := by dsimp only [axis73,value];linarith only [phy,par,kk]
  have bd : TriplingAgreementBelowWith W P (value axis73 n) := bb ▸ below
  have eq_big : 81*(2^40*v)-17=value axis74 n := by
    apply Nat.sub_eq_of_eq_add
    dsimp only [axis74,value]
    linarith only [phy,kk]
  let t:=value axis77 n
  have tt : 64*t+19=3^36*u := by dsimp only [t,axis77,value];linarith only [axis,fac,phy,kk]
  have tmod : t%4=2 := by
    dsimp only [t,axis77,value]
    rw [Nat.add_mod,Nat.mul_mod]
    norm_num
  have eq_qt : 9*t-1=value axis76 n := by apply Nat.sub_eq_of_eq_add;dsimp only [t,axis77,axis76,value];ring
  have route0 : P (value axis74 n)↔P (value axis76 n) :=
    (link30 hp n)
  have route1 : P (value axis77 n)↔P (value axis75 n) :=
    (link31 hp n)
  have funded:=route1.trans (payment14 hp hw n bd)
  have big := (labels hp hw phy par cv below).2.2
  rw [eq_big] at big
  have eqt:=reduce t tt tmod
  rw [eq_qt] at eqt
  exact big.mpr (route0.trans (eqt.symm.trans funded))

private theorem lift_residue {u m r : ℕ} (h : u%m=r) :
    u%(m*2)=r ∨ u%(m*2)=r+m := by
  rw [Nat.mod_mul,h]
  rcases Nat.mod_two_eq_zero_or_one (u/m) with z|z
  · exact Or.inl (by simp [z])
  · exact Or.inr (by simp [z])

private theorem unit {u t : ℕ} (h : 64*t+19=3^36*u) (r : t%4=2) : u%256=35 := by
  have rep : t=2+4*(t/4) := by rw [←r];exact (Nat.mod_add_div _ _).symm
  change u ≡ 35 [MOD 256]
  apply Nat.ModEq.cancel_left_of_coprime (c:=3^36) (by decide : Nat.Coprime 256 (3^36))
  change (3^36*u)%256=(3^36*35)%256
  rw [←h,rep,show 64*(2+4*(t/4))+19=147+256*(t/4) by ring, Nat.add_mul_mod_self_left]
  decide

/-- At height 48 the original comparison is equivalent to one comparison at t,
where the sole remaining residue has u congruent to 35 modulo 256. -/
theorem reduced {P : ℕ→Prop} {W : ℕ→ℕ} (hp : ∀ n,P n↔P (shortcutStep n))
    (hw : TriplingRaisedWeightCompatible W) {k v B c Y u : ℕ}
    (phy : v=935833603+1549681956*k) (par : 2048*(2^40*v)=81*B+509)
    (cv : 512*c=3^31*v+35) (axis : 65536*Y=3^36*v+18745)
    (fac : Y=2^48*u) (phase : (3^48*u)%4=3)
    (below : TriplingAgreementBelowWith W P B) :
    (P B↔P (9*B-1)) ↔ ∀ t : ℕ, 64*t+19=3^36*u → t%4=2 → (P t↔P (9*t-1)) := by
  have us : u%4=3 := by simpa only [Nat.mul_mod,show 3^48%4=1 by decide,one_mul,Nat.mod_mod] using phase
  constructor
  · intro ans T eqT rt
    have ueq := unit eqT rt
    have up : u=35+256*(u/256) := by rw [←ueq];exact (Nat.mod_add_div _ _).symm
    have lin : 58149737003040059690390169*k+35115739426229770664743787=1180591620717411303424*(u/256) := by
      linarith only [phy,axis,fac,up]
    have kr : k%1180591620717411303424=496532512876209922909 := residue (r:=496532512876209922909) (by decide) lin (by decide)
    let n:=k/1180591620717411303424
    have kk : k=496532512876209922909+1180591620717411303424*n := by rw [←kr];exact (Nat.mod_add_div _ _).symm
    clear_value n





    have bb : B=value axis73 n := by dsimp only [axis73,value];linarith only [phy,par,kk]
    have bd : TriplingAgreementBelowWith W P (value axis73 n) := bb ▸ below
    have eq_big : 81*(2^40*v)-17=value axis74 n := by
      apply Nat.sub_eq_of_eq_add
      dsimp only [axis74,value]
      linarith only [phy,kk]
    let t:=value axis77 n
    have tt : 64*t+19=3^36*u := by dsimp only [t,axis77,value];linarith only [axis,fac,phy,kk]
    have tmod : t%4=2 := by
      dsimp only [t,axis77,value]
      rw [Nat.add_mod,Nat.mul_mod]
      norm_num
    have eq_qt : 9*t-1=value axis76 n := by apply Nat.sub_eq_of_eq_add;dsimp only [t,axis77,axis76,value];ring
    have route0 : P (value axis74 n)↔P (value axis76 n) :=
      (link30 hp n)
    have route1 : P (value axis77 n)↔P (value axis75 n) :=
      (link31 hp n)
    have funded:=route1.trans (payment14 hp hw n bd)
    have big := (labels hp hw phy par cv below).2.2
    rw [eq_big] at big
    have aq : T=t := Nat.eq_of_mul_eq_mul_left (by decide : 0<64) (Nat.add_right_cancel (eqT.trans tt.symm))
    rw [aq,eq_qt]
    exact funded.trans ((big.mp ans).symm.trans route0)
  · intro need
    rcases lift_residue us with h|h
    · rcases lift_residue h with h|h
      · rcases lift_residue h with h|h
        · rcases lift_residue h with h|h
          · exact sector64_3 hp hw phy par cv axis fac h below need
          · rcases lift_residue h with h|h
            · rcases lift_residue h with h|h
              · exact sector256_35 hp hw phy par cv axis fac h below need
              · exact sector256_163 hp hw phy par cv axis fac h below need
            · exact sector128_99 hp hw phy par cv axis fac h below need
        · exact sector32_19 hp hw phy par cv axis fac h below need
      · rcases lift_residue h with h|h
        · rcases lift_residue h with h|h
          · exact sector64_11 hp hw phy par cv axis fac h below need
          · rcases lift_residue h with h|h
            · exact sector128_43 hp hw phy par cv axis fac h below need
            · rcases lift_residue h with h|h
              · rcases lift_residue h with h|h
                · exact sector512_107 hp hw phy par cv axis fac h below need
                · exact sector512_363 hp hw phy par cv axis fac h below need
              · exact sector256_235 hp hw phy par cv axis fac h below need
        · rcases lift_residue h with h|h
          · exact sector64_27 hp hw phy par cv axis fac h below need
          · exact sector64_59 hp hw phy par cv axis fac h below need
    · rcases lift_residue h with h|h
      · exact sector16_7 hp hw phy par cv axis fac h below need
      · rcases lift_residue h with h|h
        · exact sector32_15 hp hw phy par cv axis fac h below need
        · exact sector32_31 hp hw phy par cv axis fac h below need

#print axioms reduced
end CollatzConjecture.TriplingLowerFirstHeightFortyEight
