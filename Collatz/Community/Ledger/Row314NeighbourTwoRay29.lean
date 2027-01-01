import Collatz.Community.Ledger.Row314Ray29Periodic

namespace CollatzConjecture.Row314NeighbourTwoRay29

open ThreeHeightSixGateCertificates (Form value)
open ThreeLowPairRank (Q)
open Row314CriticalTransfer (Inv)
open Row314DyadicAnchor (contact)

set_option maxRecDepth 22000
set_option maxHeartbeats 1200000

def index29 (v : ℕ) := 622016+2^20*(10209+2^147*v)
def buyer (v : ℕ) := 83382330748690+190210142896128*(9718+16384*(10209+2^147*v))
def ray29 (v : ℕ) := Row314Ray29Transfer.B (index29 v)

private theorem block {P : ℕ → Prop} (inv : Inv P) (v h : ℕ) (a b : Form)
    (divides : 2^h ∣ a.slope) (hits : ThreeHeightSixGateCertificates.endpoint a h = ThreeHeightSixGateCertificates.endpoint b 0) :
    P (value a v) ↔ P (value b v) :=
  contact inv a b h 0 v divides (by simp) hits

private theorem buyerLow {P : ℕ → Prop} (inv : Inv P) (v : ℕ) :
    P (value ⟨31817206580725530521362, 555984870559272168635609294476484241306641979960235160927993856⟩ v) ↔ P (value ⟨2516768435, 43978881769131633581778016406666348603913175210752⟩ v) := by
  calc
    P (value ⟨31817206580725530521362, 555984870559272168635609294476484241306641979960235160927993856⟩ v) ↔ P (value ⟨30201489059048062174577, 527751263851184128822082259991350275927789066915379469162119168⟩ v) :=
      block inv v 8 _ _ (by decide +kernel) (by decide +kernel)
    _ ↔ P (value ⟨1061771099732158435825, 18553755369768192028901329452820908138086334383743809462730752⟩ v) :=
      block inv v 8 _ _ (by decide +kernel) (by decide +kernel)
    _ ↔ P (value ⟨111983670674876085029, 1956841386655239003048187090727205155188793079535479904272384⟩ v) :=
      block inv v 8 _ _ (by decide +kernel) (by decide +kernel)
    _ ↔ P (value ⟨35432333299472511280, 619156844996384215808215446675404756133954060321772938461184⟩ v) :=
      block inv v 8 _ _ (by decide +kernel) (by decide +kernel)
    _ ↔ P (value ⟨1245667967559580475, 21767232831904132587007574297182198457834322433187329867776⟩ v) :=
      block inv v 8 _ _ (by decide +kernel) (by decide +kernel)
    _ ↔ P (value ⟨394137130360648510, 6887288513219666951357865304967804980799141082375678590976⟩ v) :=
      block inv v 8 _ _ (by decide +kernel) (by decide +kernel)
    _ ↔ P (value ⟨1122367062628565489, 19612630180223192216952671122349725902353804097858865987584⟩ v) :=
      block inv v 8 _ _ (by decide +kernel) (by decide +kernel)
    _ ↔ P (value ⟨118374651136606517, 2068519589320414804131727032435322653763877775946052272128⟩ v) :=
      block inv v 8 _ _ (by decide +kernel) (by decide +kernel)
    _ ↔ P (value ⟨4161608829021323, 72721391812045832957756028484054312046386328060603400192⟩ v) :=
      block inv v 8 _ _ (by decide +kernel) (by decide +kernel)
    _ ↔ P (value ⟨3950277130672586, 69028508634090380502869980162598429012780772338775883776⟩ v) :=
      block inv v 8 _ _ (by decide +kernel) (by decide +kernel)
    _ ↔ P (value ⟨416630791125625, 7280350520001719818662068220274053059941722082605268992⟩ v) :=
      block inv v 8 _ _ (by decide +kernel) (by decide +kernel)
    _ ↔ P (value ⟨1186421276291336, 20731935660473647452361905205389783908974669524293910528⟩ v) :=
      block inv v 8 _ _ (by decide +kernel) (by decide +kernel)
    _ ↔ P (value ⟨125130368983853, 2186571339190580004741294689630953771649672176390373376⟩ v) :=
      block inv v 8 _ _ (by decide +kernel) (by decide +kernel)
    _ ↔ P (value ⟨13197343603766, 230614945930256484875058424297014655603676362353672192⟩ v) :=
      block inv v 8 _ _ (by decide +kernel) (by decide +kernel)
    _ ↔ P (value ⟨37581497996669, 656712092121706943257490591064545640371406516233699328⟩ v) :=
      block inv v 8 _ _ (by decide +kernel) (by decide +kernel)
    _ ↔ P (value ⟨35673062551528, 623363431193651512545196146987049182071296029081206784⟩ v) :=
      block inv v 8 _ _ (by decide +kernel) (by decide +kernel)
    _ ↔ P (value ⟨3762393315983, 65745361883705432963751156127540343421582003067158528⟩ v) :=
      block inv v 8 _ _ (by decide +kernel) (by decide +kernel)
    _ ↔ P (value ⟨3571334280407, 62406730225548516446060667730438685357204791973904384⟩ v) :=
      block inv v 8 _ _ (by decide +kernel) (by decide +kernel)
    _ ↔ P (value ⟨3389977461482, 59237638456282380845284149447252345866409236131479552⟩ v) :=
      block inv v 8 _ _ (by decide +kernel) (by decide +kernel)
    _ ↔ P (value ⟨357536685392, 6247719680936032354776062637014895853097849123241984⟩ v) :=
      block inv v 8 _ _ (by decide +kernel) (by decide +kernel)
    _ ↔ P (value ⟨4189883032, 73215465010969129157531984027518310778490419412992⟩ v) :=
      block inv v 8 _ _ (by decide +kernel) (by decide +kernel)
    _ ↔ P (value ⟨441901727, 7721943575375650340833451440402321839918911422464⟩ v) :=
      block inv v 8 _ _ (by decide +kernel) (by decide +kernel)
    _ ↔ P (value ⟨2516768435, 43978881769131633581778016406666348603913175210752⟩ v) :=
      block inv v 7 _ _ (by decide +kernel) (by decide +kernel)

private theorem rayLow {P : ℕ → Prop} (inv : Inv P) (v : ℕ) :
    P (value ⟨31817206692557398359442, 555984870559272168635609294476484241306641979960235160927993856⟩ v) ↔ P (value ⟨2516768435, 43978881769131633581778016406666348603913175210752⟩ v) := by
  calc
    P (value ⟨31817206692557398359442, 555984870559272168635609294476484241306641979960235160927993856⟩ v) ↔ P (value ⟨10067163055066989324668, 175917087950394709607360753330450091975929688971793156387373056⟩ v) :=
      block inv v 8 _ _ (by decide +kernel) (by decide +kernel)
    _ ↔ P (value ⟨9555939931176868773028, 166983798327913728260111965075388173242777009453694285164576768⟩ v) :=
      block inv v 8 _ _ (by decide +kernel) (by decide +kernel)
    _ ↔ P (value ⟨9070677356546793405653, 158504152319074359246903154348903617570292239442373872246063104⟩ v) :=
      block inv v 8 _ _ (by decide +kernel) (by decide +kernel)
    _ ↔ P (value ⟨318891000816098205668, 5572411604967457942273939020078642805205586542895956446150656⟩ v) :=
      block inv v 8 _ _ (by decide +kernel) (by decide +kernel)
    _ ↔ P (value ⟨100899105726968572889, 1763145859384234739547613518071758075084580117088173719289856⟩ v) :=
      block inv v 8 _ _ (by decide +kernel) (by decide +kernel)
    _ ↔ P (value ⟨10641702557141216672, 185956789856931007686662363234130734481576809224143321956352⟩ v) :=
      block inv v 8 _ _ (by decide +kernel) (by decide +kernel)
    _ ↔ P (value ⟨124707451841498633, 2179181131135910246328074569149969544705978233095429554176⟩ v) :=
      block inv v 8 _ _ (by decide +kernel) (by decide +kernel)
    _ ↔ P (value ⟨118374651552672532, 2068519589320414804131727032435322653763877775946052272128⟩ v) :=
      block inv v 8 _ _ (by decide +kernel) (by decide +kernel)
    _ ↔ P (value ⟨4161608843648644, 72721391812045832957756028484054312046386328060603400192⟩ v) :=
      block inv v 8 _ _ (by decide +kernel) (by decide +kernel)
    _ ↔ P (value ⟨1316759048185706, 23009502878030126834289993387532809670926924112925294592⟩ v) :=
      block inv v 8 _ _ (by decide +kernel) (by decide +kernel)
    _ ↔ P (value ⟨46292310287779, 808927835555746646518007580030450339993524675845029888⟩ v) :=
      block inv v 8 _ _ (by decide +kernel) (by decide +kernel)
    _ ↔ P (value ⟨14647176301994, 255949822968810462374838335869009677888576166966591488⟩ v) :=
      block inv v 8 _ _ (by decide +kernel) (by decide +kernel)
    _ ↔ P (value ⟨171646597289, 2999411987915747605955136748464957162756751956639744⟩ v) :=
      block inv v 8 _ _ (by decide +kernel) (by decide +kernel)
    _ ↔ P (value ⟨1466371516697, 25623882881139609430562047144112739511519595817074688⟩ v) :=
      block inv v 8 _ _ (by decide +kernel) (by decide +kernel)
    _ ↔ P (value ⟨1391907338117, 24322670078581738639166318187575764458200241341988864⟩ v) :=
      block inv v 8 _ _ (by decide +kernel) (by decide +kernel)
    _ ↔ P (value ⟨440408181203, 7695844829551253241298717864037644223102420112113664⟩ v) :=
      block inv v 8 _ _ (by decide +kernel) (by decide +kernel)
    _ ↔ P (value ⟨418043703253, 7305040209300603662639017347504482602398000340795392⟩ v) :=
      block inv v 8 _ _ (by decide +kernel) (by decide +kernel)
    _ ↔ P (value ⟨14696848943, 256817819858224347514652953623204466490554699481088⟩ v) :=
      block inv v 8 _ _ (by decide +kernel) (by decide +kernel)
    _ ↔ P (value ⟨41851573751, 731328869830646677102273449966078344029743655944192⟩ v) :=
      block inv v 8 _ _ (by decide +kernel) (by decide +kernel)
    _ ↔ P (value ⟨39726298523, 694191075659559150530673626334988428121983235915776⟩ v) :=
      block inv v 8 _ _ (by decide +kernel) (by decide +kernel)
    _ ↔ P (value ⟨113126842282, 1976817555296166487253363568742994391019241324150784⟩ v) :=
      block inv v 8 _ _ (by decide +kernel) (by decide +kernel)
    _ ↔ P (value ⟨1325705183, 23165830726126951022500354321206965519756734267392⟩ v) :=
      block inv v 8 _ _ (by decide +kernel) (by decide +kernel)
    _ ↔ P (value ⟨2516768435, 43978881769131633581778016406666348603913175210752⟩ v) :=
      block inv v 7 _ _ (by decide +kernel) (by decide +kernel)

private theorem buyerHigh {P : ℕ → Prop} (inv : Inv P) (v : ℕ) :
    P (value ⟨286354859226529774692257, 5003863835033449517720483650288358171759777819642116448351944704⟩ v) ↔ P (value ⟨265440422, 4638397686588101979328150167890591454318967698009⟩ v) := by
  calc
    P (value ⟨286354859226529774692257, 5003863835033449517720483650288358171759777819642116448351944704⟩ v) ↔ P (value ⟨271813401531432559571168, 4749761374660657159398740339922152483350101602238415222459072512⟩ v) :=
      block inv v 8 _ _ (by decide +kernel) (by decide +kernel)
    _ ↔ P (value ⟨28667819692768277767274, 500951394983741184780335895226164519728331028361082855493730304⟩ v) :=
      block inv v 8 _ _ (by decide +kernel) (by decide +kernel)
    _ ↔ P (value ⟨1007853036073884765256, 17611572479897151027433683816544846396699137715819319138451456⟩ v) :=
      block inv v 8 _ _ (by decide +kernel) (by decide +kernel)
    _ ↔ P (value ⟨318890999695252601510, 5572411604967457942273939020078642805205586542895956446150656⟩ v) :=
      block inv v 8 _ _ (by decide +kernel) (by decide +kernel)
    _ ↔ P (value ⟨302697316116978055343, 5289437578152704218642840554215274225253740351264521157869568⟩ v) :=
      block inv v 8 _ _ (by decide +kernel) (by decide +kernel)
    _ ↔ P (value ⟨287325968032912763471, 5020833326137137207539883807321529831002573849051869692821504⟩ v) :=
      block inv v 8 _ _ (by decide +kernel) (by decide +kernel)
    _ ↔ P (value ⟨272735196218741412202, 4765869133794235708719499082730983394271974395779704434982912⟩ v) :=
      block inv v 8 _ _ (by decide +kernel) (by decide +kernel)
    _ ↔ P (value ⟨9588346742065127773, 167550086734953599134669889627261134954874099851630234042368⟩ v) :=
      block inv v 8 _ _ (by decide +kernel) (by decide +kernel)
    _ ↔ P (value ⟨1011270945452181445, 17671298210327137408734714921625197827271877718726626246656⟩ v) :=
      block inv v 8 _ _ (by decide +kernel) (by decide +kernel)
    _ ↔ P (value ⟨35552494176053254, 621256577706813424525829821463385861115026951048982953984⟩ v) :=
      block inv v 8 _ _ (by decide +kernel) (by decide +kernel)
    _ ↔ P (value ⟨3749677120130617, 65523154680015478367958613982466477539475498743447420928⟩ v) :=
      block inv v 8 _ _ (by decide +kernel) (by decide +kernel)
    _ ↔ P (value ⟨3559263828873986, 62195806981420942357085715616169351726924008572881731584⟩ v) :=
      block inv v 8 _ _ (by decide +kernel) (by decide +kernel)
    _ ↔ P (value ⟨1126173320854661, 19679142052715220042671652206678583944847049587513360384⟩ v) :=
      block inv v 8 _ _ (by decide +kernel) (by decide +kernel)
    _ ↔ P (value ⟨356328277301672, 6226603540116925091626577456019395701299261783549149184⟩ v) :=
      block inv v 8 _ _ (by decide +kernel) (by decide +kernel)
    _ ↔ P (value ⟨4175721999629, 72968010235745215917498954562727293374600724025966592⟩ v) :=
      block inv v 8 _ _ (by decide +kernel) (by decide +kernel)
    _ ↔ P (value ⟨440408179649, 7695844829551253241298717864037644223102420112113664⟩ v) :=
      block inv v 8 _ _ (by decide +kernel) (by decide +kernel)
    _ ↔ P (value ⟨139347900593, 2435013403100201220879672449168160867466000113598464⟩ v) :=
      block inv v 8 _ _ (by decide +kernel) (by decide +kernel)
    _ ↔ P (value ⟨14696848891, 256817819858224347514652953623204466490554699481088⟩ v) :=
      block inv v 8 _ _ (by decide +kernel) (by decide +kernel)
    _ ↔ P (value ⟨41851573604, 731328869830646677102273449966078344029743655944192⟩ v) :=
      block inv v 8 _ _ (by decide +kernel) (by decide +kernel)
    _ ↔ P (value ⟨4414033154, 77132341739951016725630402926109825346887026212864⟩ v) :=
      block inv v 8 _ _ (by decide +kernel) (by decide +kernel)
    _ ↔ P (value ⟨1396627679, 24405155003656376385843994675839436926163473137664⟩ v) :=
      block inv v 8 _ _ (by decide +kernel) (by decide +kernel)
    _ ↔ P (value ⟨3977115542, 69497492178380853067501062963620896559270202802176⟩ v) :=
      block inv v 8 _ _ (by decide +kernel) (by decide +kernel)
    _ ↔ P (value ⟨419461405, 7329813628188605596963002734444391433985529201792⟩ v) :=
      block inv v 8 _ _ (by decide +kernel) (by decide +kernel)
    _ ↔ P (value ⟨265440422, 4638397686588101979328150167890591454318967698009⟩ v) :=
      block inv v 7 _ _ (by decide +kernel) (by decide +kernel)

private theorem rayHigh {P : ℕ → Prop} (inv : Inv P) (v : ℕ) :
    P (value ⟨286354860233016585234977, 5003863835033449517720483650288358171759777819642116448351944704⟩ v) ↔ P (value ⟨265440422, 4638397686588101979328150167890591454318967698009⟩ v) := by
  calc
    P (value ⟨286354860233016585234977, 5003863835033449517720483650288358171759777819642116448351944704⟩ v) ↔ P (value ⟨90604467495602903922005, 1583253791553552386466246779974050827783367200746138407486357504⟩ v) :=
      block inv v 8 _ _ (by decide +kernel) (by decide +kernel)
    _ ↔ P (value ⟨1061771103464096530336, 18553755369768192028901329452820908138086334383743809462730752⟩ v) :=
      block inv v 8 _ _ (by decide +kernel) (by decide +kernel)
    _ ↔ P (value ⟨12442630118719881215, 217426820739471000338687454525245017243199231059497767141376⟩ v) :=
      block inv v 8 _ _ (by decide +kernel) (by decide +kernel)
    _ ↔ P (value ⟨318891000816098205695, 5572411604967457942273939020078642805205586542895956446150656⟩ v) :=
      block inv v 8 _ _ (by decide +kernel) (by decide +kernel)
    _ ↔ P (value ⟨8172827563884454404575, 142814814610123013903356694963812404081850989484142071262478336⟩ v) :=
      block inv v 8 _ _ (by decide +kernel) (by decide +kernel)
    _ ↔ P (value ⟨23273403492467840863031, 406687499417108113810730588393043916311208481773201445118541824⟩ v) :=
      block inv v 8 _ _ (by decide +kernel) (by decide +kernel)
    _ ↔ P (value ⟨66274652914097874957620, 1158106199511999277218838277103628964808089778174468177700847616⟩ v) :=
      block inv v 8 _ _ (by decide +kernel) (by decide +kernel)
    _ ↔ P (value ⟨2329968266511253416479, 40714671076593724589724783179424455794034406263946146872295424⟩ v) :=
      block inv v 8 _ _ (by decide +kernel) (by decide +kernel)
    _ ↔ P (value ⟨6634948696432436486773, 115941387557956348538708464600782922944730789712565394804310016⟩ v) :=
      block inv v 8 _ _ (by decide +kernel) (by decide +kernel)
    _ ↔ P (value ⟨699779745326858535715, 12228193219003208634941908375863823904327075477497131483267072⟩ v) :=
      block inv v 8 _ _ (by decide +kernel) (by decide +kernel)
    _ ↔ P (value ⟨73804895014942111189, 1289692253566744660716529399016887677409496241767275586125824⟩ v) :=
      block inv v 8 _ _ (by decide +kernel) (by decide +kernel)
    _ ↔ P (value ⟨2594703340369058597, 45340743289455866978315486684187457408927602249630782324736⟩ v) :=
      block inv v 8 _ _ (by decide +kernel) (by decide +kernel)
    _ ↔ P (value ⟨820980353788647448, 14346094556429395411107634458668687695793499149297239719936⟩ v) :=
      block inv v 8 _ _ (by decide +kernel) (by decide +kernel)
    _ ↔ P (value ⟨28862590562882137, 504354886749470932421752773937571051805240204467481083904⟩ v) :=
      block inv v 8 _ _ (by decide +kernel) (by decide +kernel)
    _ ↔ P (value ⟨9132304045286927, 159581038385574787211570213628684590610251783444788936704⟩ v) :=
      block inv v 8 _ _ (by decide +kernel) (by decide +kernel)
    _ ↔ P (value ⟨2889518076829067, 50492437926685772516160887905950983747774978355577749504⟩ v) :=
      block inv v 8 _ _ (by decide +kernel) (by decide +kernel)
    _ ↔ P (value ⟨2742784736990093, 47928368813221260630574592816976910354333280235958566912⟩ v) :=
      block inv v 8 _ _ (by decide +kernel) (by decide +kernel)
    _ ↔ P (value ⟨96426025909808, 1684981716089809944043638028721844504644529383295418368⟩ v) :=
      block inv v 8 _ _ (by decide +kernel) (by decide +kernel)
    _ ↔ P (value ⟨3389977473392, 59237638456282380845284149447252345866409236131479552⟩ v) :=
      block inv v 8 _ _ (by decide +kernel) (by decide +kernel)
    _ ↔ P (value ⟨357536686648, 6247719680936032354776062637014895853097849123241984⟩ v) :=
      block inv v 8 _ _ (by decide +kernel) (by decide +kernel)
    _ ↔ P (value ⟨113126842262, 1976817555296166487253363568742994391019241324150784⟩ v) :=
      block inv v 8 _ _ (by decide +kernel) (by decide +kernel)
    _ ↔ P (value ⟨11931346645, 208492476535142559202503188890862689677810608406528⟩ v) :=
      block inv v 8 _ _ (by decide +kernel) (by decide +kernel)
    _ ↔ P (value ⟨419461406, 7329813628188605596963002734444391433985529201792⟩ v) :=
      block inv v 8 _ _ (by decide +kernel) (by decide +kernel)
    _ ↔ P (value ⟨265440422, 4638397686588101979328150167890591454318967698009⟩ v) :=
      block inv v 7 _ _ (by decide +kernel) (by decide +kernel)

/-- The two physical comparisons are equivalent on every lift of this cell.
The theorem makes no new induction hypothesis at the more expensive parent. -/
theorem compare {P : ℕ → Prop} (inv : Inv P) (v : ℕ) :
    Q P (buyer v) ↔ Q P (ray29 v) := by
  have lo := (buyerLow inv v).trans (rayLow inv v).symm
  have hi := (buyerHigh inv v).trans (rayHigh inv v).symm
  simp only [value] at lo hi
  have b : buyer v = 31817206580725530521362+555984870559272168635609294476484241306641979960235160927993856*v := by unfold buyer; omega
  have d : ray29 v = 31817206692557398359442+555984870559272168635609294476484241306641979960235160927993856*v := by unfold ray29 Row314Ray29Transfer.B index29; omega
  have ub : 9*buyer v-1 = 286354859226529774692257+5003863835033449517720483650288358171759777819642116448351944704*v := by rw [b]; omega
  have ud : 9*ray29 v-1 = 286354860233016585234977+5003863835033449517720483650288358171759777819642116448351944704*v := by rw [d]; omega
  change (P (buyer v) ↔ P (9*buyer v-1)) ↔ (P (ray29 v) ↔ P (9*ray29 v-1))
  rw [ub, ud, b, d]
  exact ⟨fun h => lo.symm.trans (h.trans hi), fun h => lo.trans (h.trans hi.symm)⟩

#print axioms compare

end CollatzConjecture.Row314NeighbourTwoRay29
