import Collatz.Community.Ledger.Row314MersenneCofactors

namespace CollatzConjecture.Row314MersenneSignedBuyers
open Row314CriticalTransfer (Inv)
open Row314CriticalOriginal (L)
open Row314PositiveFloor (Pool)
open ThreeHeightSixGateCertificates (Form value endpoint)

set_option maxRecDepth 80000
set_option maxHeartbeats 24000000
set_option exponentiation.threshold 8192

/-- Traces literal affine forms so long as one whole binary bit remains. -/
private def trace : ℕ → Form → Option Form
  | 0, f => some f
  | h+1, f => if 2 ∣ f.slope then trace h (endpoint f 1) else none

private theorem zero_endpoint (f : Form) : endpoint f 0 = f := by
  cases f with
  | mk a s =>
    change Form.mk a (1*(s/1)) = Form.mk a s
    rw [Nat.div_one,Nat.one_mul]

private theorem trace_label {P : ℕ → Prop} (inv : Inv P) (z : ℕ) :
    ∀ (h : ℕ) (f g : Form), trace h f = some g → (P (value f z) ↔ P (value g z)) := by
  intro h
  induction h with
  | zero =>
    intro f g ok
    change some f = some g at ok
    cases Option.some.inj ok
    rfl
  | succ h ih =>
    intro f g ok
    rw [trace] at ok
    split at ok
    next bit =>
      have step := Row314DyadicAnchor.contact inv f (endpoint f 1) 1 0 z bit (one_dvd _) (zero_endpoint _).symm
      exact step.trans (ih _ _ ok)
    next => contradiction

private def shifted (k offset : ℕ) : Form := ⟨k-offset, k⟩

private theorem eval (k offset z : ℕ) (fits : offset ≤ k) :
    value (shifted k offset) z = k*(z+1)-offset := by
  change k-offset+k*z = k*(z+1)-offset
  rw [Nat.mul_succ]
  omega

private theorem append_trace {a b : ℕ} {f g j : Form} (first : trace a f = some g)
    (rest : trace b g = some j) : trace (b+a) f = some j := by
  induction a generalizing f with
  | zero => change some f = some g at first; cases Option.some.inj first; exact rest
  | succ a ih =>
    rw [trace] at first
    split at first
    next even => rw [Nat.add_succ,trace,ite_eq_left even]; exact ih first
    next => contradiction

private theorem neighbour_up : trace 648 (shifted (3^1 * 2^982) 1813388729421943762059268) = some (shifted (3^359 * 2^334) 1) := by
  apply append_trace (a := 16) (b := 632) (g := (shifted (3^15 * 2^966) 132345307583229750574841857)) (by decide +kernel)
  apply append_trace (a := 16) (b := 616) (g := (shifted (3^31 * 2^950) 86929802416907888059918319617)) (by decide +kernel)
  apply append_trace (a := 16) (b := 600) (g := (shifted (3^47 * 2^934) 57099044055568840637428820606977)) (by decide +kernel)
  apply append_trace (a := 16) (b := 584) (g := (shifted (3^63 * 2^918) 37504983807781683032422799652519937)) (by decide +kernel)
  apply append_trace (a := 16) (b := 568) (g := (shifted (3^78 * 2^902) 8211601634130329073115733900354627645)) (by decide +kernel)
  apply append_trace (a := 16) (b := 552) (g := (shifted (3^88 * 2^886) 7398786390590847800268722092926641959)) (by decide +kernel)
  apply append_trace (a := 16) (b := 536) (g := (shifted (3^97 * 2^870) 2222142219940180316966083632737351890)) (by decide +kernel)
  apply append_trace (a := 16) (b := 520) (g := (shifted (3^105 * 2^854) 222465135269585007623511882238613365)) (by decide +kernel)
  apply append_trace (a := 16) (b := 504) (g := (shifted (3^117 * 2^838) 1804002288098198334296368075695357103)) (by decide +kernel)
  apply append_trace (a := 16) (b := 488) (g := (shifted (3^129 * 2^822) 14628918151690591750744570106744633050)) (by decide +kernel)
  apply append_trace (a := 16) (b := 472) (g := (shifted (3^136 * 2^806) 488181213344533144514135358023842048)) (by decide +kernel)
  apply append_trace (a := 16) (b := 456) (g := (shifted (3^142 * 2^790) 5430360481691965673077463928213205)) (by decide +kernel)
  apply append_trace (a := 16) (b := 440) (g := (shifted (3^151 * 2^774) 1630947652605330815783443031296088)) (by decide +kernel)
  apply append_trace (a := 16) (b := 424) (g := (shifted (3^159 * 2^758) 163278923778435905187304225591018)) (by decide +kernel)
  apply append_trace (a := 16) (b := 408) (g := (shifted (3^168 * 2^742) 49038987071700346707179398686338)) (by decide +kernel)
  apply append_trace (a := 16) (b := 392) (g := (shifted (3^179 * 2^726) 132554770550392170992076247239505)) (by decide +kernel)
  apply append_trace (a := 16) (b := 376) (g := (shifted (3^189 * 2^710) 119434000339204518202379002735066)) (by decide +kernel)
  apply append_trace (a := 16) (b := 360) (g := (shifted (3^196 * 2^694) 3985628642911381245553632796960)) (by decide +kernel)
  apply append_trace (a := 16) (b := 344) (g := (shifted (3^202 * 2^678) 44334766856115675781381199782)) (by decide +kernel)
  apply append_trace (a := 16) (b := 328) (g := (shifted (3^209 * 2^662) 1479494249180984236661997739)) (by decide +kernel)
  apply append_trace (a := 16) (b := 312) (g := (shifted (3^217 * 2^646) 148116482069037438609914644)) (by decide +kernel)
  apply append_trace (a := 16) (b := 296) (g := (shifted (3^224 * 2^630) 4942790928420789768064624)) (by decide +kernel)
  apply append_trace (a := 16) (b := 280) (g := (shifted (3^233 * 2^614) 1484511624818518142773666)) (by decide +kernel)
  apply append_trace (a := 16) (b := 264) (g := (shifted (3^243 * 2^598) 1337569075529612393381377)) (by decide +kernel)
  apply append_trace (a := 16) (b := 248) (g := (shifted (3^254 * 2^582) 3615514358869083353429117)) (by decide +kernel)
  apply append_trace (a := 16) (b := 232) (g := (shifted (3^262 * 2^566) 361959681831971067533086)) (by decide +kernel)
  apply append_trace (a := 16) (b := 216) (g := (shifted (3^266 * 2^550) 447368381170496467135)) (by decide +kernel)
  apply append_trace (a := 16) (b := 200) (g := (shifted (3^273 * 2^534) 14929117578428280236)) (by decide +kernel)
  apply append_trace (a := 16) (b := 184) (g := (shifted (3^280 * 2^518) 498199159912454965)) (by decide +kernel)
  apply append_trace (a := 16) (b := 168) (g := (shifted (3^289 * 2^502) 149628510506543743)) (by decide +kernel)
  apply append_trace (a := 16) (b := 152) (g := (shifted (3^298 * 2^486) 44939239079289251)) (by decide +kernel)
  apply append_trace (a := 16) (b := 136) (g := (shifted (3^304 * 2^470) 499888691540555)) (by decide +kernel)
  apply append_trace (a := 16) (b := 120) (g := (shifted (3^311 * 2^454) 16681771368395)) (by decide +kernel)
  apply append_trace (a := 16) (b := 104) (g := (shifted (3^316 * 2^438) 61854102211)) (by decide +kernel)
  apply append_trace (a := 16) (b := 88) (g := (shifted (3^322 * 2^422) 688043831)) (by decide +kernel)
  apply append_trace (a := 16) (b := 72) (g := (shifted (3^329 * 2^406) 22960690)) (by decide +kernel)
  apply append_trace (a := 16) (b := 56) (g := (shifted (3^338 * 2^390) 6895984)) (by decide +kernel)
  apply append_trace (a := 16) (b := 40) (g := (shifted (3^346 * 2^374) 690373)) (by decide +kernel)
  apply append_trace (a := 16) (b := 24) (g := (shifted (3^353 * 2^358) 23038)) (by decide +kernel)
  apply append_trace (a := 16) (b := 8) (g := (shifted (3^359 * 2^342) 256)) (by decide +kernel)
  decide +kernel

private theorem neighbour_minus : trace 359 (shifted (3^0 * 2^693) 1) = some (shifted (3^359 * 2^334) 1) := by
  apply append_trace (a := 16) (b := 343) (g := (shifted (3^16 * 2^677) 1)) (by decide +kernel)
  apply append_trace (a := 16) (b := 327) (g := (shifted (3^32 * 2^661) 1)) (by decide +kernel)
  apply append_trace (a := 16) (b := 311) (g := (shifted (3^48 * 2^645) 1)) (by decide +kernel)
  apply append_trace (a := 16) (b := 295) (g := (shifted (3^64 * 2^629) 1)) (by decide +kernel)
  apply append_trace (a := 16) (b := 279) (g := (shifted (3^80 * 2^613) 1)) (by decide +kernel)
  apply append_trace (a := 16) (b := 263) (g := (shifted (3^96 * 2^597) 1)) (by decide +kernel)
  apply append_trace (a := 16) (b := 247) (g := (shifted (3^112 * 2^581) 1)) (by decide +kernel)
  apply append_trace (a := 16) (b := 231) (g := (shifted (3^128 * 2^565) 1)) (by decide +kernel)
  apply append_trace (a := 16) (b := 215) (g := (shifted (3^144 * 2^549) 1)) (by decide +kernel)
  apply append_trace (a := 16) (b := 199) (g := (shifted (3^160 * 2^533) 1)) (by decide +kernel)
  apply append_trace (a := 16) (b := 183) (g := (shifted (3^176 * 2^517) 1)) (by decide +kernel)
  apply append_trace (a := 16) (b := 167) (g := (shifted (3^192 * 2^501) 1)) (by decide +kernel)
  apply append_trace (a := 16) (b := 151) (g := (shifted (3^208 * 2^485) 1)) (by decide +kernel)
  apply append_trace (a := 16) (b := 135) (g := (shifted (3^224 * 2^469) 1)) (by decide +kernel)
  apply append_trace (a := 16) (b := 119) (g := (shifted (3^240 * 2^453) 1)) (by decide +kernel)
  apply append_trace (a := 16) (b := 103) (g := (shifted (3^256 * 2^437) 1)) (by decide +kernel)
  apply append_trace (a := 16) (b := 87) (g := (shifted (3^272 * 2^421) 1)) (by decide +kernel)
  apply append_trace (a := 16) (b := 71) (g := (shifted (3^288 * 2^405) 1)) (by decide +kernel)
  apply append_trace (a := 16) (b := 55) (g := (shifted (3^304 * 2^389) 1)) (by decide +kernel)
  apply append_trace (a := 16) (b := 39) (g := (shifted (3^320 * 2^373) 1)) (by decide +kernel)
  apply append_trace (a := 16) (b := 23) (g := (shifted (3^336 * 2^357) 1)) (by decide +kernel)
  apply append_trace (a := 16) (b := 7) (g := (shifted (3^352 * 2^341) 1)) (by decide +kernel)
  decide +kernel

private theorem neighbour_half : trace 79 (shifted (3^0 * 2^982) 604462909807314587353088) = some (shifted (3^0 * 2^903) 1) := by
  apply append_trace (a := 16) (b := 63) (g := (shifted (3^0 * 2^966) 9223372036854775808)) (by decide +kernel)
  apply append_trace (a := 16) (b := 47) (g := (shifted (3^0 * 2^950) 140737488355328)) (by decide +kernel)
  apply append_trace (a := 16) (b := 31) (g := (shifted (3^0 * 2^934) 2147483648)) (by decide +kernel)
  apply append_trace (a := 16) (b := 15) (g := (shifted (3^0 * 2^918) 32768)) (by decide +kernel)
  decide +kernel

private theorem nonseed_up : trace 1949 (shifted (3^6 * 2^1949) 941230080562678180929582538195097828193177761486251970426775335459066058225138615442505731270610239558386706184066461335613) = some (shifted (3^978 * 2^0) 1) := by
  apply append_trace (a := 16) (b := 1933) (g := (shifted (3^15 * 2^1933) 282687861262744058765212602223115700566502653188078270475924971433117633423544362911298222482290975116389855008254702125073)) (by decide +kernel)
  apply append_trace (a := 16) (b := 1917) (g := (shifted (3^26 * 2^1917) 764119057603627346467302197967808181888645103520332357482890028602027731446542560678829135407568349745836084673268062093353)) (by decide +kernel)
  apply append_trace (a := 16) (b := 1901) (g := (shifted (3^36 * 2^1901) 688483676642404040245784416012590108220559764370301900894274494917619865633955256126772790781883292909879683896969692971042)) (by decide +kernel)
  apply append_trace (a := 16) (b := 1885) (g := (shifted (3^47 * 2^1885) 1861004911288024116781920958608738706984672555220121320155609801501031590842563961137228692148411250138953496754402011119698)) (by decide +kernel)
  apply append_trace (a := 16) (b := 1869) (g := (shifted (3^57 * 2^1869) 1676795639139504029416742716749380674876982570086562253324411059094763403437233876666141007120842527915268936612711858438212)) (by decide +kernel)
  apply append_trace (a := 16) (b := 1853) (g := (shifted (3^67 * 2^1853) 1510820094231393027237384653951022025616622066971457130379534128242289492943805285389083256980569922346019217499451027357751)) (by decide +kernel)
  apply append_trace (a := 16) (b := 1837) (g := (shifted (3^78 * 2^1837) 4083820300793587960754714649863612346983455647244151554494374576045789441017399214032286555852310486356052647741321581166728)) (by decide +kernel)
  apply append_trace (a := 16) (b := 1821) (g := (shifted (3^87 * 2^1821) 1226529464424441403679428839924094876490407676768594895128063580021808983879783153225669804059463917586459110496405527986213)) (by decide +kernel)
  apply append_trace (a := 16) (b := 1805) (g := (shifted (3^98 * 2^1805) 3315368881750435201074215403839624558801975230659885862537400497590994202687865390693172131038236306895270874742229462679643)) (by decide +kernel)
  apply append_trace (a := 16) (b := 1789) (g := (shifted (3^107 * 2^1789) 995733729545498902324581631374745638899219947282082114140680755524956342948993751297206223376855548532403818169422950957081)) (by decide +kernel)
  apply append_trace (a := 16) (b := 1773) (g := (shifted (3^118 * 2^1773) 2691516769222968964387400241899750758271486145037521366480700283797904072332540833451022199288022306150356127582683830157373)) (by decide +kernel)
  apply append_trace (a := 16) (b := 1757) (g := (shifted (3^127 * 2^1757) 808366768930293245331378157979016024399683560070396927741083125091463407222311420056403655221346176940268854663238003982353)) (by decide +kernel)
  apply append_trace (a := 16) (b := 1741) (g := (shifted (3^138 * 2^1741) 2185054748774637718669397682975902582921306512692117379128260076302756777942059343394954503044064502051358135940988505423913)) (by decide +kernel)
  apply append_trace (a := 16) (b := 1725) (g := (shifted (3^148 * 2^1725) 1968769803777978250880573483002381463911746647155103135988534992150901565257273287477549262241347729211893410784598240002082)) (by decide +kernel)
  apply append_trace (a := 16) (b := 1709) (g := (shifted (3^159 * 2^1709) 5321680670621605120982985699362531573296725209100113757796646244118587640085299546154562670261658114421070587772510138269778)) (by decide +kernel)
  apply append_trace (a := 16) (b := 1693) (g := (shifted (3^169 * 2^1693) 4794920683586657116530217324244051008172581891970102192445894837478004174185132643140880906925669097876736406515181749796932)) (by decide +kernel)
  apply append_trace (a := 16) (b := 1677) (g := (shifted (3^179 * 2^1677) 4320301383134590394195446819752303588586163149092751531398584659702128120139433249585355784195767739265799073308028673458231)) (by decide +kernel)
  apply append_trace (a := 16) (b := 1661) (g := (shifted (3^190 * 2^1661) 11677985063448231270760205349405842953602188772160852898142472484012647859166567716435196244856684382747169623402364432023688)) (by decide +kernel)
  apply append_trace (a := 16) (b := 1645) (g := (shifted (3^199 * 2^1645) 3507351379453301026952714872625048932735471826209137994295322966046462216369255864907744868278718852319527278097972703789093)) (by decide +kernel)
  apply append_trace (a := 16) (b := 1629) (g := (shifted (3^210 * 2^1629) 9480541607910368606896859459547569935413980523643038456351220359286997104540474986279484255691073738584095744830651406221403)) (by decide +kernel)
  apply append_trace (a := 16) (b := 1613) (g := (shifted (3^219 * 2^1613) 2847373969551083149559797435642621140117696817731718840581681371030364441050265032271409433056143255562603096702601800974361)) (by decide +kernel)
  apply append_trace (a := 16) (b := 1597) (g := (shifted (3^230 * 2^1597) 7696590524048854472275839787777456773505090914470227011909837491362243189067555231808217877770944355669379436822140521807933)) (by decide +kernel)
  apply append_trace (a := 16) (b := 1581) (g := (shifted (3^239 * 2^1581) 2311584339673669472927938149151972681776438972008018162161580373267868540808360132258318366823814357797857596663973875286033)) (by decide +kernel)
  apply append_trace (a := 16) (b := 1565) (g := (shifted (3^250 * 2^1565) 6248325058291191499645469044614021372354901650608892721137046484119920477273232610308293513912021515515397333926894837727273)) (by decide +kernel)
  apply append_trace (a := 16) (b := 1549) (g := (shifted (3^261 * 2^1549) 16889526963823085030940184094943848328377590373236290265979986168249382824516621966831714952224317556900117363176691281415903)) (by decide +kernel)
  apply append_trace (a := 16) (b := 1533) (g := (shifted (3^267 * 2^1533) 187873308664352859307180697711396262075611318696430291807547148386441041245614889737248538210625114425356835292904784304080)) (by decide +kernel)
  apply append_trace (a := 16) (b := 1517) (g := (shifted (3^270 * 2^1517) 77401418059349475117399274264643845764793481518609891949520462134306459253411896101466530329694795066599037977728716678)) (by decide +kernel)
  apply append_trace (a := 16) (b := 1501) (g := (shifted (3^276 * 2^1501) 860986843342067983407349715254598443031836670334878711413580580076742687923237186553483590856132592827616862270572425)) (by decide +kernel)
  apply append_trace (a := 16) (b := 1485) (g := (shifted (3^286 * 2^1485) 775763124275295598636178487183666739846602226968448685154121699111199630419604990063425484565182090360686463931503764)) (by decide +kernel)
  apply append_trace (a := 16) (b := 1469) (g := (shifted (3^295 * 2^1469) 232991723253031055724424761401918219610605951437682731168954122979823949059281692801184140208381333687887446129818549)) (by decide +kernel)
  apply append_trace (a := 16) (b := 1453) (g := (shifted (3^300 * 2^1453) 863906688697609657913745376902254140707050265493116816315549497743182672445761891947750031595408082369333639672026)) (by decide +kernel)
  apply append_trace (a := 16) (b := 1437) (g := (shifted (3^308 * 2^1437) 86488216927261611413148245511714010882247265501408987912694095683182090971628475541216857258567389349749725492676)) (by decide +kernel)
  apply append_trace (a := 16) (b := 1421) (g := (shifted (3^317 * 2^1421) 25975762539356846579666090643418378848194472150638322587365080037415666146767628236049978659368620675218564557986)) (by decide +kernel)
  apply append_trace (a := 16) (b := 1405) (g := (shifted (3^326 * 2^1405) 7801527924532483081475336641455138410476864552932954459947309423468819530743823647616145781743660900120956515422)) (by decide +kernel)
  apply append_trace (a := 16) (b := 1389) (g := (shifted (3^333 * 2^1389) 260344567427864692675576190717504695186048931537847464048839808794041569728649022176155255503439123360664854418)) (by decide +kernel)
  apply append_trace (a := 16) (b := 1373) (g := (shifted (3^342 * 2^1373) 78191560679361888823446138944895094533493059073783136518452666572465823623184184318439695649325443498351537009)) (by decide +kernel)
  apply append_trace (a := 16) (b := 1357) (g := (shifted (3^349 * 2^1357) 2609328357021552289686229032478112361827839968786067498258300503448223209593258836432306127701946181196515067)) (by decide +kernel)
  apply append_trace (a := 16) (b := 1341) (g := (shifted (3^355 * 2^1341) 29025274235057245165729690012764647091255116840286914157566849777431560055442591732164782212749004609562064)) (by decide +kernel)
  apply append_trace (a := 16) (b := 1325) (g := (shifted (3^361 * 2^1325) 322867201497752864468642334278952449486159975838762823804721580318414417730982198680849094132904424444132)) (by decide +kernel)
  apply append_trace (a := 16) (b := 1309) (g := (shifted (3^372 * 2^1309) 872725771235998942291665399025170739274975299681233489204941006296785871243138176722967139867578431350756)) (by decide +kernel)
  apply append_trace (a := 16) (b := 1293) (g := (shifted (3^378 * 2^1293) 9707902332016650832071290220479575636771499534112842004858428857274732973270381634995163649955210517192)) (by decide +kernel)
  apply append_trace (a := 16) (b := 1277) (g := (shifted (3^386 * 2^1277) 971886401372699678180232774910987789197659430592565252592104366036674851038009245410206126516054324390)) (by decide +kernel)
  apply append_trace (a := 16) (b := 1261) (g := (shifted (3^393 * 2^1261) 32432793576081759585268693217931065291981219096465152090742984749179197680971164241212780741739056509)) (by decide +kernel)
  apply append_trace (a := 16) (b := 1245) (g := (shifted (3^398 * 2^1245) 120257092880063897388004950743976575713370303961807738617714619355019302924743544168315211795693828)) (by decide +kernel)
  apply append_trace (a := 16) (b := 1229) (g := (shifted (3^409 * 2^1229) 325060779303355090798842056418506141020147846007116019789311091230523749621727670574715192016170863)) (by decide +kernel)
  apply append_trace (a := 16) (b := 1213) (g := (shifted (3^419 * 2^1213) 292885039628354107003491586142827897965983736555087186470627298371447706472982745662938802694135634)) (by decide +kernel)
  apply append_trace (a := 16) (b := 1197) (g := (shifted (3^425 * 2^1197) 3257952787613985351647115574617333032489046385935341780656239326672140167523260827457922167419813)) (by decide +kernel)
  apply append_trace (a := 16) (b := 1181) (g := (shifted (3^436 * 2^1181) 8806405066947245225345330546520030131627458192890746924101422546417077854251756069972054110594440)) (by decide +kernel)
  apply append_trace (a := 16) (b := 1165) (g := (shifted (3^442 * 2^1165) 97959431362984340961864409918412810759833023416402504084319107610138698665611727523950614114736)) (by decide +kernel)
  apply append_trace (a := 16) (b := 1149) (g := (shifted (3^448 * 2^1149) 1089667136590813973406969525612227463438694367531698997153757163204820424304671468581542933495)) (by decide +kernel)
  apply append_trace (a := 16) (b := 1133) (g := (shifted (3^456 * 2^1133) 109089753466374671623582871361416998102131252218253740239346324886883953916365806661430407511)) (by decide +kernel)
  apply append_trace (a := 16) (b := 1117) (g := (shifted (3^466 * 2^1117) 98291638983702972178664321457219121107982609744806901663103655063562173382682564049542299393)) (by decide +kernel)
  apply append_trace (a := 16) (b := 1101) (g := (shifted (3^477 * 2^1101) 265687087570892798042813851214324884749081350226796084730740710198133061648896303919742884983)) (by decide +kernel)
  apply append_trace (a := 16) (b := 1085) (g := (shifted (3^487 * 2^1085) 239388379424646741205293504338907930290962290184663116565940982002098986164942594149122583240)) (by decide +kernel)
  apply append_trace (a := 16) (b := 1069) (g := (shifted (3^497 * 2^1069) 215692816416106650107290285304384984981552616472079046174655899753447617096766589994988089248)) (by decide +kernel)
  apply append_trace (a := 16) (b := 1053) (g := (shifted (3^500 * 2^1053) 88862702075727532240247157336706460487395029369295261332942341512193079553416411283335547)) (by decide +kernel)
  apply append_trace (a := 16) (b := 1037) (g := (shifted (3^506 * 2^1037) 988478238116537033128969996619552760243392584384403160273971053503246383582161923607660)) (by decide +kernel)
  apply append_trace (a := 16) (b := 1021) (g := (shifted (3^512 * 2^1021) 10995493096724784807602220573969329257468157867679289304195021026670327966787659337005)) (by decide +kernel)
  apply append_trace (a := 16) (b := 1005) (g := (shifted (3^517 * 2^1005) 40770032081666911441762384025185348656688878812348439039907685996717677245016498091)) (by decide +kernel)
  apply append_trace (a := 16) (b := 989) (g := (shifted (3^523 * 2^989) 453511861992419104630199858922731310588473398654205506288035630670275676141617233)) (by decide +kernel)
  apply append_trace (a := 16) (b := 973) (g := (shifted (3^530 * 2^973) 15134131502951363858432725394653524417983876386363944126158659733213697871730299)) (by decide +kernel)
  apply append_trace (a := 16) (b := 957) (g := (shifted (3^539 * 2^957) 4545366064034907452782155364119954240710092756848167606127638237439654773090623)) (by decide +kernel)
  apply append_trace (a := 16) (b := 941) (g := (shifted (3^546 * 2^941) 151683282196721536243203335286412657538344922778731423257463757709968948192583)) (by decide +kernel)
  apply append_trace (a := 16) (b := 925) (g := (shifted (3^553 * 2^925) 5061818514468841549131556614248420441228642976640100443482562837397797999529)) (by decide +kernel)
  apply append_trace (a := 16) (b := 909) (g := (shifted (3^560 * 2^909) 168917802294057563292704991384297111587021517790403742521612013632034061049)) (by decide +kernel)
  apply append_trace (a := 16) (b := 893) (g := (shifted (3^570 * 2^893) 152197682306851273420271866397878420137054956115807351564921078383758228618)) (by decide +kernel)
  apply append_trace (a := 16) (b := 877) (g := (shifted (3^577 * 2^877) 5078984545976009139558938168520509412227465652851420255622595190815418182)) (by decide +kernel)
  apply append_trace (a := 16) (b := 861) (g := (shifted (3^584 * 2^861) 169490649445335876285024990456456818916953542828156373581643916050923454)) (by decide +kernel)
  apply append_trace (a := 16) (b := 845) (g := (shifted (3^591 * 2^845) 5656067662612145407643885103275620467702902193682525467270740423635400)) (by decide +kernel)
  apply append_trace (a := 16) (b := 829) (g := (shifted (3^599 * 2^829) 566245421362278534233879549600087675302104817089096826030934569083736)) (by decide +kernel)
  apply append_trace (a := 16) (b := 813) (g := (shifted (3^605 * 2^813) 6298719973344437430671664301429197926257849298979974154305287183561)) (by decide +kernel)
  apply append_trace (a := 16) (b := 797) (g := (shifted (3^614 * 2^797) 1891749652638833037535253424759382671852619136838116932360702020782)) (by decide +kernel)
  apply append_trace (a := 16) (b := 781) (g := (shifted (3^624 * 2^781) 1704497150248267395529467460306042288058857840136016338180039880751)) (by decide +kernel)
  apply append_trace (a := 16) (b := 765) (g := (shifted (3^632 * 2^765) 170642178387128942597485900986754508239046726823919726483142725487)) (by decide +kernel)
  apply append_trace (a := 16) (b := 749) (g := (shifted (3^641 * 2^749) 51250457720853561052647628618198989649492747864917174932368442774)) (by decide +kernel)
  apply append_trace (a := 16) (b := 733) (g := (shifted (3^647 * 2^733) 570092524391208587759096088602707877418216143700021675501962200)) (by decide +kernel)
  apply append_trace (a := 16) (b := 717) (g := (shifted (3^654 * 2^717) 19024541486260577109209337551485017820947856235839041203655871)) (by decide +kernel)
  apply append_trace (a := 16) (b := 701) (g := (shifted (3^660 * 2^701) 211622478385680552865808213425179717887435717711283279990616)) (by decide +kernel)
  apply append_trace (a := 16) (b := 685) (g := (shifted (3^667 * 2^685) 7062047732993825822716103557752503097836638101723885091231)) (by decide +kernel)
  apply append_trace (a := 16) (b := 669) (g := (shifted (3^673 * 2^669) 78555798299446091076050407312035747655073687380320926384)) (by decide +kernel)
  apply append_trace (a := 16) (b := 653) (g := (shifted (3^675 * 2^653) 10787997202987897028876551297124049818354235632673467)) (by decide +kernel)
  apply append_trace (a := 16) (b := 637) (g := (shifted (3^681 * 2^637) 120001983047152358002487272576956669884952358645919)) (by decide +kernel)
  apply append_trace (a := 16) (b := 621) (g := (shifted (3^693 * 2^621) 973113614998805180194089334496619104008925879381470)) (by decide +kernel)
  apply append_trace (a := 16) (b := 605) (g := (shifted (3^697 * 2^605) 1202731366194201959163226869113558157725875796965)) (by decide +kernel)
  apply append_trace (a := 16) (b := 589) (g := (shifted (3^709 * 2^589) 9753124389367872366022711952950721144103960562348)) (by decide +kernel)
  apply append_trace (a := 16) (b := 573) (g := (shifted (3^711 * 2^573) 1339387809819196339328070183968452305556268998)) (by decide +kernel)
  apply append_trace (a := 16) (b := 557) (g := (shifted (3^719 * 2^557) 134090018008785204808524604446670769908976452)) (by decide +kernel)
  apply append_trace (a := 16) (b := 541) (g := (shifted (3^729 * 2^541) 120817283224498864116494283568900486638719942)) (by decide +kernel)
  apply append_trace (a := 16) (b := 525) (g := (shifted (3^733 * 2^525) 149325560625982787985779372697157889064580)) (by decide +kernel)
  apply append_trace (a := 16) (b := 509) (g := (shifted (3^742 * 2^509) 44848251492328174071107412609835185706451)) (by decide +kernel)
  apply append_trace (a := 16) (b := 493) (g := (shifted (3^749 * 2^493) 1496629730433986155601683218043663805236)) (by decide +kernel)
  apply append_trace (a := 16) (b := 477) (g := (shifted (3^756 * 2^477) 49943988349290889317335223356040843841)) (by decide +kernel)
  apply append_trace (a := 16) (b := 461) (g := (shifted (3^766 * 2^461) 45000344360920375416554681456769650084)) (by decide +kernel)
  apply append_trace (a := 16) (b := 445) (g := (shifted (3^771 * 2^445) 166856135249384326572002984527511977)) (by decide +kernel)
  apply append_trace (a := 16) (b := 429) (g := (shifted (3^778 * 2^429) 5568151363989311557204750475489329)) (by decide +kernel)
  apply append_trace (a := 16) (b := 413) (g := (shifted (3^786 * 2^413) 557443864427701921490789304652183)) (by decide +kernel)
  apply append_trace (a := 16) (b := 397) (g := (shifted (3^796 * 2^397) 502265972146474773591760523230081)) (by decide +kernel)
  apply append_trace (a := 16) (b := 381) (g := (shifted (3^805 * 2^381) 150849931789536483285623510417750)) (by decide +kernel)
  apply append_trace (a := 16) (b := 365) (g := (shifted (3^810 * 2^365) 559334311292379233374122818473)) (by decide +kernel)
  apply append_trace (a := 16) (b := 349) (g := (shifted (3^816 * 2^349) 6221843153871833208156364969)) (by decide +kernel)
  apply append_trace (a := 16) (b := 333) (g := (shifted (3^824 * 2^333) 622886855049943507060453957)) (by decide +kernel)
  apply append_trace (a := 16) (b := 317) (g := (shifted (3^832 * 2^317) 62359018798563832852533544)) (by decide +kernel)
  apply append_trace (a := 16) (b := 301) (g := (shifted (3^837 * 2^301) 231220116699997121935511)) (by decide +kernel)
  apply append_trace (a := 16) (b := 285) (g := (shifted (3^845 * 2^285) 23148119898508928177167)) (by decide +kernel)
  apply append_trace (a := 16) (b := 269) (g := (shifted (3^851 * 2^269) 257491751190384042986)) (by decide +kernel)
  apply append_trace (a := 16) (b := 253) (g := (shifted (3^858 * 2^253) 8592749936727446014)) (by decide +kernel)
  apply append_trace (a := 16) (b := 237) (g := (shifted (3^864 * 2^237) 95582804929722719)) (by decide +kernel)
  apply append_trace (a := 16) (b := 221) (g := (shifted (3^872 * 2^221) 9569073229124614)) (by decide +kernel)
  apply append_trace (a := 16) (b := 205) (g := (shifted (3^882 * 2^205) 8621890336709272)) (by decide +kernel)
  apply append_trace (a := 16) (b := 189) (g := (shifted (3^889 * 2^189) 287720858251693)) (by decide +kernel)
  apply append_trace (a := 16) (b := 173) (g := (shifted (3^897 * 2^173) 28804573837117)) (by decide +kernel)
  apply append_trace (a := 16) (b := 157) (g := (shifted (3^905 * 2^157) 2883709853290)) (by decide +kernel)
  apply append_trace (a := 16) (b := 141) (g := (shifted (3^912 * 2^141) 96232199846)) (by decide +kernel)
  apply append_trace (a := 16) (b := 125) (g := (shifted (3^918 * 2^125) 1070454005)) (by decide +kernel)
  apply append_trace (a := 16) (b := 109) (g := (shifted (3^929 * 2^109) 2893489300)) (by decide +kernel)
  apply append_trace (a := 16) (b := 93) (g := (shifted (3^938 * 2^93) 869026942)) (by decide +kernel)
  apply append_trace (a := 16) (b := 77) (g := (shifted (3^948 * 2^77) 783007372)) (by decide +kernel)
  apply append_trace (a := 16) (b := 61) (g := (shifted (3^954 * 2^61) 8709904)) (by decide +kernel)
  apply append_trace (a := 16) (b := 45) (g := (shifted (3^961 * 2^45) 290656)) (by decide +kernel)
  apply append_trace (a := 16) (b := 29) (g := (shifted (3^965 * 2^29) 359)) (by decide +kernel)
  apply append_trace (a := 16) (b := 13) (g := (shifted (3^974 * 2^13) 106)) (by decide +kernel)
  decide +kernel

private theorem nonseed_minus : trace 978 (shifted (3^0 * 2^978) 1) = some (shifted (3^978 * 2^0) 1) := by
  apply append_trace (a := 16) (b := 962) (g := (shifted (3^16 * 2^962) 1)) (by decide +kernel)
  apply append_trace (a := 16) (b := 946) (g := (shifted (3^32 * 2^946) 1)) (by decide +kernel)
  apply append_trace (a := 16) (b := 930) (g := (shifted (3^48 * 2^930) 1)) (by decide +kernel)
  apply append_trace (a := 16) (b := 914) (g := (shifted (3^64 * 2^914) 1)) (by decide +kernel)
  apply append_trace (a := 16) (b := 898) (g := (shifted (3^80 * 2^898) 1)) (by decide +kernel)
  apply append_trace (a := 16) (b := 882) (g := (shifted (3^96 * 2^882) 1)) (by decide +kernel)
  apply append_trace (a := 16) (b := 866) (g := (shifted (3^112 * 2^866) 1)) (by decide +kernel)
  apply append_trace (a := 16) (b := 850) (g := (shifted (3^128 * 2^850) 1)) (by decide +kernel)
  apply append_trace (a := 16) (b := 834) (g := (shifted (3^144 * 2^834) 1)) (by decide +kernel)
  apply append_trace (a := 16) (b := 818) (g := (shifted (3^160 * 2^818) 1)) (by decide +kernel)
  apply append_trace (a := 16) (b := 802) (g := (shifted (3^176 * 2^802) 1)) (by decide +kernel)
  apply append_trace (a := 16) (b := 786) (g := (shifted (3^192 * 2^786) 1)) (by decide +kernel)
  apply append_trace (a := 16) (b := 770) (g := (shifted (3^208 * 2^770) 1)) (by decide +kernel)
  apply append_trace (a := 16) (b := 754) (g := (shifted (3^224 * 2^754) 1)) (by decide +kernel)
  apply append_trace (a := 16) (b := 738) (g := (shifted (3^240 * 2^738) 1)) (by decide +kernel)
  apply append_trace (a := 16) (b := 722) (g := (shifted (3^256 * 2^722) 1)) (by decide +kernel)
  apply append_trace (a := 16) (b := 706) (g := (shifted (3^272 * 2^706) 1)) (by decide +kernel)
  apply append_trace (a := 16) (b := 690) (g := (shifted (3^288 * 2^690) 1)) (by decide +kernel)
  apply append_trace (a := 16) (b := 674) (g := (shifted (3^304 * 2^674) 1)) (by decide +kernel)
  apply append_trace (a := 16) (b := 658) (g := (shifted (3^320 * 2^658) 1)) (by decide +kernel)
  apply append_trace (a := 16) (b := 642) (g := (shifted (3^336 * 2^642) 1)) (by decide +kernel)
  apply append_trace (a := 16) (b := 626) (g := (shifted (3^352 * 2^626) 1)) (by decide +kernel)
  apply append_trace (a := 16) (b := 610) (g := (shifted (3^368 * 2^610) 1)) (by decide +kernel)
  apply append_trace (a := 16) (b := 594) (g := (shifted (3^384 * 2^594) 1)) (by decide +kernel)
  apply append_trace (a := 16) (b := 578) (g := (shifted (3^400 * 2^578) 1)) (by decide +kernel)
  apply append_trace (a := 16) (b := 562) (g := (shifted (3^416 * 2^562) 1)) (by decide +kernel)
  apply append_trace (a := 16) (b := 546) (g := (shifted (3^432 * 2^546) 1)) (by decide +kernel)
  apply append_trace (a := 16) (b := 530) (g := (shifted (3^448 * 2^530) 1)) (by decide +kernel)
  apply append_trace (a := 16) (b := 514) (g := (shifted (3^464 * 2^514) 1)) (by decide +kernel)
  apply append_trace (a := 16) (b := 498) (g := (shifted (3^480 * 2^498) 1)) (by decide +kernel)
  apply append_trace (a := 16) (b := 482) (g := (shifted (3^496 * 2^482) 1)) (by decide +kernel)
  apply append_trace (a := 16) (b := 466) (g := (shifted (3^512 * 2^466) 1)) (by decide +kernel)
  apply append_trace (a := 16) (b := 450) (g := (shifted (3^528 * 2^450) 1)) (by decide +kernel)
  apply append_trace (a := 16) (b := 434) (g := (shifted (3^544 * 2^434) 1)) (by decide +kernel)
  apply append_trace (a := 16) (b := 418) (g := (shifted (3^560 * 2^418) 1)) (by decide +kernel)
  apply append_trace (a := 16) (b := 402) (g := (shifted (3^576 * 2^402) 1)) (by decide +kernel)
  apply append_trace (a := 16) (b := 386) (g := (shifted (3^592 * 2^386) 1)) (by decide +kernel)
  apply append_trace (a := 16) (b := 370) (g := (shifted (3^608 * 2^370) 1)) (by decide +kernel)
  apply append_trace (a := 16) (b := 354) (g := (shifted (3^624 * 2^354) 1)) (by decide +kernel)
  apply append_trace (a := 16) (b := 338) (g := (shifted (3^640 * 2^338) 1)) (by decide +kernel)
  apply append_trace (a := 16) (b := 322) (g := (shifted (3^656 * 2^322) 1)) (by decide +kernel)
  apply append_trace (a := 16) (b := 306) (g := (shifted (3^672 * 2^306) 1)) (by decide +kernel)
  apply append_trace (a := 16) (b := 290) (g := (shifted (3^688 * 2^290) 1)) (by decide +kernel)
  apply append_trace (a := 16) (b := 274) (g := (shifted (3^704 * 2^274) 1)) (by decide +kernel)
  apply append_trace (a := 16) (b := 258) (g := (shifted (3^720 * 2^258) 1)) (by decide +kernel)
  apply append_trace (a := 16) (b := 242) (g := (shifted (3^736 * 2^242) 1)) (by decide +kernel)
  apply append_trace (a := 16) (b := 226) (g := (shifted (3^752 * 2^226) 1)) (by decide +kernel)
  apply append_trace (a := 16) (b := 210) (g := (shifted (3^768 * 2^210) 1)) (by decide +kernel)
  apply append_trace (a := 16) (b := 194) (g := (shifted (3^784 * 2^194) 1)) (by decide +kernel)
  apply append_trace (a := 16) (b := 178) (g := (shifted (3^800 * 2^178) 1)) (by decide +kernel)
  apply append_trace (a := 16) (b := 162) (g := (shifted (3^816 * 2^162) 1)) (by decide +kernel)
  apply append_trace (a := 16) (b := 146) (g := (shifted (3^832 * 2^146) 1)) (by decide +kernel)
  apply append_trace (a := 16) (b := 130) (g := (shifted (3^848 * 2^130) 1)) (by decide +kernel)
  apply append_trace (a := 16) (b := 114) (g := (shifted (3^864 * 2^114) 1)) (by decide +kernel)
  apply append_trace (a := 16) (b := 98) (g := (shifted (3^880 * 2^98) 1)) (by decide +kernel)
  apply append_trace (a := 16) (b := 82) (g := (shifted (3^896 * 2^82) 1)) (by decide +kernel)
  apply append_trace (a := 16) (b := 66) (g := (shifted (3^912 * 2^66) 1)) (by decide +kernel)
  apply append_trace (a := 16) (b := 50) (g := (shifted (3^928 * 2^50) 1)) (by decide +kernel)
  apply append_trace (a := 16) (b := 34) (g := (shifted (3^944 * 2^34) 1)) (by decide +kernel)
  apply append_trace (a := 16) (b := 18) (g := (shifted (3^960 * 2^18) 1)) (by decide +kernel)
  apply append_trace (a := 16) (b := 2) (g := (shifted (3^976 * 2^2) 1)) (by decide +kernel)
  decide +kernel

private theorem nonseed_half : trace 399 (shifted (3^0 * 2^1949) 1291124939043454294827959586001505937164852896414611756415329678270323811008420597314822676640068915717951585986373746688) = some (shifted (3^0 * 2^1550) 1) := by
  apply append_trace (a := 16) (b := 383) (g := (shifted (3^0 * 2^1933) 19701003098197239606139520050071806902539869635232723333974146702122860885748605305707133127442457820403313995153408)) (by decide +kernel)
  apply append_trace (a := 16) (b := 367) (g := (shifted (3^0 * 2^1917) 300613450595050653169853516389035139504087366260264943450533244356122755214669880763353471793250393988087676928)) (by decide +kernel)
  apply append_trace (a := 16) (b := 351) (g := (shifted (3^0 * 2^1901) 4586997231980143023221641790604173881593129978336562247475177678773845752176969616140037106220251373109248)) (by decide +kernel)
  apply append_trace (a := 16) (b := 335) (g := (shifted (3^0 * 2^1885) 69992023193056381579920071267763883691301421788582797965624659405118495974380029543152421664737722368)) (by decide +kernel)
  apply append_trace (a := 16) (b := 319) (g := (shifted (3^0 * 2^1869) 1067993517960455041197510853084776057301352261178326384973520803911109862890320275011481043468288)) (by decide +kernel)
  apply append_trace (a := 16) (b := 303) (g := (shifted (3^0 * 2^1853) 16296287810675888690147565507275025288411747149327490005089123594835050398106693649467179008)) (by decide +kernel)
  apply append_trace (a := 16) (b := 287) (g := (shifted (3^0 * 2^1837) 248661618204893321077691124073410420050228075398673858720231988446579748506266687766528)) (by decide +kernel)
  apply append_trace (a := 16) (b := 271) (g := (shifted (3^0 * 2^1821) 3794275180128377091639574036764685364535950857523710002444946112771297432041422848)) (by decide +kernel)
  apply append_trace (a := 16) (b := 255) (g := (shifted (3^0 * 2^1805) 57896044618658097711785492504343953926634992332820282019728792003956564819968)) (by decide +kernel)
  apply append_trace (a := 16) (b := 239) (g := (shifted (3^0 * 2^1789) 883423532389192164791648750371459257913741948437809479060803100646309888)) (by decide +kernel)
  apply append_trace (a := 16) (b := 223) (g := (shifted (3^0 * 2^1773) 13479973333575319897333507543509815336818572211270286240551805124608)) (by decide +kernel)
  apply append_trace (a := 16) (b := 207) (g := (shifted (3^0 * 2^1757) 205688069665150755269371147819668813122841983204197482918576128)) (by decide +kernel)
  apply append_trace (a := 16) (b := 191) (g := (shifted (3^0 * 2^1741) 3138550867693340381917894711603833208051177722232017256448)) (by decide +kernel)
  apply append_trace (a := 16) (b := 175) (g := (shifted (3^0 * 2^1725) 47890485652059026823698344598447161988085597568237568)) (by decide +kernel)
  apply append_trace (a := 16) (b := 159) (g := (shifted (3^0 * 2^1709) 730750818665451459101842416358141509827966271488)) (by decide +kernel)
  apply append_trace (a := 16) (b := 143) (g := (shifted (3^0 * 2^1693) 11150372599265311570767859136324180752990208)) (by decide +kernel)
  apply append_trace (a := 16) (b := 127) (g := (shifted (3^0 * 2^1677) 170141183460469231731687303715884105728)) (by decide +kernel)
  apply append_trace (a := 16) (b := 111) (g := (shifted (3^0 * 2^1661) 2596148429267413814265248164610048)) (by decide +kernel)
  apply append_trace (a := 16) (b := 95) (g := (shifted (3^0 * 2^1645) 39614081257132168796771975168)) (by decide +kernel)
  apply append_trace (a := 16) (b := 79) (g := (shifted (3^0 * 2^1629) 604462909807314587353088)) (by decide +kernel)
  apply append_trace (a := 16) (b := 63) (g := (shifted (3^0 * 2^1613) 9223372036854775808)) (by decide +kernel)
  apply append_trace (a := 16) (b := 47) (g := (shifted (3^0 * 2^1597) 140737488355328)) (by decide +kernel)
  apply append_trace (a := 16) (b := 31) (g := (shifted (3^0 * 2^1581) 2147483648)) (by decide +kernel)
  apply append_trace (a := 16) (b := 15) (g := (shifted (3^0 * 2^1565) 32768)) (by decide +kernel)
  decide +kernel

private theorem neighbour_in : trace 30 ⟨83382330748690,190210142896128⟩ = some ⟨123808502879,282429536481⟩ :=
  append_trace (a := 12) (b := 18) (f := ⟨83382330748690,190210142896128⟩) (g := ⟨44520790368016,101559956668416⟩) (j := ⟨123808502879,282429536481⟩) (by decide +kernel) (by decide +kernel)

private theorem neighbour_upperIn : trace 30 ⟨750440976738209,1711891286065152⟩ = some ⟨371425508633,847288609443⟩ :=
  append_trace (a := 12) (b := 18) (f := ⟨750440976738209,1711891286065152⟩) (g := ⟨44520790368014,101559956668416⟩) (j := ⟨371425508633,847288609443⟩) (by decide +kernel) (by decide +kernel)

private theorem nonseed_in : trace 25 ⟨19168884946,220150628352⟩ = some ⟨101200058,1162261467⟩ :=
  append_trace (a := 12) (b := 13) (f := ⟨19168884946,220150628352⟩) (g := ⟨10234949069,117546246144⟩) (j := ⟨101200058,1162261467⟩) (by decide +kernel) (by decide +kernel)

private theorem nonseed_upperIn : trace 25 ⟨172519964513,1981355655168⟩ = some ⟨73774842221,847288609443⟩ :=
  append_trace (a := 12) (b := 13) (f := ⟨172519964513,1981355655168⟩) (g := ⟨276343624802,3173748645888⟩) (j := ⟨73774842221,847288609443⟩) (by decide +kernel) (by decide +kernel)

private theorem scaled_offset (x y p a b z : Nat) (h : x+a=z) (g : y+b=p*x) :
    y=p*z-(p*a+b) := by
  rw [← h, Nat.mul_add, ← g]
  omega

private theorem neighbour_raw (s : Nat) : 9*(83382330748690+190210142896128*s)-1 = 750440976738209+1711891286065152*s := by
  omega

private theorem neighbour_coeff (s : Nat) : 371425508633+847288609443*s+4=3^1*(123808502879+282429536481*s) := by
  rw [Nat.mul_add, ← Nat.mul_assoc]
  omega

private theorem nonseed_raw (s : Nat) : 9*(19168884946+220150628352*s)-1 = 172519964513+1981355655168*s := by
  omega

private theorem nonseed_coeff (s : Nat) : 73774842221+847288609443*s+61=3^6*(101200058+1162261467*s) := by
  rw [Nat.mul_add, ← Nat.mul_assoc]
  omega

/-- Both original ports on the neighbour binary address have the label of one. -/
theorem neighbour {P : ℕ → Prop} {s w R : ℕ} (inv : Inv P) (pool : Pool P R)
    (pos : 0 < w) (address : 123808502879 + 282429536481 * s + 2^79 = 2^982 * w)
    (room : L * (6144 * (2^903 * w)) ≤ R) :
    (P (83382330748690 + 190210142896128 * s) ↔ P 1) ∧
    (P (9 * (83382330748690 + 190210142896128 * s) - 1) ↔ P 1) := by
  obtain ⟨z, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt pos)
  let low : Form := ⟨83382330748690, 190210142896128⟩
  let high : Form := ⟨750440976738209, 1711891286065152⟩
  let x : Form := ⟨123808502879, 282429536481⟩
  let y : Form := ⟨371425508633, 847288609443⟩
  have lo := trace_label inv s 30 low x neighbour_in
  have hi := trace_label inv s 30 high y neighbour_upperIn
  have b := trace_label inv z 79 (shifted (3^0 * 2^982) 604462909807314587353088) (shifted (3^0 * 2^903) 1) neighbour_half
  have c1 := trace_label inv z 648 (shifted (3^1 * 2^982) 1813388729421943762059268) (shifted (3^359 * 2^334) 1) neighbour_up
  have c2 := trace_label inv z 359 (shifted (3^0 * 2^693) 1) (shifted (3^359 * 2^334) 1) neighbour_minus
  have c := c1.trans c2.symm
  simp only [Nat.pow_zero,Nat.one_mul] at b c
  rw [show 604462909807314587353088 = (2^79 : Nat) by decide +kernel] at b
  rw [show 1813388729421943762059268 = (3^1*2^79+4 : Nat) by decide +kernel] at c
  rw [eval (2^982) (2^79) z (by decide +kernel), eval (2^903) 1 z (by decide +kernel)] at b
  rw [eval (3^1*2^982) (3^1*2^79+4) z (by decide +kernel), eval (2^693) 1 z (by decide +kernel)] at c
  have toB : value x s = 2^982*(z+1)-2^79 :=
    Nat.eq_sub_of_add_eq address
  have toC : value y s = (3^1*2^982)*(z+1)-(3^1*2^79+4) := by
    rw [Nat.mul_assoc]
    exact scaled_offset _ _ _ _ _ _ address (neighbour_coeff s)
  have lower := Row314MersenneCofactors.anchored inv pool (n := 903) (by decide) (Nat.zero_lt_succ z) room
  have upper := Row314MersenneCofactors.anchored inv pool (n := 693) (by decide) (Nat.zero_lt_succ z)
    ((Nat.mul_le_mul_left L (Nat.mul_le_mul_left 6144
       (Nat.mul_le_mul_right (z+1) (by decide +kernel : 2^693 ≤ 2^903)))).trans room)
  rw [toB] at lo
  rw [toC] at hi
  constructor
  · exact lo.trans (b.trans lower)
  · rw [neighbour_raw]
    exact hi.trans (c.trans upper)

/-- Both original ports on the nonseed binary address have the label of one. -/
theorem nonseed {P : ℕ → Prop} {s w R : ℕ} (inv : Inv P) (pool : Pool P R)
    (pos : 0 < w) (address : 101200058 + 1162261467 * s + 2^399 = 2^1949 * w)
    (room : L * (6144 * (2^1550 * w)) ≤ R) :
    (P (19168884946 + 220150628352 * s) ↔ P 1) ∧
    (P (9 * (19168884946 + 220150628352 * s) - 1) ↔ P 1) := by
  obtain ⟨z, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt pos)
  let low : Form := ⟨19168884946, 220150628352⟩
  let high : Form := ⟨172519964513, 1981355655168⟩
  let x : Form := ⟨101200058, 1162261467⟩
  let y : Form := ⟨73774842221, 847288609443⟩
  have lo := trace_label inv s 25 low x nonseed_in
  have hi := trace_label inv s 25 high y nonseed_upperIn
  have b := trace_label inv z 399 (shifted (3^0 * 2^1949) 1291124939043454294827959586001505937164852896414611756415329678270323811008420597314822676640068915717951585986373746688) (shifted (3^0 * 2^1550) 1) nonseed_half
  have c1 := trace_label inv z 1949 (shifted (3^6 * 2^1949) 941230080562678180929582538195097828193177761486251970426775335459066058225138615442505731270610239558386706184066461335613) (shifted (3^978 * 2^0) 1) nonseed_up
  have c2 := trace_label inv z 978 (shifted (3^0 * 2^978) 1) (shifted (3^978 * 2^0) 1) nonseed_minus
  have c := c1.trans c2.symm
  simp only [Nat.pow_zero,Nat.one_mul] at b c
  rw [show 1291124939043454294827959586001505937164852896414611756415329678270323811008420597314822676640068915717951585986373746688 = (2^399 : Nat) by decide +kernel] at b
  rw [show 941230080562678180929582538195097828193177761486251970426775335459066058225138615442505731270610239558386706184066461335613 = (3^6*2^399+61 : Nat) by decide +kernel] at c
  rw [eval (2^1949) (2^399) z (by decide +kernel), eval (2^1550) 1 z (by decide +kernel)] at b
  rw [eval (3^6*2^1949) (3^6*2^399+61) z (by decide +kernel), eval (2^978) 1 z (by decide +kernel)] at c
  have toB : value x s = 2^1949*(z+1)-2^399 :=
    Nat.eq_sub_of_add_eq address
  have toC : value y s = (3^6*2^1949)*(z+1)-(3^6*2^399+61) := by
    rw [Nat.mul_assoc]
    exact scaled_offset _ _ _ _ _ _ address (nonseed_coeff s)
  have lower := Row314MersenneCofactors.anchored inv pool (n := 1550) (by decide) (Nat.zero_lt_succ z) room
  have upper := Row314MersenneCofactors.anchored inv pool (n := 978) (by decide) (Nat.zero_lt_succ z)
    ((Nat.mul_le_mul_left L (Nat.mul_le_mul_left 6144
       (Nat.mul_le_mul_right (z+1) (by decide +kernel : 2^978 ≤ 2^1550)))).trans room)
  rw [toB] at lo
  rw [toC] at hi
  constructor
  · exact lo.trans (b.trans lower)
  · rw [nonseed_raw]
    exact hi.trans (c.trans upper)

end CollatzConjecture.Row314MersenneSignedBuyers
