import Collatz.Community.Ledger.Row314CostedPointed
import Collatz.Community.Ledger.Row314BoardB16IssuerTest
import Collatz.Community.Ledger.Row314TwoFamilyIndependentPointed
import Collatz.Community.Ledger.Row314GraphModularAvoid
import Collatz.Community.Ledger.Row314TwoFamilyIndependentFootprints
import Collatz.Community.Ledger.Row314CriticalOriginal



/-! Three signed rows at the original price, with a shared source-guard proof. -/

namespace CollatzConjecture.Row314SignedThreeOrigins
open ThreeHeightSixGateCertificates (Form value)
open Row314EnvelopePaths (Claim Edge)
open Row314EnvelopeFootprintBatch (Node Header)
open Row314AffineTerminals (Terminal)
open private offset stride from Collatz.Community.Ledger.Row224HeightThreeDAG
set_option maxRecDepth 32000
set_option maxHeartbeats 90000000

private structure Ray where
  index : ℕ
  start : ℕ
  step : ℕ
  claimStart : ℕ
  claimStep : ℕ
  claimFee : ℕ

private structure Ticket where
  index : ℕ
  a : ℕ
  b : ℕ
  c : ℕ
  d : ℕ
  start : ℕ
  step : ℕ
  g : ℕ
  m : ℤ
  constant : ℤ
  inU : ℤ
  inT : ℤ

def sourceRays : List (ℕ × ℕ) := [
  (3550258,191102976),
  (5909554,191102976),
  (10628146,573308928),
  (12987442,191102976),
  (17706034,191102976),
  (20065330,191102976),
  (22424626,573308928),
  (24783922,191102976),
  (24783922,573308928),
  (26447410,573308928),
  (27143218,191102976),
  (29502514,63700992),
  (31861810,191102976),
  (33525298,63700992),
  (34221106,191102976),
  (36580402,191102976),
  (38939698,191102976),
  (40603186,191102976),
  (41298994,191102976),
  (41298994,573308928),
  (46017586,191102976),
  (53095474,191102976),
  (53095474,573308928),
  (54758962,63700992),
  (54758962,191102976),
  (55454770,191102976),
  (57814066,191102976),
  (59477554,573308928),
  (60173362,191102976),
  (61836850,573308928),
  (62532658,191102976),
  (62532658,573308928),
  (64891954,573308928),
  (67251250,573308928),
  (69610546,191102976),
  (75992626,191102976),
  (75992626,573308928),
  (76688434,191102976),
  (79047730,191102976),
  (83766322,191102976),
  (83766322,573308928),
  (85429810,191102976),
  (88484914,191102976),
  (90844210,191102976),
  (95562802,1719926784),
  (97922098,191102976),
  (100281394,191102976),
  (104304178,573308928),
  (104999986,191102976),
  (109022770,191102976),
  (119155762,191102976),
  (123874354,191102976),
  (128592946,191102976),
  (133311538,191102976),
  (140389426,191102976),
  (145108018,191102976),
  (147467314,191102976),
  (147467314,573308928),
  (149826610,191102976),
  (152185906,191102976),
  (159263794,191102976),
  (161623090,191102976),
  (163982386,191102976),
  (166341682,191102976),
  (168700978,191102976),
  (173419570,191102976),
  (175778866,573308928),
  (180497458,573308928),
  (182856754,191102976),
  (185216050,191102976),
  (187575346,191102976),
  (187575346,573308928),
  (189934642,191102976),
  (194653234,1719926784),
  (215886898,573308928),
  (226987570,1719926784),
  (238784050,1719926784),
  (241143346,573308928),
  (244198450,573308928),
  (255994930,573308928),
  (274869298,573308928),
  (289025074,573308928),
  (293047858,573308928),
  (300821554,573308928),
  (304844338,573308928),
  (305540146,573308928),
  (324414514,573308928),
  (333851698,573308928),
  (338570290,1719926784),
  (340233778,1719926784),
  (354389554,573308928),
  (362163250,573308928),
  (366881842,573308928),
  (378678322,573308928),
  (385060402,573308928),
  (401575474,573308928),
  (406989874,573308928),
  (414067762,573308928),
  (435301426,573308928),
  (444738610,573308928),
  (449457202,573308928),
  (468331570,573308928),
  (468331570,1719926784),
  (470690866,573308928),
  (506080306,573308928),
  (510798898,573308928),
  (534391858,573308928),
  (534391858,1719926784),
  (541469746,573308928),
  (548547634,573308928),
  (553266226,573308928),
  (557984818,573308928),
  (562703410,573308928),
  (668871730,1719926784),
  (881208370,1719926784),
  (1102982194,1719926784),
  (1107700786,1719926784),
  (1182502450,1719926784),
  (1242180658,1719926784),
  (1357786162,1719926784),
  (1485188146,1719926784),
  (1624386610,1719926784),
  (1640901682,1719926784),
  (1659080242,1719926784),
  (1681009714,1719926784),
  (1702243378,1719926784),
  (46859827762,110075314176),
  (77603519026,110075314176)]
private def states : List Ray := [
  ⟨4,24,128,748594,1492992,3237⟩,
  ⟨36,86,128,195634,1492992,304⟩,
  ⟨37,100,128,527410,1492992,103564⟩,
  ⟨66,106,128,1006642,1492992,51782⟩,
  ⟨87,237,512,15922,124416,5435931856⟩,
  ⟨87,440,512,15922,124416,5435931856⟩,
  ⟨97,134,256,181810,248832,201326960⟩,
  ⟨138,430,1024,398386,559872,2295079170371106710902769⟩,
  ⟨138,840,1024,398386,559872,2295079170371106710902769⟩,
  ⟨139,135,1024,409906,559872,2228226⟩,
  ⟨139,545,1024,409906,559872,2228226⟩,
  ⟨192,23,512,693298,1119744,160619119743961452933656625501⟩,
  ⟨192,228,512,693298,1119744,160619119743961452933656625501⟩,
  ⟨217,56,128,158770,1492992,7083569126865609143719⟩,
  ⟨219,116,128,232498,1492992,1864138⟩,
  ⟨220,67,128,250930,1492992,1494188651590006031420⟩,
  ⟨221,18,128,269362,1492992,10376309358114482106⟩,
  ⟨227,65,128,877618,1492992,207127⟩,
  ⟨230,38,128,1080370,1492992,1244161⟩,
  ⟨234,98,128,1154098,1492992,49903511596219683517217998919077262⟩,
  ⟨236,79,128,1209394,1492992,1619⟩,
  ⟨237,109,128,1246258,1492992,365083566157989509015922054521613⟩,
  ⟨238,60,128,1264690,1492992,10376296910196449100⟩,
  ⟨239,11,128,1283122,1492992,1846762823216832239⟩,
  ⟨243,82,128,1449010,1492992,13447712716265606281032⟩,
  ⟨590,27,128,292402,1492992,215163135124615895367246⟩,
  ⟨722,100,128,1559602,4478976,268650307077326799500033⟩,
  ⟨724,14,128,6536242,13436928,9137541129182714125296868391182⟩,
  ⟨726,126,128,9190450,13436928,1864136⟩,
  ⟨727,67,128,730162,4478976,1864136⟩,
  ⟨730,125,128,1393714,13436928,565608611⟩,
  ⟨731,82,128,5872690,13436928,565608487⟩,
  ⟨732,39,128,10351666,13436928,565608470⟩,
  ⟨798,34,128,11476018,13436928,9663676762⟩,
  ⟨812,120,128,11955250,13436928,83399996589035⟩,
  ⟨813,120,128,3992626,4478976,8631⟩,
  ⟨814,65,128,7808050,13436928,5754⟩,
  ⟨824,88,128,52786,13436928,5864106038285⟩,
  ⟨888,61,128,1651762,4478976,2199023788032⟩,
  ⟨889,18,128,3144754,4478976,2796203⟩,
  ⟨890,101,128,656434,13436928,29128⟩,
  ⟨892,82,128,1154098,13436928,69043⟩,
  ⟨894,25,128,2647090,13436928,38177609268⟩,
  ⟨895,110,128,7126066,13436928,137441058225⟩,
  ⟨896,99,128,1319986,4478976,8631⟩,
  ⟨897,13,128,4305970,4478976,12173451994749534⟩,
  ⟨898,70,128,490546,1492992,621379⟩,
  ⟨899,112,128,1485874,1492992,201328184⟩,
  ⟨920,122,128,2112562,4478976,210120311562769344145⟩,
  ⟨930,84,128,2444338,4478976,453347332422242547461509⟩,
  ⟨931,41,128,3937330,4478976,118747482594689⟩,
  ⟨933,112,128,4434994,4478976,7969162212626474759220⟩,
  ⟨1027,6,32,17747506,53747712,1049417870387578301872⟩,
  ⟨1040,122,128,1596466,13436928,5592407⟩,
  ⟨1042,39,128,1098802,4478976,5592408⟩,
  ⟨1043,124,128,2591794,4478976,5592407⟩,
  ⟨1044,81,128,4084786,4478976,5592406⟩,
  ⟨1045,89,128,435250,1492992,65537⟩,
  ⟨1046,3,128,1430578,1492992,26388299172252⟩,
  ⟨1105,18,64,1707058,2985984,810⟩,
  ⟨1785,124,128,85042,1492992,615588176860111552⟩,
  ⟨1789,104,128,2518066,4478976,43486549286⟩,
  ⟨1790,57,128,693298,4478976,9663682140⟩,
  ⟨1791,123,128,2352178,4478976,9663678103⟩,
  ⟨1809,52,128,1412146,1492992,2097153⟩,
  ⟨1827,104,128,2518066,4478976,9663677992⟩,
  ⟨1828,14,128,2186290,4478976,17694724⟩,
  ⟨1829,80,128,3845170,4478976,9663677448⟩,
  ⟨1908,30,32,46648882,53747712,40722759903⟩,
  ⟨1960,73,256,264754,746496,26512177⟩,
  ⟨1962,158,256,550450,2239488,540⟩,
  ⟨1965,4,256,1670194,2239488,540⟩,
  ⟨1977,97,128,840754,4478976,152⟩,
  ⟨1979,54,128,2333746,4478976,152⟩,
  ⟨1981,11,128,3826738,4478976,152⟩,
  ⟨1984,32,128,4140082,4478976,65537⟩,
  ⟨1985,40,128,1338418,4478976,65537⟩,
  ⟨1986,125,128,2831410,4478976,65537⟩,
  ⟨1987,237,512,15922,124416,1811977274⟩,
  ⟨1987,440,512,15922,124416,1811977274⟩,
  ⟨2000,114,128,195634,4478976,270⟩,
  ⟨2032,72,128,1928242,4478976,270⟩,
  ⟨2033,74,128,2407474,4478976,12946⟩,
  ⟨2038,48,128,896050,4478976,16385⟩,
  ⟨2042,5,128,2389042,4478976,16385⟩,
  ⟨2044,90,128,3882034,4478976,16385⟩,
  ⟨2046,92,128,2001970,4478976,12946⟩,
  ⟨2053,89,128,2946610,4478976,1657010⟩,
  ⟨2055,23,128,1287730,4478976,14155780⟩,
  ⟨2082,40,128,453682,1492992,24595680441538962766⟩,
  ⟨2083,30,128,1227826,1492992,7017675220724984185245724938506180⟩,
  ⟨2084,82,128,1449010,1492992,24595665551872692883⟩,
  ⟨2091,94,128,48178,1492992,712502242023874⟩,
  ⟨2092,108,128,379954,1492992,16012815531199075⟩,
  ⟨2093,51,128,545842,1492992,712496849111453⟩,
  ⟨2095,8,128,1043506,1492992,712496600124160⟩,
  ⟨2096,22,128,1375282,1492992,491521⟩,
  ⟨2114,106,1024,131122,559872,7818762094290⟩,
  ⟨2114,516,1024,131122,559872,7818762094290⟩,
  ⟨2145,36,512,988210,1119744,5981906280265614369758987641524901539⟩,
  ⟨2145,343,512,988210,1119744,5981906280265614369758987641524901539⟩,
  ⟨2167,124,128,85042,1492992,562968613786594⟩,
  ⟨2168,37,128,214066,1492992,51343182725526830620930057389751⟩,
  ⟨2170,59,128,398386,1492992,58029558441921851179794586⟩,
  ⟨2173,21,128,508978,1492992,5163929435320813143454255⟩,
  ⟨2177,13,128,656434,1492992,507668778530926898527066583331⟩,
  ⟨2178,27,128,988210,1492992,93386759685289543783⟩,
  ⟨2180,41,128,1319986,1492992,20266208685350364⟩,
  ⟨2619,16,128,11996722,13436928,214158243082313416716950310710⟩,
  ⟨3252,5,128,29746,4478976,81446357731⟩,
  ⟨3257,17,128,10356274,13436928,5312997991293370776056⟩,
  ⟨3381,26,128,121906,1492992,765641027872910398340383141998509454633⟩,
  ⟨3382,97,128,287794,1492992,20655659693299660755651380⟩,
  ⟨3383,16,128,896050,1492992,6357766276878165239322349118070297718041115⟩,
  ⟨3384,101,128,1393714,1492992,58029516848846826367357136⟩,
  ⟨3391,122,128,711730,1492992,14786815502423725871277721867918897⟩,
  ⟨3408,544,1024,273970,559872,484900700878187251999132891408527865010225041713395264⟩,
  ⟨3408,954,1024,273970,559872,484900700878187251999132891408527865010225041713395264⟩,
  ⟨3423,101,256,596530,746496,2339337609138847917263840369227366⟩,
  ⟨3473,57,128,329266,1492992,1568049637224068179277974546266277370325198⟩,
  ⟨3474,2,128,564274,1492992,86237456993717798368347392042194216583⟩,
  ⟨3477,35,128,840754,1492992,22712546649595583838458646077874166169⟩,
  ⟨3718,65,128,1914418,4478976,4381282053848610042135880605278116⟩,
  ⟨3815,15,128,66610,4478976,25551944138370896545113857137186560177⟩,
  ⟨3823,7,128,1504306,13436928,2030674418481253419738477230247⟩,
  ⟨3824,92,128,5983282,13436928,2030674014105568112786379401728⟩,
  ⟨3825,49,128,10462258,13436928,2030673955962787686098385043720⟩,
  ⟨3866,46,128,932914,1492992,16557586791656329085770883418499242295548⟩,
  ⟨4234,6,64,8089138,8957952,38327714707356386284573286063947411036⟩,
  ⟨4311,18,32,1527346,5971968,215511021425440435015382068733788711433055254633250207⟩,
  ⟨4332,125,128,951346,1492992,1059684309919522131776212344768355805123550⟩,
  ⟨4334,127,128,324658,1492992,1560757669640900460427656153626254909895220905512⟩,
  ⟨4687,1743,4096,18696754,26873856,795399738544314765787516573461991012808018622103819163152⟩,
  ⟨4687,2887,4096,18696754,26873856,795399738544314765787516573461991012808018622103819163152⟩,
  ⟨4815,111,128,619570,1492992,3107031402833581906009074808842179385493849688489720735⟩]
private def tickets : List Ticket := [
  ⟨87,127378,995328,3961234,18874368,440,512,36864,19,3,-1,19⟩,
  ⟨97,1454482,1990656,3961234,18874368,134,256,73728,19,2,-2,19⟩,
  ⟨138,3187090,4478976,3961234,18874368,430,1024,18432,59,2,-14,59⟩,
  ⟨139,3279250,4478976,3961234,18874368,135,1024,18432,59,2,-14,59⟩,
  ⟨192,5546386,8957952,3961234,18874368,23,512,36864,59,-5,-28,59⟩,
  ⟨590,2339218,11943936,3961234,18874368,27,128,147456,49,4,-31,49⟩,
  ⟨824,422290,107495424,3961234,18874368,88,128,147456,105,19,-598,105⟩,
  ⟨1027,141980050,429981696,3961234,18874368,6,32,589824,9,-66,-205,9⟩,
  ⟨1908,373191058,429981696,3961234,18874368,30,32,589824,9,-177,-205,9⟩,
  ⟨1960,2118034,5971968,3961234,18874368,73,256,73728,177,17,-56,177⟩,
  ⟨1962,4403602,17915904,3961234,18874368,158,256,73728,59,-2,-56,59⟩,
  ⟨1987,127378,995328,3961234,18874368,440,512,36864,19,3,-1,19⟩,
  ⟨2053,23572882,35831808,3961234,18874368,89,128,147456,59,-62,-112,59⟩,
  ⟨2055,10301842,35831808,3961234,18874368,23,128,147456,59,-20,-112,59⟩,
  ⟨2114,1048978,4478976,3961234,18874368,106,1024,18432,59,9,-14,59⟩,
  ⟨2145,7905682,8957952,3961234,18874368,343,512,36864,59,-13,-28,59⟩,
  ⟨2619,95973778,107495424,3961234,18874368,16,128,147456,105,-512,-598,105⟩,
  ⟨3257,82850194,107495424,3961234,18874368,17,128,147456,105,-439,-598,105⟩,
  ⟨3408,2191762,4478976,3961234,18874368,544,1024,18432,59,5,-14,59⟩,
  ⟨3423,4772242,5971968,3961234,18874368,101,256,73728,177,-8,-56,177⟩,
  ⟨3473,2634130,11943936,3961234,18874368,57,128,147456,49,3,-31,49⟩,
  ⟨3718,15315346,35831808,3961234,18874368,65,128,147456,59,-36,-112,59⟩,
  ⟨4234,64713106,71663616,3961234,18874368,6,64,294912,59,-190,-224,59⟩,
  ⟨4311,12218770,47775744,3961234,18874368,18,32,589824,17,-8,-43,17⟩,
  ⟨4687,15333675922,22039921152,3961234,18874368,1743,4096,4608,3785,-3074168,-4419809,3785⟩,
  ⟨4,5988754,11943936,9527698,18874368,24,128,147456,49,9,-31,49⟩,
  ⟨36,1565074,11943936,9527698,18874368,86,128,147456,49,20,-31,49⟩,
  ⟨37,4219282,11943936,9527698,18874368,100,128,147456,49,13,-31,49⟩,
  ⟨66,8053138,11943936,9527698,18874368,106,128,147456,49,3,-31,49⟩,
  ⟨87,127378,995328,9527698,18874368,237,512,36864,19,9,-1,19⟩,
  ⟨138,3187090,4478976,9527698,18874368,840,1024,18432,59,19,-14,59⟩,
  ⟨139,3279250,4478976,9527698,18874368,545,1024,18432,59,19,-14,59⟩,
  ⟨192,5546386,8957952,9527698,18874368,228,512,36864,59,12,-28,59⟩,
  ⟨217,1270162,11943936,9527698,18874368,56,128,147456,49,21,-31,49⟩,
  ⟨219,1859986,11943936,9527698,18874368,116,128,147456,49,19,-31,49⟩,
  ⟨220,2007442,11943936,9527698,18874368,67,128,147456,49,19,-31,49⟩,
  ⟨221,2154898,11943936,9527698,18874368,18,128,147456,49,19,-31,49⟩,
  ⟨227,7020946,11943936,9527698,18874368,65,128,147456,49,6,-31,49⟩,
  ⟨230,8642962,11943936,9527698,18874368,38,128,147456,49,2,-31,49⟩,
  ⟨234,9232786,11943936,9527698,18874368,98,128,147456,49,0,-31,49⟩,
  ⟨236,9675154,11943936,9527698,18874368,79,128,147456,49,-1,-31,49⟩,
  ⟨237,9970066,11943936,9527698,18874368,109,128,147456,49,-2,-31,49⟩,
  ⟨238,10117522,11943936,9527698,18874368,60,128,147456,49,-2,-31,49⟩,
  ⟨239,10264978,11943936,9527698,18874368,11,128,147456,49,-2,-31,49⟩,
  ⟨243,11592082,11943936,9527698,18874368,82,128,147456,49,-6,-31,49⟩,
  ⟨722,12476818,35831808,9527698,18874368,100,128,147456,59,-10,-112,59⟩,
  ⟨724,52289938,107495424,9527698,18874368,14,128,147456,105,-238,-598,105⟩,
  ⟨726,73523602,107495424,9527698,18874368,126,128,147456,105,-357,-598,105⟩,
  ⟨727,5841298,35831808,9527698,18874368,67,128,147456,59,11,-112,59⟩,
  ⟨730,11149714,107495424,9527698,18874368,125,128,147456,105,-10,-598,105⟩,
  ⟨731,46981522,107495424,9527698,18874368,82,128,147456,105,-209,-598,105⟩,
  ⟨732,82813330,107495424,9527698,18874368,39,128,147456,105,-408,-598,105⟩,
  ⟨798,91808146,107495424,9527698,18874368,34,128,147456,105,-458,-598,105⟩,
  ⟨812,95642002,107495424,9527698,18874368,120,128,147456,105,-480,-598,105⟩,
  ⟨813,31941010,35831808,9527698,18874368,120,128,147456,59,-71,-112,59⟩,
  ⟨814,62464402,107495424,9527698,18874368,65,128,147456,105,-295,-598,105⟩,
  ⟨888,13214098,35831808,9527698,18874368,61,128,147456,59,-12,-112,59⟩,
  ⟨889,25158034,35831808,9527698,18874368,18,128,147456,59,-49,-112,59⟩,
  ⟨890,5251474,107495424,9527698,18874368,101,128,147456,105,23,-598,105⟩,
  ⟨892,9232786,107495424,9527698,18874368,82,128,147456,105,1,-598,105⟩,
  ⟨894,21176722,107495424,9527698,18874368,25,128,147456,105,-65,-598,105⟩,
  ⟨895,57008530,107495424,9527698,18874368,110,128,147456,105,-265,-598,105⟩,
  ⟨896,10559890,35831808,9527698,18874368,99,128,147456,59,-4,-112,59⟩,
  ⟨897,34447762,35831808,9527698,18874368,13,128,147456,59,-78,-112,59⟩,
  ⟨898,3924370,11943936,9527698,18874368,70,128,147456,49,14,-31,49⟩,
  ⟨899,11886994,11943936,9527698,18874368,112,128,147456,49,-7,-31,49⟩,
  ⟨920,16900498,35831808,9527698,18874368,122,128,147456,59,-24,-112,59⟩,
  ⟨930,19554706,35831808,9527698,18874368,84,128,147456,59,-32,-112,59⟩,
  ⟨931,31498642,35831808,9527698,18874368,41,128,147456,59,-69,-112,59⟩,
  ⟨933,35479954,35831808,9527698,18874368,112,128,147456,59,-82,-112,59⟩,
  ⟨1040,12771730,107495424,9527698,18874368,122,128,147456,105,-19,-598,105⟩,
  ⟨1042,8790418,35831808,9527698,18874368,39,128,147456,59,2,-112,59⟩,
  ⟨1043,20734354,35831808,9527698,18874368,124,128,147456,59,-36,-112,59⟩,
  ⟨1044,32678290,35831808,9527698,18874368,81,128,147456,59,-73,-112,59⟩,
  ⟨1045,3482002,11943936,9527698,18874368,89,128,147456,49,15,-31,49⟩,
  ⟨1046,11444626,11943936,9527698,18874368,3,128,147456,49,-5,-31,49⟩,
  ⟨1105,13656466,23887872,9527698,18874368,18,64,294912,49,-11,-62,49⟩,
  ⟨1785,680338,11943936,9527698,18874368,124,128,147456,49,22,-31,49⟩,
  ⟨1789,20144530,35831808,9527698,18874368,104,128,147456,59,-34,-112,59⟩,
  ⟨1790,5546386,35831808,9527698,18874368,57,128,147456,59,12,-112,59⟩,
  ⟨1791,18817426,35831808,9527698,18874368,123,128,147456,59,-30,-112,59⟩,
  ⟨1809,11297170,11943936,9527698,18874368,52,128,147456,49,-5,-31,49⟩,
  ⟨1827,20144530,35831808,9527698,18874368,104,128,147456,59,-34,-112,59⟩,
  ⟨1828,17490322,35831808,9527698,18874368,14,128,147456,59,-25,-112,59⟩,
  ⟨1829,30761362,35831808,9527698,18874368,80,128,147456,59,-67,-112,59⟩,
  ⟨1965,13361554,17915904,9527698,18874368,4,256,73728,59,-12,-56,59⟩,
  ⟨1977,6726034,35831808,9527698,18874368,97,128,147456,59,8,-112,59⟩,
  ⟨1979,18669970,35831808,9527698,18874368,54,128,147456,59,-29,-112,59⟩,
  ⟨1981,30613906,35831808,9527698,18874368,11,128,147456,59,-66,-112,59⟩,
  ⟨1984,33120658,35831808,9527698,18874368,32,128,147456,59,-74,-112,59⟩,
  ⟨1985,10707346,35831808,9527698,18874368,40,128,147456,59,-4,-112,59⟩,
  ⟨1986,22651282,35831808,9527698,18874368,125,128,147456,59,-42,-112,59⟩,
  ⟨1987,127378,995328,9527698,18874368,237,512,36864,19,9,-1,19⟩,
  ⟨2000,1565074,35831808,9527698,18874368,114,128,147456,59,24,-112,59⟩,
  ⟨2032,15425938,35831808,9527698,18874368,72,128,147456,59,-19,-112,59⟩,
  ⟨2033,19259794,35831808,9527698,18874368,74,128,147456,59,-31,-112,59⟩,
  ⟨2038,7168402,35831808,9527698,18874368,48,128,147456,59,7,-112,59⟩,
  ⟨2042,19112338,35831808,9527698,18874368,5,128,147456,59,-30,-112,59⟩,
  ⟨2044,31056274,35831808,9527698,18874368,90,128,147456,59,-68,-112,59⟩,
  ⟨2046,16015762,35831808,9527698,18874368,92,128,147456,59,-21,-112,59⟩,
  ⟨2082,3629458,11943936,9527698,18874368,40,128,147456,49,15,-31,49⟩,
  ⟨2083,9822610,11943936,9527698,18874368,30,128,147456,49,-1,-31,49⟩,
  ⟨2084,11592082,11943936,9527698,18874368,82,128,147456,49,-6,-31,49⟩,
  ⟨2091,385426,11943936,9527698,18874368,94,128,147456,49,23,-31,49⟩,
  ⟨2092,3039634,11943936,9527698,18874368,108,128,147456,49,16,-31,49⟩,
  ⟨2093,4366738,11943936,9527698,18874368,51,128,147456,49,13,-31,49⟩,
  ⟨2095,8348050,11943936,9527698,18874368,8,128,147456,49,3,-31,49⟩,
  ⟨2096,11002258,11943936,9527698,18874368,22,128,147456,49,-4,-31,49⟩,
  ⟨2114,1048978,4478976,9527698,18874368,516,1024,18432,59,26,-14,59⟩,
  ⟨2145,7905682,8957952,9527698,18874368,36,512,36864,59,5,-28,59⟩,
  ⟨2167,680338,11943936,9527698,18874368,124,128,147456,49,22,-31,49⟩,
  ⟨2168,1712530,11943936,9527698,18874368,37,128,147456,49,20,-31,49⟩,
  ⟨2170,3187090,11943936,9527698,18874368,59,128,147456,49,16,-31,49⟩,
  ⟨2173,4071826,11943936,9527698,18874368,21,128,147456,49,14,-31,49⟩,
  ⟨2177,5251474,11943936,9527698,18874368,13,128,147456,49,11,-31,49⟩,
  ⟨2178,7905682,11943936,9527698,18874368,27,128,147456,49,4,-31,49⟩,
  ⟨2180,10559890,11943936,9527698,18874368,41,128,147456,49,-3,-31,49⟩,
  ⟨3252,237970,35831808,9527698,18874368,5,128,147456,59,29,-112,59⟩,
  ⟨3381,975250,11943936,9527698,18874368,26,128,147456,49,22,-31,49⟩,
  ⟨3382,2302354,11943936,9527698,18874368,97,128,147456,49,18,-31,49⟩,
  ⟨3383,7168402,11943936,9527698,18874368,16,128,147456,49,6,-31,49⟩,
  ⟨3384,11149714,11943936,9527698,18874368,101,128,147456,49,-5,-31,49⟩,
  ⟨3391,5693842,11943936,9527698,18874368,122,128,147456,49,9,-31,49⟩,
  ⟨3408,2191762,4478976,9527698,18874368,954,1024,18432,59,22,-14,59⟩,
  ⟨3474,4514194,11943936,9527698,18874368,2,128,147456,49,13,-31,49⟩,
  ⟨3477,6726034,11943936,9527698,18874368,35,128,147456,49,7,-31,49⟩,
  ⟨3815,532882,35831808,9527698,18874368,15,128,147456,59,28,-112,59⟩,
  ⟨3823,12034450,107495424,9527698,18874368,7,128,147456,105,-14,-598,105⟩,
  ⟨3824,47866258,107495424,9527698,18874368,92,128,147456,105,-214,-598,105⟩,
  ⟨3825,83698066,107495424,9527698,18874368,49,128,147456,105,-413,-598,105⟩,
  ⟨3866,7463314,11943936,9527698,18874368,46,128,147456,49,5,-31,49⟩,
  ⟨4332,7610770,11943936,9527698,18874368,125,128,147456,49,4,-31,49⟩,
  ⟨4334,2597266,11943936,9527698,18874368,127,128,147456,49,17,-31,49⟩,
  ⟨4687,15333675922,22039921152,9527698,18874368,2887,4096,4608,3785,-3073052,-4419809,3785⟩,
  ⟨4815,4956562,11943936,9527698,18874368,111,128,147456,49,11,-31,49⟩]
def buyers : List (ℕ × ℕ) := [
  (3961234,18874368),
  (9527698,18874368)]

private def Valid (x : Ticket) : Prop :=
  0<x.g ∧ x.start<x.step ∧
  -(x.g:ℤ)*x.start - (x.g:ℤ)*x.step*x.constant=x.m*((x.a:ℤ)-x.c) ∧
  (x.g:ℤ)-(x.g:ℤ)*x.step*x.inU=x.m*x.b ∧
  -(x.g:ℤ)*x.step*x.inT= -x.m*x.d

private instance (x : Ticket) : Decidable (Valid x) := by unfold Valid; infer_instance

private theorem solve {x : Ticket} (ok : Valid x) {u t : ℕ}
    (eq : x.a+x.b*u=x.c+x.d*t) : ∃ k : ℕ, u=x.start+x.step*k := by
  obtain ⟨positive,norm,h0,hu,ht⟩ := ok
  let k : ℤ := x.constant+x.inU*u+x.inT*t
  have eqInt : (x.a:ℤ)+x.b*(u:ℤ) = (x.c:ℤ)+x.d*(t:ℤ) := by exact_mod_cast eq
  have scaled : (x.g:ℤ)*((u:ℤ)-x.start-x.step*k)=0 := by
    calc
      _ = (-(x.g:ℤ)*x.start - (x.g:ℤ)*x.step*x.constant)
          + ((x.g:ℤ)-(x.g:ℤ)*x.step*x.inU)*u + (-(x.g:ℤ)*x.step*x.inT)*t := by dsimp [k]; ring
      _ = x.m*((x.a+x.b*(u:ℤ))-(x.c+x.d*(t:ℤ))) := by rw [h0,hu,ht]; ring
      _ = 0 := by rw [eqInt]; simp
  have nz : (x.g:ℤ)≠0 := by exact_mod_cast (Nat.ne_of_gt positive)
  have exactK := (mul_eq_zero.mp scaled).resolve_left nz
  have nk : 0 ≤ k := by
    by_contra! h
    have M := mul_le_mul_of_nonneg_left (show k≤ -1 by omega) (show (0:ℤ)≤x.step by positivity)
    rw [mul_neg_one] at M
    have bound : (x.start:ℤ)<x.step := by exact_mod_cast norm
    omega
  refine ⟨k.toNat,?_⟩
  have E : (u:ℤ)=(x.start:ℤ)+x.step*(k.toNat:ℤ) := by
    rw [Int.toNat_of_nonneg nk]
    linarith only [exactK]
  exact_mod_cast E

private def stateOf (x : Ticket) (r : Ray) : Prop :=
  r.index=x.index ∧ r.start=x.start ∧ r.step=x.step
private instance (x : Ticket) (r : Ray) : Decidable (stateOf x r) := by unfold stateOf; infer_instance

private theorem ticketsOK : tickets.all (fun x =>
    decide (Valid x) && states.any (fun r => decide (stateOf x r)))=true := by decide +kernel

private def Good (i u : ℕ) : Prop := ∃ r∈states, r.index=i ∧ ∃ k : ℕ, u=r.start+r.step*k

private def Fits (i a b c d : ℕ) (x : Ticket) : Prop :=
  x.index=i ∧ x.a=a ∧ x.b=b ∧ x.c=c ∧ x.d=d
private instance (i a b c d : ℕ) (x : Ticket) : Decidable (Fits i a b c d x) := by unfold Fits; infer_instance

private def supported (i a b c d : ℕ) : Bool :=
  tickets.any (fun x => decide (Fits i a b c d x))

private theorem support_valid {i a b c d u t : ℕ} (ok : supported i a b c d=true)
    (h : a+b*u=c+d*t) : Good i u := by
  obtain ⟨x,mem,m⟩ := List.any_eq_true.mp ok
  obtain ⟨hi,ha,hb,hc,hd⟩ := of_decide_eq_true m
  obtain ⟨valid,row⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp ticketsOK x mem)
  obtain ⟨r,hr,rel⟩ := List.any_eq_true.mp row
  obtain ⟨ri,ra,rd⟩ := of_decide_eq_true rel
  obtain ⟨k,hk⟩ := solve (of_decide_eq_true valid)
    (u:=u) (t:=t) (by simpa only [ha,hb,hc,hd] using h)
  exact ⟨r,hr,ri.trans hi,k,by simpa only [ra,rd] using hk⟩

private def apart (a b c d : ℕ) : Prop := a % Nat.gcd b d ≠ c % Nat.gcd b d
private instance (a b c d : ℕ) : Decidable (apart a b c d) := by
  unfold apart
  infer_instance

private theorem apart_ne {a b c d : ℕ} (h : apart a b c d) (u l : ℕ) :
    a+b*u ≠ c+d*l := by
  intro e
  have hb := Nat.mod_eq_zero_of_dvd (Nat.gcd_dvd_left b d)
  have hd := Nat.mod_eq_zero_of_dvd (Nat.gcd_dvd_right b d)
  apply h
  have hm := congrArg (fun x => x % Nat.gcd b d) e
  simpa [Nat.add_mod,Nat.mul_mod,hb,hd] using hm

private def Matches (header : Header) (i : ℕ) (n : Claim) : Prop :=
  match header i with
  | none => False
  | some d => d.form=n.form ∧ d.fee=n.fee
private instance (header : Header) (i : ℕ) (n : Claim) : Decidable (Matches header i n) := by
  unfold Matches
  split <;> infer_instance

private theorem matched {header : Header} {i : ℕ} {n : Claim} (h : Matches header i n) :
    header i=some n := by
  cases eq : header i with
  | none => simp [Matches,eq] at h
  | some d =>
    have pair : d.form=n.form ∧ d.fee=n.fee := by simpa [Matches,eq] using h
    have dn : d=n := by
      cases d
      cases n
      obtain ⟨rfl,rfl⟩ := pair
      rfl
    exact congrArg some dn



private def refTest (i : ℕ) (header : Header) (n : Node) (d : Claim) (a b : ℕ) (r : Ray) : Bool :=
  if r.index ∈ n.deps then
    if Matches header r.index d then
      decide (apart a b r.start r.step) || supported i a b r.start r.step
    else true
  else true

private def edgeOK (header : Header) (i : ℕ) (n : Node) (e : Edge) : Prop :=
  match e.prior with
  | none => buyers.all (fun p => decide (apart e.gate.form.constant e.gate.form.slope p.1 p.2 ∨
      supported i e.gate.form.constant e.gate.form.slope p.1 p.2=true))=true
  | some k => match (n.claims header)[k]? with
    | none => True
    | some d => states.all (refTest i header n d (offset d.form e.gate.form) (stride d.form e.gate.form))=true

private instance (header : Header) (i : ℕ) (n : Node) (e : Edge) : Decidable (edgeOK header i n e) := by
  unfold edgeOK
  split
  · infer_instance
  · split <;> infer_instance

private def ck (header : Header) : ℕ → List Node → Bool
  | _,[] => true
  | i,n::ns => decide (Matches header i n.claim) &&
      n.edges.all (fun e => decide (edgeOK header i n e)) && ck header (i+1) ns

private def G (header : Header) (start : ℕ) (get : ℕ → Option Node) : Prop :=
  ∀ k n, get k=some n → Matches header (start+k) n.claim ∧
    n.edges.all (fun e => decide (edgeOK header (start+k) n e))=true

private theorem cg {header : Header} {start : ℕ} {nodes : List Node}
    (ok : ck header start nodes=true) : G header start (fun k => nodes[k]?) := by
  intro k n hit
  induction nodes generalizing start k with
  | nil => simp at hit
  | cons x xs ih =>
    obtain ⟨head,tail⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨same,edges⟩ := Bool.and_eq_true_iff.mp head
    cases k with
    | zero =>
      have nx : x=n := by simpa using hit
      subst n
      exact ⟨by simpa using of_decide_eq_true same, edges⟩
    | succ k =>
      have rest : xs[k]?=some n := by simpa using hit
      have result := ih tail k rest
      simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using result

private theorem ag {header : Header} {start a : ℕ} {f g : ℕ → Option Node}
    (hf : G header start f) (hg : G header (start+a) g) :
    G header start (fun k => if k<a then f k else g (k-a)) := by
  intro k n hit
  by_cases lt : k<a
  · exact hf k n (by simpa [lt] using hit)
  · have eq : start+a+(k-a)=start+k := by omega
    have result := hg (k-a) n (by simpa [lt] using hit)
    simpa only [eq] using result



private theorem walk {header : Header} {get : ℕ → Option Node} (ok : G header 0 get)
    {i u c : ℕ} (t : Terminal get header i u c) : ∀ p∈buyers, ∀ s, c=p.1+p.2*s → Good i u := by
  induction t with
  | @primitive i u n e hit mem bare =>
    intro p hp s E
    obtain ⟨_,edges⟩ := ok i n hit
    have H : edgeOK header i n e := by
      simpa only [Nat.zero_add] using of_decide_eq_true (List.all_eq_true.mp edges e mem)
    simp only [edgeOK,bare] at H
    rcases of_decide_eq_true (List.all_eq_true.mp H p hp) with apart | valid
    · exact False.elim (apart_ne apart u s E)
    · exact support_valid valid E
  | @via i u n e k d j c hit mem ref dep member index below ih =>
    intro p hp s E
    obtain ⟨r,rmem,ri,z,addr⟩ := ih p hp s E
    obtain ⟨_,edges⟩ := ok i n hit
    have H : edgeOK header i n e := by
      simpa only [Nat.zero_add] using of_decide_eq_true (List.all_eq_true.mp edges e mem)
    simp only [edgeOK,ref,dep] at H
    have RS := List.all_eq_true.mp H r rmem
    have memberR : r.index ∈ n.deps := ri.symm ▸ member
    have indexR : header r.index=some d := ri.symm ▸ index
    have matchR : Matches header r.index d := by simp [Matches,indexR]
    simp only [refTest,if_pos memberR,if_pos matchR] at RS
    rcases Bool.or_eq_true_iff.mp RS with apart | found
    · exact False.elim (apart_ne (of_decide_eq_true apart) u z addr)
    · exact support_valid found addr

open Row314CompFiveData

private theorem q0 : ck header 0 chunk0=true := by decide +kernel
private theorem q1 : ck header 20 chunk1=true := by decide +kernel
private theorem q2 : ck header 38 chunk2=true := by decide +kernel
private theorem q3 : ck header 52 chunk3=true := by decide +kernel
private theorem q4 : ck header 63 chunk4=true := by decide +kernel
private theorem q5 : ck header 78 chunk5=true := by decide +kernel
private theorem q6 : ck header 90 chunk6=true := by decide +kernel
private theorem q7 : ck header 94 chunk7=true := by decide +kernel
private theorem q8 : ck header 99 chunk8=true := by decide +kernel
private theorem q9 : ck header 104 chunk9=true := by decide +kernel
private theorem q10 : ck header 108 chunk10=true := by decide +kernel
private theorem q11 : ck header 113 chunk11=true := by decide +kernel
private theorem q12 : ck header 119 chunk12=true := by decide +kernel
private theorem q13 : ck header 125 chunk13=true := by decide +kernel
private theorem q14 : ck header 131 chunk14=true := by decide +kernel
private theorem q15 : ck header 137 chunk15=true := by decide +kernel
private theorem q16 : ck header 142 chunk16=true := by decide +kernel
private theorem q17 : ck header 147 chunk17=true := by decide +kernel
private theorem q18 : ck header 153 chunk18=true := by decide +kernel
private theorem q19 : ck header 158 chunk19=true := by decide +kernel
private theorem q20 : ck header 163 chunk20=true := by decide +kernel
private theorem q21 : ck header 169 chunk21=true := by decide +kernel
private theorem q22 : ck header 175 chunk22=true := by decide +kernel
private theorem q23 : ck header 183 chunk23=true := by decide +kernel
private theorem q24 : ck header 189 chunk24=true := by decide +kernel
private theorem q25 : ck header 194 chunk25=true := by decide +kernel
private theorem q26 : ck header 199 chunk26=true := by decide +kernel
private theorem q27 : ck header 205 chunk27=true := by decide +kernel
private theorem q28 : ck header 211 chunk28=true := by decide +kernel
private theorem q29 : ck header 216 chunk29=true := by decide +kernel
private theorem q30 : ck header 225 chunk30=true := by decide +kernel
private theorem q31 : ck header 232 chunk31=true := by decide +kernel
private theorem q32 : ck header 240 chunk32=true := by decide +kernel
private theorem q33 : ck header 248 chunk33=true := by decide +kernel
private theorem q34 : ck header 255 chunk34=true := by decide +kernel
private theorem q35 : ck header 261 chunk35=true := by decide +kernel
private theorem q36 : ck header 266 chunk36=true := by decide +kernel
private theorem q37 : ck header 273 chunk37=true := by decide +kernel
private theorem q38 : ck header 283 chunk38=true := by decide +kernel
private theorem q39 : ck header 288 chunk39=true := by decide +kernel
private theorem q40 : ck header 295 chunk40=true := by decide +kernel
private theorem q41 : ck header 312 chunk41=true := by decide +kernel
private theorem q42 : ck header 323 chunk42=true := by decide +kernel
private theorem q43 : ck header 339 chunk43=true := by decide +kernel
private theorem q44 : ck header 353 chunk44=true := by decide +kernel
private theorem q45 : ck header 366 chunk45=true := by decide +kernel
private theorem q46 : ck header 376 chunk46=true := by decide +kernel
private theorem q47 : ck header 383 chunk47=true := by decide +kernel
private theorem q48 : ck header 388 chunk48=true := by decide +kernel
private theorem q49 : ck header 393 chunk49=true := by decide +kernel
private theorem q50 : ck header 402 chunk50=true := by decide +kernel
private theorem q51 : ck header 420 chunk51=true := by decide +kernel
private theorem q52 : ck header 432 chunk52=true := by decide +kernel
private theorem q53 : ck header 438 chunk53=true := by decide +kernel
private theorem q54 : ck header 447 chunk54=true := by decide +kernel
private theorem q55 : ck header 464 chunk55=true := by decide +kernel
private theorem q56 : ck header 480 chunk56=true := by decide +kernel
private theorem q57 : ck header 491 chunk57=true := by decide +kernel
private theorem q58 : ck header 501 chunk58=true := by decide +kernel
private theorem q59 : ck header 516 chunk59=true := by decide +kernel
private theorem q60 : ck header 535 chunk60=true := by decide +kernel
private theorem q61 : ck header 545 chunk61=true := by decide +kernel
private theorem q62 : ck header 557 chunk62=true := by decide +kernel
private theorem q63 : ck header 574 chunk63=true := by decide +kernel
private theorem q64 : ck header 583 chunk64=true := by decide +kernel
private theorem q65 : ck header 591 chunk65=true := by decide +kernel
private theorem q66 : ck header 598 chunk66=true := by decide +kernel
private theorem q67 : ck header 606 chunk67=true := by decide +kernel
private theorem q68 : ck header 618 chunk68=true := by decide +kernel
private theorem q69 : ck header 629 chunk69=true := by decide +kernel
private theorem q70 : ck header 643 chunk70=true := by decide +kernel
private theorem q71 : ck header 658 chunk71=true := by decide +kernel
private theorem q72 : ck header 674 chunk72=true := by decide +kernel
private theorem q73 : ck header 687 chunk73=true := by decide +kernel
private theorem q74 : ck header 698 chunk74=true := by decide +kernel
private theorem q75 : ck header 712 chunk75=true := by decide +kernel
private theorem q76 : ck header 731 chunk76=true := by decide +kernel
private theorem q77 : ck header 740 chunk77=true := by decide +kernel
private theorem q78 : ck header 749 chunk78=true := by decide +kernel
private theorem q79 : ck header 756 chunk79=true := by decide +kernel
private theorem q80 : ck header 766 chunk80=true := by decide +kernel
private theorem q81 : ck header 776 chunk81=true := by decide +kernel
private theorem q82 : ck header 783 chunk82=true := by decide +kernel
private theorem q83 : ck header 790 chunk83=true := by decide +kernel
private theorem q84 : ck header 799 chunk84=true := by decide +kernel
private theorem q85 : ck header 808 chunk85=true := by decide +kernel
private theorem q86 : ck header 817 chunk86=true := by decide +kernel
private theorem q87 : ck header 827 chunk87=true := by decide +kernel
private theorem q88 : ck header 837 chunk88=true := by decide +kernel
private theorem q89 : ck header 846 chunk89=true := by decide +kernel
private theorem q90 : ck header 854 chunk90=true := by decide +kernel
private theorem q91 : ck header 863 chunk91=true := by decide +kernel
private theorem q92 : ck header 869 chunk92=true := by decide +kernel
private theorem q93 : ck header 876 chunk93=true := by decide +kernel
private theorem q94 : ck header 885 chunk94=true := by decide +kernel
private theorem q95 : ck header 897 chunk95=true := by decide +kernel
private theorem q96 : ck header 906 chunk96=true := by decide +kernel
private theorem q97 : ck header 911 chunk97=true := by decide +kernel
private theorem q98 : ck header 917 chunk98=true := by decide +kernel
private theorem q99 : ck header 930 chunk99=true := by decide +kernel
private theorem q100 : ck header 941 chunk100=true := by decide +kernel
private theorem q101 : ck header 954 chunk101=true := by decide +kernel
private theorem q102 : ck header 964 chunk102=true := by decide +kernel
private theorem q103 : ck header 983 chunk103=true := by decide +kernel
private theorem q104 : ck header 999 chunk104=true := by decide +kernel
private theorem q105 : ck header 1018 chunk105=true := by decide +kernel
private theorem q106 : ck header 1031 chunk106=true := by decide +kernel
private theorem q107 : ck header 1038 chunk107=true := by decide +kernel
private theorem q108 : ck header 1048 chunk108=true := by decide +kernel
private theorem q109 : ck header 1061 chunk109=true := by decide +kernel
private theorem q110 : ck header 1068 chunk110=true := by decide +kernel
private theorem q111 : ck header 1080 chunk111=true := by decide +kernel
private theorem q112 : ck header 1090 chunk112=true := by decide +kernel
private theorem q113 : ck header 1105 chunk113=true := by decide +kernel
private theorem q114 : ck header 1114 chunk114=true := by decide +kernel
private theorem q115 : ck header 1126 chunk115=true := by decide +kernel
private theorem q116 : ck header 1137 chunk116=true := by decide +kernel
private theorem q117 : ck header 1145 chunk117=true := by decide +kernel
private theorem q118 : ck header 1155 chunk118=true := by decide +kernel
private theorem q119 : ck header 1161 chunk119=true := by decide +kernel
private theorem q120 : ck header 1169 chunk120=true := by decide +kernel
private theorem q121 : ck header 1179 chunk121=true := by decide +kernel
private theorem q122 : ck header 1195 chunk122=true := by decide +kernel
private theorem q123 : ck header 1207 chunk123=true := by decide +kernel
private theorem q124 : ck header 1216 chunk124=true := by decide +kernel
private theorem q125 : ck header 1230 chunk125=true := by decide +kernel
private theorem q126 : ck header 1239 chunk126=true := by decide +kernel
private theorem q127 : ck header 1254 chunk127=true := by decide +kernel
private theorem q128 : ck header 1271 chunk128=true := by decide +kernel
private theorem q129 : ck header 1286 chunk129=true := by decide +kernel
private theorem q130 : ck header 1299 chunk130=true := by decide +kernel
private theorem q131 : ck header 1312 chunk131=true := by decide +kernel
private theorem q132 : ck header 1328 chunk132=true := by decide +kernel
private theorem q133 : ck header 1340 chunk133=true := by decide +kernel
private theorem q134 : ck header 1352 chunk134=true := by decide +kernel
private theorem q135 : ck header 1365 chunk135=true := by decide +kernel
private theorem q136 : ck header 1382 chunk136=true := by decide +kernel
private theorem q137 : ck header 1398 chunk137=true := by decide +kernel
private theorem q138 : ck header 1411 chunk138=true := by decide +kernel
private theorem q139 : ck header 1420 chunk139=true := by decide +kernel
private theorem q140 : ck header 1430 chunk140=true := by decide +kernel
private theorem q141 : ck header 1444 chunk141=true := by decide +kernel
private theorem q142 : ck header 1453 chunk142=true := by decide +kernel
private theorem q143 : ck header 1462 chunk143=true := by decide +kernel
private theorem q144 : ck header 1479 chunk144=true := by decide +kernel
private theorem q145 : ck header 1491 chunk145=true := by decide +kernel
private theorem q146 : ck header 1505 chunk146=true := by decide +kernel
private theorem q147 : ck header 1516 chunk147=true := by decide +kernel
private theorem q148 : ck header 1530 chunk148=true := by decide +kernel
private theorem q149 : ck header 1544 chunk149=true := by decide +kernel
private theorem q150 : ck header 1557 chunk150=true := by decide +kernel
private theorem q151 : ck header 1570 chunk151=true := by decide +kernel
private theorem q152 : ck header 1585 chunk152=true := by decide +kernel
private theorem q153 : ck header 1602 chunk153=true := by decide +kernel
private theorem q154 : ck header 1617 chunk154=true := by decide +kernel
private theorem q155 : ck header 1632 chunk155=true := by decide +kernel
private theorem q156 : ck header 1652 chunk156=true := by decide +kernel
private theorem q157 : ck header 1672 chunk157=true := by decide +kernel
private theorem q158 : ck header 1681 chunk158=true := by decide +kernel
private theorem q159 : ck header 1691 chunk159=true := by decide +kernel
private theorem q160 : ck header 1704 chunk160=true := by decide +kernel
private theorem q161 : ck header 1716 chunk161=true := by decide +kernel
private theorem q162 : ck header 1727 chunk162=true := by decide +kernel
private theorem q163 : ck header 1735 chunk163=true := by decide +kernel
private theorem q164 : ck header 1742 chunk164=true := by decide +kernel
private theorem q165 : ck header 1753 chunk165=true := by decide +kernel
private theorem q166 : ck header 1762 chunk166=true := by decide +kernel
private theorem q167 : ck header 1770 chunk167=true := by decide +kernel
private theorem q168 : ck header 1776 chunk168=true := by decide +kernel
private theorem q169 : ck header 1783 chunk169=true := by decide +kernel
private theorem q170 : ck header 1790 chunk170=true := by decide +kernel
private theorem q171 : ck header 1798 chunk171=true := by decide +kernel
private theorem q172 : ck header 1805 chunk172=true := by decide +kernel
private theorem q173 : ck header 1812 chunk173=true := by decide +kernel
private theorem q174 : ck header 1820 chunk174=true := by decide +kernel
private theorem q175 : ck header 1826 chunk175=true := by decide +kernel
private theorem q176 : ck header 1833 chunk176=true := by decide +kernel
private theorem q177 : ck header 1839 chunk177=true := by decide +kernel
private theorem q178 : ck header 1848 chunk178=true := by decide +kernel
private theorem q179 : ck header 1856 chunk179=true := by decide +kernel
private theorem q180 : ck header 1874 chunk180=true := by decide +kernel
private theorem q181 : ck header 1892 chunk181=true := by decide +kernel
private theorem q182 : ck header 1909 chunk182=true := by decide +kernel
private theorem q183 : ck header 1929 chunk183=true := by decide +kernel
private theorem q184 : ck header 1940 chunk184=true := by decide +kernel
private theorem q185 : ck header 1957 chunk185=true := by decide +kernel
private theorem q186 : ck header 1970 chunk186=true := by decide +kernel
private theorem q187 : ck header 1984 chunk187=true := by decide +kernel
private theorem q188 : ck header 1990 chunk188=true := by decide +kernel
private theorem q189 : ck header 1994 chunk189=true := by decide +kernel
private theorem q190 : ck header 2007 chunk190=true := by decide +kernel
private theorem q191 : ck header 2013 chunk191=true := by decide +kernel
private theorem q192 : ck header 2017 chunk192=true := by decide +kernel
private theorem q193 : ck header 2021 chunk193=true := by decide +kernel
private theorem q194 : ck header 2028 chunk194=true := by decide +kernel
private theorem q195 : ck header 2044 chunk195=true := by decide +kernel
private theorem q196 : ck header 2052 chunk196=true := by decide +kernel
private theorem q197 : ck header 2057 chunk197=true := by decide +kernel
private theorem q198 : ck header 2064 chunk198=true := by decide +kernel
private theorem q199 : ck header 2071 chunk199=true := by decide +kernel
private theorem q200 : ck header 2078 chunk200=true := by decide +kernel
private theorem q201 : ck header 2087 chunk201=true := by decide +kernel
private theorem q202 : ck header 2097 chunk202=true := by decide +kernel
private theorem q203 : ck header 2102 chunk203=true := by decide +kernel
private theorem q204 : ck header 2107 chunk204=true := by decide +kernel
private theorem q205 : ck header 2111 chunk205=true := by decide +kernel
private theorem q206 : ck header 2116 chunk206=true := by decide +kernel
private theorem q207 : ck header 2121 chunk207=true := by decide +kernel
private theorem q208 : ck header 2126 chunk208=true := by decide +kernel
private theorem q209 : ck header 2132 chunk209=true := by decide +kernel
private theorem q210 : ck header 2137 chunk210=true := by decide +kernel
private theorem q211 : ck header 2142 chunk211=true := by decide +kernel
private theorem q212 : ck header 2146 chunk212=true := by decide +kernel
private theorem q213 : ck header 2150 chunk213=true := by decide +kernel
private theorem q214 : ck header 2155 chunk214=true := by decide +kernel
private theorem q215 : ck header 2160 chunk215=true := by decide +kernel
private theorem q216 : ck header 2166 chunk216=true := by decide +kernel
private theorem q217 : ck header 2172 chunk217=true := by decide +kernel
private theorem q218 : ck header 2177 chunk218=true := by decide +kernel
private theorem q219 : ck header 2184 chunk219=true := by decide +kernel
private theorem q220 : ck header 2189 chunk220=true := by decide +kernel
private theorem q221 : ck header 2193 chunk221=true := by decide +kernel
private theorem q222 : ck header 2198 chunk222=true := by decide +kernel
private theorem q223 : ck header 2202 chunk223=true := by decide +kernel
private theorem q224 : ck header 2207 chunk224=true := by decide +kernel
private theorem q225 : ck header 2212 chunk225=true := by decide +kernel
private theorem q226 : ck header 2217 chunk226=true := by decide +kernel
private theorem q227 : ck header 2224 chunk227=true := by decide +kernel
private theorem q228 : ck header 2233 chunk228=true := by decide +kernel
private theorem q229 : ck header 2243 chunk229=true := by decide +kernel
private theorem q230 : ck header 2249 chunk230=true := by decide +kernel
private theorem q231 : ck header 2255 chunk231=true := by decide +kernel
private theorem q232 : ck header 2261 chunk232=true := by decide +kernel
private theorem q233 : ck header 2266 chunk233=true := by decide +kernel
private theorem q234 : ck header 2271 chunk234=true := by decide +kernel
private theorem q235 : ck header 2276 chunk235=true := by decide +kernel
private theorem q236 : ck header 2281 chunk236=true := by decide +kernel
private theorem q237 : ck header 2286 chunk237=true := by decide +kernel
private theorem q238 : ck header 2293 chunk238=true := by decide +kernel
private theorem q239 : ck header 2301 chunk239=true := by decide +kernel
private theorem q240 : ck header 2307 chunk240=true := by decide +kernel
private theorem q241 : ck header 2317 chunk241=true := by decide +kernel
private theorem q242 : ck header 2329 chunk242=true := by decide +kernel
private theorem q243 : ck header 2338 chunk243=true := by decide +kernel
private theorem q244 : ck header 2347 chunk244=true := by decide +kernel
private theorem q245 : ck header 2353 chunk245=true := by decide +kernel
private theorem q246 : ck header 2360 chunk246=true := by decide +kernel
private theorem q247 : ck header 2370 chunk247=true := by decide +kernel
private theorem q248 : ck header 2375 chunk248=true := by decide +kernel
private theorem q249 : ck header 2381 chunk249=true := by decide +kernel
private theorem q250 : ck header 2386 chunk250=true := by decide +kernel
private theorem q251 : ck header 2392 chunk251=true := by decide +kernel
private theorem q252 : ck header 2402 chunk252=true := by decide +kernel
private theorem q253 : ck header 2409 chunk253=true := by decide +kernel
private theorem q254 : ck header 2420 chunk254=true := by decide +kernel
private theorem q255 : ck header 2429 chunk255=true := by decide +kernel
private theorem q256 : ck header 2435 chunk256=true := by decide +kernel
private theorem q257 : ck header 2449 chunk257=true := by decide +kernel
private theorem q258 : ck header 2454 chunk258=true := by decide +kernel
private theorem q259 : ck header 2463 chunk259=true := by decide +kernel
private theorem q260 : ck header 2469 chunk260=true := by decide +kernel
private theorem q261 : ck header 2474 chunk261=true := by decide +kernel
private theorem q262 : ck header 2481 chunk262=true := by decide +kernel
private theorem q263 : ck header 2487 chunk263=true := by decide +kernel
private theorem q264 : ck header 2498 chunk264=true := by decide +kernel
private theorem q265 : ck header 2506 chunk265=true := by decide +kernel
private theorem q266 : ck header 2518 chunk266=true := by decide +kernel
private theorem q267 : ck header 2523 chunk267=true := by decide +kernel
private theorem q268 : ck header 2529 chunk268=true := by decide +kernel
private theorem q269 : ck header 2537 chunk269=true := by decide +kernel
private theorem q270 : ck header 2542 chunk270=true := by decide +kernel
private theorem q271 : ck header 2548 chunk271=true := by decide +kernel
private theorem q272 : ck header 2553 chunk272=true := by decide +kernel
private theorem q273 : ck header 2560 chunk273=true := by decide +kernel
private theorem q274 : ck header 2565 chunk274=true := by decide +kernel
private theorem q275 : ck header 2571 chunk275=true := by decide +kernel
private theorem q276 : ck header 2578 chunk276=true := by decide +kernel
private theorem q277 : ck header 2586 chunk277=true := by decide +kernel
private theorem q278 : ck header 2593 chunk278=true := by decide +kernel
private theorem q279 : ck header 2599 chunk279=true := by decide +kernel
private theorem q280 : ck header 2606 chunk280=true := by decide +kernel
private theorem q281 : ck header 2613 chunk281=true := by decide +kernel
private theorem q282 : ck header 2619 chunk282=true := by decide +kernel
private theorem q283 : ck header 2626 chunk283=true := by decide +kernel
private theorem q284 : ck header 2632 chunk284=true := by decide +kernel
private theorem q285 : ck header 2638 chunk285=true := by decide +kernel
private theorem q286 : ck header 2642 chunk286=true := by decide +kernel
private theorem q287 : ck header 2648 chunk287=true := by decide +kernel
private theorem q288 : ck header 2657 chunk288=true := by decide +kernel
private theorem q289 : ck header 2665 chunk289=true := by decide +kernel
private theorem q290 : ck header 2672 chunk290=true := by decide +kernel
private theorem q291 : ck header 2679 chunk291=true := by decide +kernel
private theorem q292 : ck header 2688 chunk292=true := by decide +kernel
private theorem q293 : ck header 2697 chunk293=true := by decide +kernel
private theorem q294 : ck header 2709 chunk294=true := by decide +kernel
private theorem q295 : ck header 2719 chunk295=true := by decide +kernel
private theorem q296 : ck header 2727 chunk296=true := by decide +kernel
private theorem q297 : ck header 2733 chunk297=true := by decide +kernel
private theorem q298 : ck header 2739 chunk298=true := by decide +kernel
private theorem q299 : ck header 2745 chunk299=true := by decide +kernel
private theorem q300 : ck header 2751 chunk300=true := by decide +kernel
private theorem q301 : ck header 2757 chunk301=true := by decide +kernel
private theorem q302 : ck header 2766 chunk302=true := by decide +kernel
private theorem q303 : ck header 2772 chunk303=true := by decide +kernel
private theorem q304 : ck header 2777 chunk304=true := by decide +kernel
private theorem q305 : ck header 2783 chunk305=true := by decide +kernel
private theorem q306 : ck header 2788 chunk306=true := by decide +kernel
private theorem q307 : ck header 2793 chunk307=true := by decide +kernel
private theorem q308 : ck header 2798 chunk308=true := by decide +kernel
private theorem q309 : ck header 2805 chunk309=true := by decide +kernel
private theorem q310 : ck header 2812 chunk310=true := by decide +kernel
private theorem q311 : ck header 2818 chunk311=true := by decide +kernel
private theorem q312 : ck header 2825 chunk312=true := by decide +kernel
private theorem q313 : ck header 2830 chunk313=true := by decide +kernel
private theorem q314 : ck header 2834 chunk314=true := by decide +kernel
private theorem q315 : ck header 2839 chunk315=true := by decide +kernel
private theorem q316 : ck header 2847 chunk316=true := by decide +kernel
private theorem q317 : ck header 2856 chunk317=true := by decide +kernel
private theorem q318 : ck header 2868 chunk318=true := by decide +kernel
private theorem q319 : ck header 2876 chunk319=true := by decide +kernel
private theorem q320 : ck header 2886 chunk320=true := by decide +kernel
private theorem q321 : ck header 2897 chunk321=true := by decide +kernel
private theorem q322 : ck header 2905 chunk322=true := by decide +kernel
private theorem q323 : ck header 2912 chunk323=true := by decide +kernel
private theorem q324 : ck header 2920 chunk324=true := by decide +kernel
private theorem q325 : ck header 2927 chunk325=true := by decide +kernel
private theorem q326 : ck header 2934 chunk326=true := by decide +kernel
private theorem q327 : ck header 2944 chunk327=true := by decide +kernel
private theorem q328 : ck header 2952 chunk328=true := by decide +kernel
private theorem q329 : ck header 2961 chunk329=true := by decide +kernel
private theorem q330 : ck header 2969 chunk330=true := by decide +kernel
private theorem q331 : ck header 2978 chunk331=true := by decide +kernel
private theorem q332 : ck header 2985 chunk332=true := by decide +kernel
private theorem q333 : ck header 2992 chunk333=true := by decide +kernel
private theorem q334 : ck header 3000 chunk334=true := by decide +kernel
private theorem q335 : ck header 3008 chunk335=true := by decide +kernel
private theorem q336 : ck header 3015 chunk336=true := by decide +kernel
private theorem q337 : ck header 3022 chunk337=true := by decide +kernel
private theorem q338 : ck header 3030 chunk338=true := by decide +kernel
private theorem q339 : ck header 3037 chunk339=true := by decide +kernel
private theorem q340 : ck header 3043 chunk340=true := by decide +kernel
private theorem q341 : ck header 3048 chunk341=true := by decide +kernel
private theorem q342 : ck header 3055 chunk342=true := by decide +kernel
private theorem q343 : ck header 3063 chunk343=true := by decide +kernel
private theorem q344 : ck header 3075 chunk344=true := by decide +kernel
private theorem q345 : ck header 3085 chunk345=true := by decide +kernel
private theorem q346 : ck header 3093 chunk346=true := by decide +kernel
private theorem q347 : ck header 3103 chunk347=true := by decide +kernel
private theorem q348 : ck header 3114 chunk348=true := by decide +kernel
private theorem q349 : ck header 3124 chunk349=true := by decide +kernel
private theorem q350 : ck header 3133 chunk350=true := by decide +kernel
private theorem q351 : ck header 3149 chunk351=true := by decide +kernel
private theorem q352 : ck header 3155 chunk352=true := by decide +kernel
private theorem q353 : ck header 3162 chunk353=true := by decide +kernel
private theorem q354 : ck header 3171 chunk354=true := by decide +kernel
private theorem q355 : ck header 3178 chunk355=true := by decide +kernel
private theorem q356 : ck header 3185 chunk356=true := by decide +kernel
private theorem q357 : ck header 3193 chunk357=true := by decide +kernel
private theorem q358 : ck header 3201 chunk358=true := by decide +kernel
private theorem q359 : ck header 3209 chunk359=true := by decide +kernel
private theorem q360 : ck header 3218 chunk360=true := by decide +kernel
private theorem q361 : ck header 3225 chunk361=true := by decide +kernel
private theorem q362 : ck header 3229 chunk362=true := by decide +kernel
private theorem q363 : ck header 3234 chunk363=true := by decide +kernel
private theorem q364 : ck header 3239 chunk364=true := by decide +kernel
private theorem q365 : ck header 3242 chunk365=true := by decide +kernel
private theorem q366 : ck header 3247 chunk366=true := by decide +kernel
private theorem q367 : ck header 3251 chunk367=true := by decide +kernel
private theorem q368 : ck header 3259 chunk368=true := by decide +kernel
private theorem q369 : ck header 3264 chunk369=true := by decide +kernel
private theorem q370 : ck header 3269 chunk370=true := by decide +kernel
private theorem q371 : ck header 3275 chunk371=true := by decide +kernel
private theorem q372 : ck header 3280 chunk372=true := by decide +kernel
private theorem q373 : ck header 3286 chunk373=true := by decide +kernel
private theorem q374 : ck header 3291 chunk374=true := by decide +kernel
private theorem q375 : ck header 3295 chunk375=true := by decide +kernel
private theorem q376 : ck header 3304 chunk376=true := by decide +kernel
private theorem q377 : ck header 3314 chunk377=true := by decide +kernel
private theorem q378 : ck header 3324 chunk378=true := by decide +kernel
private theorem q379 : ck header 3336 chunk379=true := by decide +kernel
private theorem q380 : ck header 3347 chunk380=true := by decide +kernel
private theorem q381 : ck header 3357 chunk381=true := by decide +kernel
private theorem q382 : ck header 3367 chunk382=true := by decide +kernel
private theorem q383 : ck header 3373 chunk383=true := by decide +kernel
private theorem q384 : ck header 3380 chunk384=true := by decide +kernel
private theorem q385 : ck header 3388 chunk385=true := by decide +kernel
private theorem q386 : ck header 3395 chunk386=true := by decide +kernel
private theorem q387 : ck header 3400 chunk387=true := by decide +kernel
private theorem q388 : ck header 3405 chunk388=true := by decide +kernel
private theorem q389 : ck header 3410 chunk389=true := by decide +kernel
private theorem q390 : ck header 3414 chunk390=true := by decide +kernel
private theorem q391 : ck header 3419 chunk391=true := by decide +kernel
private theorem q392 : ck header 3425 chunk392=true := by decide +kernel
private theorem q393 : ck header 3430 chunk393=true := by decide +kernel
private theorem q394 : ck header 3436 chunk394=true := by decide +kernel
private theorem q395 : ck header 3440 chunk395=true := by decide +kernel
private theorem q396 : ck header 3444 chunk396=true := by decide +kernel
private theorem q397 : ck header 3448 chunk397=true := by decide +kernel
private theorem q398 : ck header 3452 chunk398=true := by decide +kernel
private theorem q399 : ck header 3456 chunk399=true := by decide +kernel
private theorem q400 : ck header 3461 chunk400=true := by decide +kernel
private theorem q401 : ck header 3466 chunk401=true := by decide +kernel
private theorem q402 : ck header 3471 chunk402=true := by decide +kernel
private theorem q403 : ck header 3477 chunk403=true := by decide +kernel
private theorem q404 : ck header 3483 chunk404=true := by decide +kernel
private theorem q405 : ck header 3488 chunk405=true := by decide +kernel
private theorem q406 : ck header 3493 chunk406=true := by decide +kernel
private theorem q407 : ck header 3497 chunk407=true := by decide +kernel
private theorem q408 : ck header 3501 chunk408=true := by decide +kernel
private theorem q409 : ck header 3505 chunk409=true := by decide +kernel
private theorem q410 : ck header 3509 chunk410=true := by decide +kernel
private theorem q411 : ck header 3515 chunk411=true := by decide +kernel
private theorem q412 : ck header 3520 chunk412=true := by decide +kernel
private theorem q413 : ck header 3525 chunk413=true := by decide +kernel
private theorem q414 : ck header 3533 chunk414=true := by decide +kernel
private theorem q415 : ck header 3541 chunk415=true := by decide +kernel
private theorem q416 : ck header 3547 chunk416=true := by decide +kernel
private theorem q417 : ck header 3553 chunk417=true := by decide +kernel
private theorem q418 : ck header 3560 chunk418=true := by decide +kernel
private theorem q419 : ck header 3565 chunk419=true := by decide +kernel
private theorem q420 : ck header 3570 chunk420=true := by decide +kernel
private theorem q421 : ck header 3577 chunk421=true := by decide +kernel
private theorem q422 : ck header 3582 chunk422=true := by decide +kernel
private theorem q423 : ck header 3587 chunk423=true := by decide +kernel
private theorem q424 : ck header 3592 chunk424=true := by decide +kernel
private theorem q425 : ck header 3598 chunk425=true := by decide +kernel
private theorem q426 : ck header 3604 chunk426=true := by decide +kernel
private theorem q427 : ck header 3611 chunk427=true := by decide +kernel
private theorem q428 : ck header 3620 chunk428=true := by decide +kernel
private theorem q429 : ck header 3627 chunk429=true := by decide +kernel
private theorem q430 : ck header 3635 chunk430=true := by decide +kernel
private theorem q431 : ck header 3646 chunk431=true := by decide +kernel
private theorem q432 : ck header 3652 chunk432=true := by decide +kernel
private theorem q433 : ck header 3659 chunk433=true := by decide +kernel
private theorem q434 : ck header 3665 chunk434=true := by decide +kernel
private theorem q435 : ck header 3672 chunk435=true := by decide +kernel
private theorem q436 : ck header 3678 chunk436=true := by decide +kernel
private theorem q437 : ck header 3687 chunk437=true := by decide +kernel
private theorem q438 : ck header 3694 chunk438=true := by decide +kernel
private theorem q439 : ck header 3700 chunk439=true := by decide +kernel
private theorem q440 : ck header 3707 chunk440=true := by decide +kernel
private theorem q441 : ck header 3714 chunk441=true := by decide +kernel
private theorem q442 : ck header 3722 chunk442=true := by decide +kernel
private theorem q443 : ck header 3728 chunk443=true := by decide +kernel
private theorem q444 : ck header 3736 chunk444=true := by decide +kernel
private theorem q445 : ck header 3743 chunk445=true := by decide +kernel
private theorem q446 : ck header 3752 chunk446=true := by decide +kernel
private theorem q447 : ck header 3757 chunk447=true := by decide +kernel
private theorem q448 : ck header 3763 chunk448=true := by decide +kernel
private theorem q449 : ck header 3771 chunk449=true := by decide +kernel
private theorem q450 : ck header 3781 chunk450=true := by decide +kernel
private theorem q451 : ck header 3786 chunk451=true := by decide +kernel
private theorem q452 : ck header 3791 chunk452=true := by decide +kernel
private theorem q453 : ck header 3798 chunk453=true := by decide +kernel
private theorem q454 : ck header 3804 chunk454=true := by decide +kernel
private theorem q455 : ck header 3812 chunk455=true := by decide +kernel
private theorem q456 : ck header 3820 chunk456=true := by decide +kernel
private theorem q457 : ck header 3827 chunk457=true := by decide +kernel
private theorem q458 : ck header 3833 chunk458=true := by decide +kernel
private theorem q459 : ck header 3838 chunk459=true := by decide +kernel
private theorem q460 : ck header 3844 chunk460=true := by decide +kernel
private theorem q461 : ck header 3849 chunk461=true := by decide +kernel
private theorem q462 : ck header 3854 chunk462=true := by decide +kernel
private theorem q463 : ck header 3862 chunk463=true := by decide +kernel
private theorem q464 : ck header 3867 chunk464=true := by decide +kernel
private theorem q465 : ck header 3873 chunk465=true := by decide +kernel
private theorem q466 : ck header 3880 chunk466=true := by decide +kernel
private theorem q467 : ck header 3885 chunk467=true := by decide +kernel
private theorem q468 : ck header 3891 chunk468=true := by decide +kernel
private theorem q469 : ck header 3898 chunk469=true := by decide +kernel
private theorem q470 : ck header 3904 chunk470=true := by decide +kernel
private theorem q471 : ck header 3909 chunk471=true := by decide +kernel
private theorem q472 : ck header 3915 chunk472=true := by decide +kernel
private theorem q473 : ck header 3921 chunk473=true := by decide +kernel
private theorem q474 : ck header 3927 chunk474=true := by decide +kernel
private theorem q475 : ck header 3932 chunk475=true := by decide +kernel
private theorem q476 : ck header 3939 chunk476=true := by decide +kernel
private theorem q477 : ck header 3947 chunk477=true := by decide +kernel
private theorem q478 : ck header 3952 chunk478=true := by decide +kernel
private theorem q479 : ck header 3960 chunk479=true := by decide +kernel
private theorem q480 : ck header 3967 chunk480=true := by decide +kernel
private theorem q481 : ck header 3973 chunk481=true := by decide +kernel
private theorem q482 : ck header 3979 chunk482=true := by decide +kernel
private theorem q483 : ck header 3987 chunk483=true := by decide +kernel
private theorem q484 : ck header 3994 chunk484=true := by decide +kernel
private theorem q485 : ck header 4002 chunk485=true := by decide +kernel
private theorem q486 : ck header 4009 chunk486=true := by decide +kernel
private theorem q487 : ck header 4014 chunk487=true := by decide +kernel
private theorem q488 : ck header 4022 chunk488=true := by decide +kernel
private theorem q489 : ck header 4028 chunk489=true := by decide +kernel
private theorem q490 : ck header 4035 chunk490=true := by decide +kernel
private theorem q491 : ck header 4043 chunk491=true := by decide +kernel
private theorem q492 : ck header 4053 chunk492=true := by decide +kernel
private theorem q493 : ck header 4060 chunk493=true := by decide +kernel
private theorem q494 : ck header 4068 chunk494=true := by decide +kernel
private theorem q495 : ck header 4078 chunk495=true := by decide +kernel
private theorem q496 : ck header 4085 chunk496=true := by decide +kernel
private theorem q497 : ck header 4091 chunk497=true := by decide +kernel
private theorem q498 : ck header 4098 chunk498=true := by decide +kernel
private theorem q499 : ck header 4105 chunk499=true := by decide +kernel
private theorem q500 : ck header 4111 chunk500=true := by decide +kernel
private theorem q501 : ck header 4116 chunk501=true := by decide +kernel
private theorem q502 : ck header 4124 chunk502=true := by decide +kernel
private theorem q503 : ck header 4130 chunk503=true := by decide +kernel
private theorem q504 : ck header 4137 chunk504=true := by decide +kernel
private theorem q505 : ck header 4143 chunk505=true := by decide +kernel
private theorem q506 : ck header 4152 chunk506=true := by decide +kernel
private theorem q507 : ck header 4159 chunk507=true := by decide +kernel
private theorem q508 : ck header 4167 chunk508=true := by decide +kernel
private theorem q509 : ck header 4176 chunk509=true := by decide +kernel
private theorem q510 : ck header 4185 chunk510=true := by decide +kernel
private theorem q511 : ck header 4191 chunk511=true := by decide +kernel
private theorem q512 : ck header 4197 chunk512=true := by decide +kernel
private theorem q513 : ck header 4202 chunk513=true := by decide +kernel
private theorem q514 : ck header 4209 chunk514=true := by decide +kernel
private theorem q515 : ck header 4217 chunk515=true := by decide +kernel
private theorem q516 : ck header 4223 chunk516=true := by decide +kernel
private theorem q517 : ck header 4229 chunk517=true := by decide +kernel
private theorem q518 : ck header 4233 chunk518=true := by decide +kernel
private theorem q519 : ck header 4237 chunk519=true := by decide +kernel
private theorem q520 : ck header 4240 chunk520=true := by decide +kernel
private theorem q521 : ck header 4245 chunk521=true := by decide +kernel
private theorem q522 : ck header 4250 chunk522=true := by decide +kernel
private theorem q523 : ck header 4256 chunk523=true := by decide +kernel
private theorem q524 : ck header 4261 chunk524=true := by decide +kernel
private theorem q525 : ck header 4265 chunk525=true := by decide +kernel
private theorem q526 : ck header 4269 chunk526=true := by decide +kernel
private theorem q527 : ck header 4274 chunk527=true := by decide +kernel
private theorem q528 : ck header 4280 chunk528=true := by decide +kernel
private theorem q529 : ck header 4286 chunk529=true := by decide +kernel
private theorem q530 : ck header 4295 chunk530=true := by decide +kernel
private theorem q531 : ck header 4302 chunk531=true := by decide +kernel
private theorem q532 : ck header 4311 chunk532=true := by decide +kernel
private theorem q533 : ck header 4319 chunk533=true := by decide +kernel
private theorem q534 : ck header 4328 chunk534=true := by decide +kernel
private theorem q535 : ck header 4335 chunk535=true := by decide +kernel
private theorem q536 : ck header 4341 chunk536=true := by decide +kernel
private theorem q537 : ck header 4346 chunk537=true := by decide +kernel
private theorem q538 : ck header 4352 chunk538=true := by decide +kernel
private theorem q539 : ck header 4358 chunk539=true := by decide +kernel
private theorem q540 : ck header 4362 chunk540=true := by decide +kernel
private theorem q541 : ck header 4367 chunk541=true := by decide +kernel
private theorem q542 : ck header 4372 chunk542=true := by decide +kernel
private theorem q543 : ck header 4377 chunk543=true := by decide +kernel
private theorem q544 : ck header 4381 chunk544=true := by decide +kernel
private theorem q545 : ck header 4385 chunk545=true := by decide +kernel
private theorem q546 : ck header 4390 chunk546=true := by decide +kernel
private theorem q547 : ck header 4394 chunk547=true := by decide +kernel
private theorem q548 : ck header 4399 chunk548=true := by decide +kernel
private theorem q549 : ck header 4404 chunk549=true := by decide +kernel
private theorem q550 : ck header 4409 chunk550=true := by decide +kernel
private theorem q551 : ck header 4415 chunk551=true := by decide +kernel
private theorem q552 : ck header 4422 chunk552=true := by decide +kernel
private theorem q553 : ck header 4430 chunk553=true := by decide +kernel
private theorem q554 : ck header 4435 chunk554=true := by decide +kernel
private theorem q555 : ck header 4440 chunk555=true := by decide +kernel
private theorem q556 : ck header 4445 chunk556=true := by decide +kernel
private theorem q557 : ck header 4451 chunk557=true := by decide +kernel
private theorem q558 : ck header 4459 chunk558=true := by decide +kernel
private theorem q559 : ck header 4470 chunk559=true := by decide +kernel
private theorem q560 : ck header 4477 chunk560=true := by decide +kernel
private theorem q561 : ck header 4482 chunk561=true := by decide +kernel
private theorem q562 : ck header 4489 chunk562=true := by decide +kernel
private theorem q563 : ck header 4498 chunk563=true := by decide +kernel
private theorem q564 : ck header 4505 chunk564=true := by decide +kernel
private theorem q565 : ck header 4511 chunk565=true := by decide +kernel
private theorem q566 : ck header 4517 chunk566=true := by decide +kernel
private theorem q567 : ck header 4523 chunk567=true := by decide +kernel
private theorem q568 : ck header 4528 chunk568=true := by decide +kernel
private theorem q569 : ck header 4533 chunk569=true := by decide +kernel
private theorem q570 : ck header 4539 chunk570=true := by decide +kernel
private theorem q571 : ck header 4548 chunk571=true := by decide +kernel
private theorem q572 : ck header 4554 chunk572=true := by decide +kernel
private theorem q573 : ck header 4561 chunk573=true := by decide +kernel
private theorem q574 : ck header 4567 chunk574=true := by decide +kernel
private theorem q575 : ck header 4574 chunk575=true := by decide +kernel
private theorem q576 : ck header 4580 chunk576=true := by decide +kernel
private theorem q577 : ck header 4586 chunk577=true := by decide +kernel
private theorem q578 : ck header 4593 chunk578=true := by decide +kernel
private theorem q579 : ck header 4599 chunk579=true := by decide +kernel
private theorem q580 : ck header 4604 chunk580=true := by decide +kernel
private theorem q581 : ck header 4611 chunk581=true := by decide +kernel
private theorem q582 : ck header 4616 chunk582=true := by decide +kernel
private theorem q583 : ck header 4623 chunk583=true := by decide +kernel
private theorem q584 : ck header 4629 chunk584=true := by decide +kernel
private theorem q585 : ck header 4637 chunk585=true := by decide +kernel
private theorem q586 : ck header 4645 chunk586=true := by decide +kernel
private theorem q587 : ck header 4652 chunk587=true := by decide +kernel
private theorem q588 : ck header 4660 chunk588=true := by decide +kernel
private theorem q589 : ck header 4666 chunk589=true := by decide +kernel
private theorem q590 : ck header 4674 chunk590=true := by decide +kernel
private theorem q591 : ck header 4680 chunk591=true := by decide +kernel
private theorem q592 : ck header 4688 chunk592=true := by decide +kernel
private theorem q593 : ck header 4695 chunk593=true := by decide +kernel
private theorem q594 : ck header 4701 chunk594=true := by decide +kernel
private theorem q595 : ck header 4708 chunk595=true := by decide +kernel
private theorem q596 : ck header 4715 chunk596=true := by decide +kernel
private theorem q597 : ck header 4723 chunk597=true := by decide +kernel
private theorem q598 : ck header 4732 chunk598=true := by decide +kernel
private theorem q599 : ck header 4740 chunk599=true := by decide +kernel
private theorem q600 : ck header 4748 chunk600=true := by decide +kernel
private theorem q601 : ck header 4755 chunk601=true := by decide +kernel
private theorem q602 : ck header 4761 chunk602=true := by decide +kernel
private theorem q603 : ck header 4764 chunk603=true := by decide +kernel
private theorem q604 : ck header 4768 chunk604=true := by decide +kernel
private theorem q605 : ck header 4773 chunk605=true := by decide +kernel
private theorem q606 : ck header 4777 chunk606=true := by decide +kernel
private theorem q607 : ck header 4781 chunk607=true := by decide +kernel
private theorem q608 : ck header 4788 chunk608=true := by decide +kernel
private theorem q609 : ck header 4794 chunk609=true := by decide +kernel
private theorem q610 : ck header 4804 chunk610=true := by decide +kernel
private theorem q611 : ck header 4811 chunk611=true := by decide +kernel
private theorem q612 : ck header 4816 chunk612=true := by decide +kernel
private theorem q613 : ck header 4821 chunk613=true := by decide +kernel
private theorem q614 : ck header 4826 chunk614=true := by decide +kernel
private theorem q615 : ck header 4832 chunk615=true := by decide +kernel
private theorem q616 : ck header 4838 chunk616=true := by decide +kernel
private theorem q617 : ck header 4843 chunk617=true := by decide +kernel
private theorem q618 : ck header 4848 chunk618=true := by decide +kernel
private theorem q619 : ck header 4854 chunk619=true := by decide +kernel
private theorem q620 : ck header 4860 chunk620=true := by decide +kernel
private theorem p0 : G header 0 Row314CompFiveGraph.part0.get := (ag (a:=119) (ag (a:=90) (ag (a:=52) (ag (a:=20) (cg q0) (ag (a:=18) (cg q1) (cg q2))) (ag (a:=11) (cg q3) (ag (a:=15) (cg q4) (cg q5)))) (ag (a:=14) (ag (a:=4) (cg q6) (ag (a:=5) (cg q7) (cg q8))) (ag (a:=4) (cg q9) (ag (a:=5) (cg q10) (cg q11))))) (ag (a:=34) (ag (a:=18) (ag (a:=6) (cg q12) (ag (a:=6) (cg q13) (cg q14))) (ag (a:=5) (cg q15) (ag (a:=5) (cg q16) (cg q17)))) (ag (a:=16) (ag (a:=5) (cg q18) (ag (a:=5) (cg q19) (cg q20))) (ag (a:=6) (cg q21) (ag (a:=8) (cg q22) (cg q23))))))
private theorem p1 : G header 189 Row314CompFiveGraph.part1.get := (ag (a:=77) (ag (a:=36) (ag (a:=16) (ag (a:=5) (cg q24) (ag (a:=5) (cg q25) (cg q26))) (ag (a:=6) (cg q27) (ag (a:=5) (cg q28) (cg q29)))) (ag (a:=23) (ag (a:=7) (cg q30) (ag (a:=8) (cg q31) (cg q32))) (ag (a:=7) (cg q33) (ag (a:=6) (cg q34) (cg q35))))) (ag (a:=57) (ag (a:=22) (ag (a:=7) (cg q36) (ag (a:=10) (cg q37) (cg q38))) (ag (a:=7) (cg q39) (ag (a:=17) (cg q40) (cg q41)))) (ag (a:=43) (ag (a:=16) (cg q42) (ag (a:=14) (cg q43) (cg q44))) (ag (a:=10) (cg q45) (ag (a:=7) (cg q46) (cg q47))))))
private theorem p2 : G header 388 Row314CompFiveGraph.part2.get := (ag (a:=147) (ag (a:=59) (ag (a:=32) (ag (a:=5) (cg q48) (ag (a:=9) (cg q49) (cg q50))) (ag (a:=12) (cg q51) (ag (a:=6) (cg q52) (cg q53)))) (ag (a:=44) (ag (a:=17) (cg q54) (ag (a:=16) (cg q55) (cg q56))) (ag (a:=10) (cg q57) (ag (a:=15) (cg q58) (cg q59))))) (ag (a:=63) (ag (a:=39) (ag (a:=10) (cg q60) (ag (a:=12) (cg q61) (cg q62))) (ag (a:=9) (cg q63) (ag (a:=8) (cg q64) (cg q65)))) (ag (a:=31) (ag (a:=8) (cg q66) (ag (a:=12) (cg q67) (cg q68))) (ag (a:=14) (cg q69) (ag (a:=15) (cg q70) (cg q71))))))
private theorem p3 : G header 674 Row314CompFiveGraph.part3.get := (ag (a:=125) (ag (a:=75) (ag (a:=38) (ag (a:=13) (cg q72) (ag (a:=11) (cg q73) (cg q74))) (ag (a:=19) (cg q75) (ag (a:=9) (cg q76) (cg q77)))) (ag (a:=27) (ag (a:=7) (cg q78) (ag (a:=10) (cg q79) (cg q80))) (ag (a:=7) (cg q81) (ag (a:=7) (cg q82) (cg q83))))) (ag (a:=55) (ag (a:=28) (ag (a:=9) (cg q84) (ag (a:=9) (cg q85) (cg q86))) (ag (a:=10) (cg q87) (ag (a:=9) (cg q88) (cg q89)))) (ag (a:=22) (ag (a:=9) (cg q90) (ag (a:=6) (cg q91) (cg q92))) (ag (a:=9) (cg q93) (ag (a:=12) (cg q94) (cg q95))))))
private theorem p4 : G header 906 Row314CompFiveGraph.part4.get := (ag (a:=142) (ag (a:=58) (ag (a:=24) (ag (a:=5) (cg q96) (ag (a:=6) (cg q97) (cg q98))) (ag (a:=11) (cg q99) (ag (a:=13) (cg q100) (cg q101)))) (ag (a:=54) (ag (a:=19) (cg q102) (ag (a:=16) (cg q103) (cg q104))) (ag (a:=13) (cg q105) (ag (a:=7) (cg q106) (cg q107))))) (ag (a:=66) (ag (a:=32) (ag (a:=13) (cg q108) (ag (a:=7) (cg q109) (cg q110))) (ag (a:=10) (cg q111) (ag (a:=15) (cg q112) (cg q113)))) (ag (a:=31) (ag (a:=12) (cg q114) (ag (a:=11) (cg q115) (cg q116))) (ag (a:=10) (cg q117) (ag (a:=6) (cg q118) (cg q119))))))
private theorem p5 : G header 1169 Row314CompFiveGraph.part5.get := (ag (a:=159) (ag (a:=70) (ag (a:=38) (ag (a:=10) (cg q120) (ag (a:=16) (cg q121) (cg q122))) (ag (a:=9) (cg q123) (ag (a:=14) (cg q124) (cg q125)))) (ag (a:=47) (ag (a:=15) (cg q126) (ag (a:=17) (cg q127) (cg q128))) (ag (a:=13) (cg q129) (ag (a:=13) (cg q130) (cg q131))))) (ag (a:=83) (ag (a:=37) (ag (a:=12) (cg q132) (ag (a:=12) (cg q133) (cg q134))) (ag (a:=17) (cg q135) (ag (a:=16) (cg q136) (cg q137)))) (ag (a:=33) (ag (a:=9) (cg q138) (ag (a:=10) (cg q139) (cg q140))) (ag (a:=9) (cg q141) (ag (a:=9) (cg q142) (cg q143))))))
private theorem p6 : G header 1479 Row314CompFiveGraph.part6.get := (ag (a:=173) (ag (a:=78) (ag (a:=37) (ag (a:=12) (cg q144) (ag (a:=14) (cg q145) (cg q146))) (ag (a:=14) (cg q147) (ag (a:=14) (cg q148) (cg q149)))) (ag (a:=45) (ag (a:=13) (cg q150) (ag (a:=15) (cg q151) (cg q152))) (ag (a:=15) (cg q153) (ag (a:=15) (cg q154) (cg q155))))) (ag (a:=75) (ag (a:=39) (ag (a:=20) (cg q156) (ag (a:=9) (cg q157) (cg q158))) (ag (a:=13) (cg q159) (ag (a:=12) (cg q160) (cg q161)))) (ag (a:=26) (ag (a:=8) (cg q162) (ag (a:=7) (cg q163) (cg q164))) (ag (a:=9) (cg q165) (ag (a:=8) (cg q166) (cg q167))))))
private theorem p7 : G header 1776 Row314CompFiveGraph.part7.get := (ag (a:=98) (ag (a:=44) (ag (a:=22) (ag (a:=7) (cg q168) (ag (a:=7) (cg q169) (cg q170))) (ag (a:=7) (cg q171) (ag (a:=7) (cg q172) (cg q173)))) (ag (a:=19) (ag (a:=6) (cg q174) (ag (a:=7) (cg q175) (cg q176))) (ag (a:=9) (cg q177) (ag (a:=8) (cg q178) (cg q179))))) (ag (a:=96) (ag (a:=55) (ag (a:=18) (cg q180) (ag (a:=17) (cg q181) (cg q182))) (ag (a:=11) (cg q183) (ag (a:=17) (cg q184) (cg q185)))) (ag (a:=24) (ag (a:=14) (cg q186) (ag (a:=6) (cg q187) (cg q188))) (ag (a:=13) (cg q189) (ag (a:=6) (cg q190) (cg q191))))))
private theorem p8 : G header 2017 Row314CompFiveGraph.part8.get := (ag (a:=90) (ag (a:=47) (ag (a:=27) (ag (a:=4) (cg q192) (ag (a:=7) (cg q193) (cg q194))) (ag (a:=8) (cg q195) (ag (a:=5) (cg q196) (cg q197)))) (ag (a:=23) (ag (a:=7) (cg q198) (ag (a:=7) (cg q199) (cg q200))) (ag (a:=10) (cg q201) (ag (a:=5) (cg q202) (cg q203))))) (ag (a:=30) (ag (a:=14) (ag (a:=4) (cg q204) (ag (a:=5) (cg q205) (cg q206))) (ag (a:=5) (cg q207) (ag (a:=6) (cg q208) (cg q209)))) (ag (a:=13) (ag (a:=5) (cg q210) (ag (a:=4) (cg q211) (cg q212))) (ag (a:=5) (cg q213) (ag (a:=5) (cg q214) (cg q215))))))
private theorem p9 : G header 2166 Row314CompFiveGraph.part9.get := (ag (a:=67) (ag (a:=32) (ag (a:=18) (ag (a:=6) (cg q216) (ag (a:=5) (cg q217) (cg q218))) (ag (a:=5) (cg q219) (ag (a:=4) (cg q220) (cg q221)))) (ag (a:=14) (ag (a:=4) (cg q222) (ag (a:=5) (cg q223) (cg q224))) (ag (a:=5) (cg q225) (ag (a:=7) (cg q226) (cg q227))))) (ag (a:=38) (ag (a:=22) (ag (a:=10) (cg q228) (ag (a:=6) (cg q229) (cg q230))) (ag (a:=6) (cg q231) (ag (a:=5) (cg q232) (cg q233)))) (ag (a:=15) (ag (a:=5) (cg q234) (ag (a:=5) (cg q235) (cg q236))) (ag (a:=7) (cg q237) (ag (a:=8) (cg q238) (cg q239))))))
private theorem p10 : G header 2307 Row314CompFiveGraph.part10.get := (ag (a:=95) (ag (a:=53) (ag (a:=31) (ag (a:=10) (cg q240) (ag (a:=12) (cg q241) (cg q242))) (ag (a:=9) (cg q243) (ag (a:=6) (cg q244) (cg q245)))) (ag (a:=21) (ag (a:=10) (cg q246) (ag (a:=5) (cg q247) (cg q248))) (ag (a:=5) (cg q249) (ag (a:=6) (cg q250) (cg q251))))) (ag (a:=52) (ag (a:=27) (ag (a:=7) (cg q252) (ag (a:=11) (cg q253) (cg q254))) (ag (a:=6) (cg q255) (ag (a:=14) (cg q256) (cg q257)))) (ag (a:=20) (ag (a:=9) (cg q258) (ag (a:=6) (cg q259) (cg q260))) (ag (a:=7) (cg q261) (ag (a:=6) (cg q262) (cg q263))))))
private theorem p11 : G header 2498 Row314CompFiveGraph.part11.get := (ag (a:=80) (ag (a:=44) (ag (a:=25) (ag (a:=8) (cg q264) (ag (a:=12) (cg q265) (cg q266))) (ag (a:=6) (cg q267) (ag (a:=8) (cg q268) (cg q269)))) (ag (a:=18) (ag (a:=6) (cg q270) (ag (a:=5) (cg q271) (cg q272))) (ag (a:=5) (cg q273) (ag (a:=6) (cg q274) (cg q275))))) (ag (a:=41) (ag (a:=21) (ag (a:=8) (cg q276) (ag (a:=7) (cg q277) (cg q278))) (ag (a:=7) (cg q279) (ag (a:=7) (cg q280) (cg q281)))) (ag (a:=19) (ag (a:=7) (cg q282) (ag (a:=6) (cg q283) (cg q284))) (ag (a:=4) (cg q285) (ag (a:=6) (cg q286) (cg q287))))))
private theorem p12 : G header 2657 Row314CompFiveGraph.part12.get := (ag (a:=94) (ag (a:=52) (ag (a:=22) (ag (a:=8) (cg q288) (ag (a:=7) (cg q289) (cg q290))) (ag (a:=9) (cg q291) (ag (a:=9) (cg q292) (cg q293)))) (ag (a:=24) (ag (a:=10) (cg q294) (ag (a:=8) (cg q295) (cg q296))) (ag (a:=6) (cg q297) (ag (a:=6) (cg q298) (cg q299))))) (ag (a:=37) (ag (a:=21) (ag (a:=6) (cg q300) (ag (a:=9) (cg q301) (cg q302))) (ag (a:=5) (cg q303) (ag (a:=6) (cg q304) (cg q305)))) (ag (a:=17) (ag (a:=5) (cg q306) (ag (a:=5) (cg q307) (cg q308))) (ag (a:=7) (cg q309) (ag (a:=6) (cg q310) (cg q311))))))
private theorem p13 : G header 2825 Row314CompFiveGraph.part13.get := (ag (a:=95) (ag (a:=43) (ag (a:=14) (ag (a:=5) (cg q312) (ag (a:=4) (cg q313) (cg q314))) (ag (a:=8) (cg q315) (ag (a:=9) (cg q316) (cg q317)))) (ag (a:=29) (ag (a:=8) (cg q318) (ag (a:=10) (cg q319) (cg q320))) (ag (a:=8) (cg q321) (ag (a:=7) (cg q322) (cg q323))))) (ag (a:=49) (ag (a:=24) (ag (a:=7) (cg q324) (ag (a:=7) (cg q325) (cg q326))) (ag (a:=8) (cg q327) (ag (a:=9) (cg q328) (cg q329)))) (ag (a:=23) (ag (a:=9) (cg q330) (ag (a:=7) (cg q331) (cg q332))) (ag (a:=8) (cg q333) (ag (a:=8) (cg q334) (cg q335))))))
private theorem p14 : G header 3015 Row314CompFiveGraph.part14.get := (ag (a:=99) (ag (a:=40) (ag (a:=22) (ag (a:=7) (cg q336) (ag (a:=8) (cg q337) (cg q338))) (ag (a:=6) (cg q339) (ag (a:=5) (cg q340) (cg q341)))) (ag (a:=30) (ag (a:=8) (cg q342) (ag (a:=12) (cg q343) (cg q344))) (ag (a:=8) (cg q345) (ag (a:=10) (cg q346) (cg q347))))) (ag (a:=57) (ag (a:=35) (ag (a:=10) (cg q348) (ag (a:=9) (cg q349) (cg q350))) (ag (a:=6) (cg q351) (ag (a:=7) (cg q352) (cg q353)))) (ag (a:=22) (ag (a:=7) (cg q354) (ag (a:=7) (cg q355) (cg q356))) (ag (a:=8) (cg q357) (ag (a:=8) (cg q358) (cg q359))))))
private theorem p15 : G header 3218 Row314CompFiveGraph.part15.get := (ag (a:=62) (ag (a:=29) (ag (a:=16) (ag (a:=7) (cg q360) (ag (a:=4) (cg q361) (cg q362))) (ag (a:=5) (cg q363) (ag (a:=3) (cg q364) (cg q365)))) (ag (a:=17) (ag (a:=4) (cg q366) (ag (a:=8) (cg q367) (cg q368))) (ag (a:=5) (cg q369) (ag (a:=6) (cg q370) (cg q371))))) (ag (a:=44) (ag (a:=15) (ag (a:=6) (cg q372) (ag (a:=5) (cg q373) (cg q374))) (ag (a:=9) (cg q375) (ag (a:=10) (cg q376) (cg q377)))) (ag (a:=33) (ag (a:=12) (cg q378) (ag (a:=11) (cg q379) (cg q380))) (ag (a:=10) (cg q381) (ag (a:=6) (cg q382) (cg q383))))))
private theorem p16 : G header 3380 Row314CompFiveGraph.part16.get := (ag (a:=64) (ag (a:=34) (ag (a:=20) (ag (a:=8) (cg q384) (ag (a:=7) (cg q385) (cg q386))) (ag (a:=5) (cg q387) (ag (a:=5) (cg q388) (cg q389)))) (ag (a:=16) (ag (a:=5) (cg q390) (ag (a:=6) (cg q391) (cg q392))) (ag (a:=6) (cg q393) (ag (a:=4) (cg q394) (cg q395))))) (ag (a:=27) (ag (a:=12) (ag (a:=4) (cg q396) (ag (a:=4) (cg q397) (cg q398))) (ag (a:=5) (cg q399) (ag (a:=5) (cg q400) (cg q401)))) (ag (a:=17) (ag (a:=6) (cg q402) (ag (a:=6) (cg q403) (cg q404))) (ag (a:=5) (cg q405) (ag (a:=4) (cg q406) (cg q407))))))
private theorem p17 : G header 3501 Row314CompFiveGraph.part17.get := (ag (a:=69) (ag (a:=32) (ag (a:=14) (ag (a:=4) (cg q408) (ag (a:=4) (cg q409) (cg q410))) (ag (a:=5) (cg q411) (ag (a:=5) (cg q412) (cg q413)))) (ag (a:=20) (ag (a:=8) (cg q414) (ag (a:=6) (cg q415) (cg q416))) (ag (a:=7) (cg q417) (ag (a:=5) (cg q418) (cg q419))))) (ag (a:=34) (ag (a:=17) (ag (a:=7) (cg q420) (ag (a:=5) (cg q421) (cg q422))) (ag (a:=5) (cg q423) (ag (a:=6) (cg q424) (cg q425)))) (ag (a:=23) (ag (a:=7) (cg q426) (ag (a:=9) (cg q427) (cg q428))) (ag (a:=8) (cg q429) (ag (a:=11) (cg q430) (cg q431))))))
private theorem p18 : G header 3652 Row314CompFiveGraph.part18.get := (ag (a:=84) (ag (a:=42) (ag (a:=20) (ag (a:=7) (cg q432) (ag (a:=6) (cg q433) (cg q434))) (ag (a:=6) (cg q435) (ag (a:=9) (cg q436) (cg q437)))) (ag (a:=20) (ag (a:=6) (cg q438) (ag (a:=7) (cg q439) (cg q440))) (ag (a:=8) (cg q441) (ag (a:=6) (cg q442) (cg q443))))) (ag (a:=45) (ag (a:=21) (ag (a:=7) (cg q444) (ag (a:=9) (cg q445) (cg q446))) (ag (a:=6) (cg q447) (ag (a:=8) (cg q448) (cg q449)))) (ag (a:=17) (ag (a:=5) (cg q450) (ag (a:=5) (cg q451) (cg q452))) (ag (a:=6) (cg q453) (ag (a:=8) (cg q454) (cg q455))))))
private theorem p19 : G header 3820 Row314CompFiveGraph.part19.get := (ag (a:=71) (ag (a:=34) (ag (a:=18) (ag (a:=7) (cg q456) (ag (a:=6) (cg q457) (cg q458))) (ag (a:=6) (cg q459) (ag (a:=5) (cg q460) (cg q461)))) (ag (a:=19) (ag (a:=8) (cg q462) (ag (a:=5) (cg q463) (cg q464))) (ag (a:=7) (cg q465) (ag (a:=5) (cg q466) (cg q467))))) (ag (a:=36) (ag (a:=18) (ag (a:=7) (cg q468) (ag (a:=6) (cg q469) (cg q470))) (ag (a:=6) (cg q471) (ag (a:=6) (cg q472) (cg q473)))) (ag (a:=20) (ag (a:=5) (cg q474) (ag (a:=7) (cg q475) (cg q476))) (ag (a:=5) (cg q477) (ag (a:=8) (cg q478) (cg q479))))))
private theorem p20 : G header 3967 Row314CompFiveGraph.part20.get := (ag (a:=86) (ag (a:=42) (ag (a:=20) (ag (a:=6) (cg q480) (ag (a:=6) (cg q481) (cg q482))) (ag (a:=7) (cg q483) (ag (a:=8) (cg q484) (cg q485)))) (ag (a:=19) (ag (a:=5) (cg q486) (ag (a:=8) (cg q487) (cg q488))) (ag (a:=7) (cg q489) (ag (a:=8) (cg q490) (cg q491))))) (ag (a:=45) (ag (a:=25) (ag (a:=7) (cg q492) (ag (a:=8) (cg q493) (cg q494))) (ag (a:=7) (cg q495) (ag (a:=6) (cg q496) (cg q497)))) (ag (a:=18) (ag (a:=7) (cg q498) (ag (a:=6) (cg q499) (cg q500))) (ag (a:=8) (cg q501) (ag (a:=6) (cg q502) (cg q503))))))
private theorem p21 : G header 4137 Row314CompFiveGraph.part21.get := (ag (a:=86) (ag (a:=48) (ag (a:=22) (ag (a:=6) (cg q504) (ag (a:=9) (cg q505) (cg q506))) (ag (a:=8) (cg q507) (ag (a:=9) (cg q508) (cg q509)))) (ag (a:=17) (ag (a:=6) (cg q510) (ag (a:=6) (cg q511) (cg q512))) (ag (a:=7) (cg q513) (ag (a:=8) (cg q514) (cg q515))))) (ag (a:=27) (ag (a:=14) (ag (a:=6) (cg q516) (ag (a:=4) (cg q517) (cg q518))) (ag (a:=3) (cg q519) (ag (a:=5) (cg q520) (cg q521)))) (ag (a:=15) (ag (a:=6) (cg q522) (ag (a:=5) (cg q523) (cg q524))) (ag (a:=4) (cg q525) (ag (a:=5) (cg q526) (cg q527))))))
private theorem p22 : G header 4280 Row314CompFiveGraph.part22.get := (ag (a:=82) (ag (a:=48) (ag (a:=22) (ag (a:=6) (cg q528) (ag (a:=9) (cg q529) (cg q530))) (ag (a:=9) (cg q531) (ag (a:=8) (cg q532) (cg q533)))) (ag (a:=18) (ag (a:=7) (cg q534) (ag (a:=6) (cg q535) (cg q536))) (ag (a:=6) (cg q537) (ag (a:=6) (cg q538) (cg q539))))) (ag (a:=28) (ag (a:=15) (ag (a:=5) (cg q540) (ag (a:=5) (cg q541) (cg q542))) (ag (a:=4) (cg q543) (ag (a:=4) (cg q544) (cg q545)))) (ag (a:=14) (ag (a:=4) (cg q546) (ag (a:=5) (cg q547) (cg q548))) (ag (a:=5) (cg q549) (ag (a:=6) (cg q550) (cg q551))))))
private theorem p23 : G header 4422 Row314CompFiveGraph.part23.get := (ag (a:=83) (ag (a:=37) (ag (a:=18) (ag (a:=8) (cg q552) (ag (a:=5) (cg q553) (cg q554))) (ag (a:=5) (cg q555) (ag (a:=6) (cg q556) (cg q557)))) (ag (a:=23) (ag (a:=11) (cg q558) (ag (a:=7) (cg q559) (cg q560))) (ag (a:=7) (cg q561) (ag (a:=9) (cg q562) (cg q563))))) (ag (a:=34) (ag (a:=18) (ag (a:=6) (cg q564) (ag (a:=6) (cg q565) (cg q566))) (ag (a:=5) (cg q567) (ag (a:=5) (cg q568) (cg q569)))) (ag (a:=22) (ag (a:=9) (cg q570) (ag (a:=6) (cg q571) (cg q572))) (ag (a:=6) (cg q573) (ag (a:=7) (cg q574) (cg q575))))))
private theorem p24 : G header 4580 Row314CompFiveGraph.part24.get := (ag (a:=80) (ag (a:=36) (ag (a:=19) (ag (a:=6) (cg q576) (ag (a:=7) (cg q577) (cg q578))) (ag (a:=5) (cg q579) (ag (a:=7) (cg q580) (cg q581)))) (ag (a:=21) (ag (a:=7) (cg q582) (ag (a:=6) (cg q583) (cg q584))) (ag (a:=8) (cg q585) (ag (a:=7) (cg q586) (cg q587))))) (ag (a:=41) (ag (a:=20) (ag (a:=6) (cg q588) (ag (a:=8) (cg q589) (cg q590))) (ag (a:=8) (cg q591) (ag (a:=7) (cg q592) (cg q593)))) (ag (a:=22) (ag (a:=7) (cg q594) (ag (a:=7) (cg q595) (cg q596))) (ag (a:=9) (cg q597) (ag (a:=8) (cg q598) (cg q599))))))
private theorem p25 : G header 4748 Row314CompFiveGraph.part25.get := (ag (a:=56) (ag (a:=25) (ag (a:=13) (ag (a:=7) (cg q600) (cg q601)) (ag (a:=3) (cg q602) (ag (a:=4) (cg q603) (cg q604)))) (ag (a:=8) (ag (a:=4) (cg q605) (cg q606)) (ag (a:=7) (cg q607) (ag (a:=6) (cg q608) (cg q609))))) (ag (a:=28) (ag (a:=12) (ag (a:=7) (cg q610) (cg q611)) (ag (a:=5) (cg q612) (ag (a:=5) (cg q613) (cg q614)))) (ag (a:=16) (ag (a:=6) (cg q615) (ag (a:=5) (cg q616) (cg q617))) (ag (a:=6) (cg q618) (ag (a:=6) (cg q619) (cg q620))))))
private theorem bookOK : G header 0 Row314CompFiveGraph.book.get := (ag (a:=2825) (ag (a:=1479) (ag (a:=674) (ag (a:=189) p0 (ag (a:=199) p1 p2)) (ag (a:=232) p3 (ag (a:=263) p4 p5))) (ag (a:=687) (ag (a:=297) p6 (ag (a:=241) p7 p8)) (ag (a:=332) (ag (a:=141) p9 p10) (ag (a:=159) p11 p12)))) (ag (a:=995) (ag (a:=555) (ag (a:=190) p13 (ag (a:=203) p14 p15)) (ag (a:=121) p16 (ag (a:=151) p17 p18))) (ag (a:=460) (ag (a:=147) p19 (ag (a:=170) p20 p21)) (ag (a:=300) (ag (a:=142) p22 p23) (ag (a:=168) p24 p25)))))



private def srcStart (r : Ray) := r.claimStart+r.claimStep*r.start
private def srcStep (r : Ray) := r.claimStep*r.step
private def claimOf (r : Ray) : Claim := ⟨⟨r.claimStart,r.claimStep⟩,r.claimFee⟩

private theorem addresses : states.all (fun r => decide (Matches header r.index (claimOf r)) &&
    decide ((srcStart r,srcStep r)∈sourceRays))=true := by decide +kernel

/-- A selected physical source at companion five lies on one of the listed progressions. -/
theorem source_candidates {h w : ℕ} (buyer : ℕ × ℕ) (mem : buyer ∈ buyers) (five : h%8=7)
    (hit : Row314CostedPointed.terminal h (buyer.1+buyer.2*w)) :
    ∃ p∈sourceRays, ∃ k : ℕ, Row314CommonRank.parent h=p.1+p.2*k := by
  obtain ⟨z,picked,used,_⟩ := hit
  obtain ⟨found,chosen,hw,physical,_⟩ := Row314CompFiveLocate.pick_spec (h/8)
  have same : z=found := Option.some.inj (picked.symm.trans chosen)
  subst found
  obtain ⟨r,rmem,ri,k,hu⟩ := walk bookOK used buyer mem w rfl
  obtain ⟨valid,rest⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp addresses r rmem)
  have idx : header z.index=some (claimOf r) := by simpa only [ri] using matched (of_decide_eq_true valid)
  have eq : z.claim=claimOf r := Option.some.inj (hw.symm.trans idx)
  have source : srcStart r+srcStep r*k = 2098+2304*(h/8) := by
    rw [eq,hu] at physical
    simpa only [value,claimOf,srcStart,srcStep,Nat.mul_add,Nat.mul_assoc,Nat.add_assoc] using physical
  have parentEq : Row314CommonRank.parent h=2098+2304*(h/8) := by unfold Row314CommonRank.parent; omega
  exact ⟨(srcStart r,srcStep r),of_decide_eq_true rest,k,parentEq.trans source.symm⟩

#print axioms source_candidates
end CollatzConjecture.Row314SignedThreeOrigins

namespace CollatzConjecture.Row314SignedThreeAllKeep
open ThreeHeightSixGateCertificates (Form Gate value)
open Row314BoardB16IssuerTest (apart miss)
open Row314FootRank (CompanionBook)
open Row314JointCheap (Known)
open Row314JointInterior (PathData)
open Row314FootInterior (Receipt)

/-- The 135 pre-selection states give 128 source rays at the genuine source residue. -/
def sources : List Form := [
  ⟨113202,131072⟩,
  ⟨158770,442368⟩,
  ⟨495154,884736⟩,
  ⟨14898,1048576⟩,
  ⟨200242,1327104⟩,
  ⟨347698,1327104⟩,
  ⟨1190962,1327104⟩,
  ⟨1232434,1327104⟩,
  ⟨1674802,3538944⟩,
  ⟨2075698,3981312⟩,
  ⟨3739186,3981312⟩,
  ⟨3550258,7077888⟩,
  ⟨748594,11943936⟩,
  ⟨4729906,11943936⟩,
  ⟨6393394,11943936⟩,
  ⟨7384114,11943936⟩,
  ⟨2960434,15925248⟩,
  ⟨13577266,15925248⟩,
  ⟨15346738,21233664⟩]

private def clear (g : Form) : Bool := sources.all (fun f => apart f g)

private theorem excludes {f : Form} (mem : f ∈ sources) {g : Form}
    (ok : clear g = true) (j : ℕ) :
    ¬Nat.ModEq g.slope (value f j) g.constant := by
  have apart := of_decide_eq_true (List.all_eq_true.mp ok f mem)
  intro hit
  have zero : Nat.ModEq (Nat.gcd f.slope g.slope) (f.slope*j) 0 :=
    Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_left (Nat.gcd_dvd_left _ _) _)
  have lhs : Nat.ModEq (Nat.gcd f.slope g.slope) (value f j) f.constant := by
    change Nat.ModEq _ (f.constant+f.slope*j) f.constant
    simpa only [Nat.add_zero] using zero.add_left f.constant
  exact apart (lhs.symm.trans (hit.of_dvd (Nat.gcd_dvd_right _ _)))

set_option maxRecDepth 90000
set_option maxHeartbeats 100000000

private theorem foot {gs : List Gate} (book : CompanionBook gs) :
    gs.all (fun g=>clear g.form)=true := by cases book <;> decide +kernel

private theorem cheap {gs : List Gate} (book : Known gs) :
    gs.all (fun g=>clear g.form)=true := by cases book <;> decide +kernel

private theorem interior {rs : List Receipt} (book : PathData rs) :
    rs.all (fun r=>clear r.gate.form)=true := by cases book <;> decide +kernel

private theorem lower_images :
    clear ⟨36658,82944⟩=true ∧ clear ⟨290098,497664⟩=true := by decide +kernel

/-- All nineteen larger physical source progressions are outside the original pointed Keep on every cofactor. -/
theorem no_keep {f : Form} (mp : f ∈ sources) (w : ℕ) :
    ¬Row314TwoFamilyIndependentPointed.Keep (value f w) := by
  rintro ((h | (low | vacant)) | image | image)
  · obtain ⟨gs,book,g,mem,addr⟩ := h
    exact excludes mp (List.all_eq_true.mp (foot book) g mem) w addr
  · rcases Row314LocalizedFootprints.lowDonors_subset low with own | inside
    · obtain ⟨gs,book,g,mem,addr⟩ := own
      exact excludes mp (List.all_eq_true.mp (cheap book) g mem) w addr
    · obtain ⟨rs,book,r,mem,addr⟩ := inside
      exact excludes mp (List.all_eq_true.mp (interior book) r mem) w addr
  · exact vacant
  · obtain ⟨t,h,_⟩ := image
    apply miss (List.all_eq_true.mp lower_images.1 f mp) w t
    change value f w = 82+288*(127+288*t) at h
    change value f w = 36658+82944*t
    omega
  · obtain ⟨t,h,_⟩ := image
    apply miss (List.all_eq_true.mp lower_images.2 f mp) w t
    change value f w = 82+288*(1007+1728*t) at h
    change value f w = 290098+497664*t
    omega

#print axioms no_keep
end CollatzConjecture.Row314SignedThreeAllKeep

namespace CollatzConjecture.Row314SignedThreeUnmarked

/-- A selected companion-five source of this buyer cannot satisfy the retained-source guard. -/
theorem no_discount (extra : ℕ → Prop) (buyer : ℕ × ℕ) (member : buyer ∈ Row314SignedThreeOrigins.buyers) (w : ℕ) :
    ¬Row314CostedPointed.Discounted Row314FootRank.high
      Row314TwoFamilyIndependentPointed.fee Row314TwoFamilyIndependentFootprints.Shield
      Row314TwoFamilyIndependentPointed.Keep extra (buyer.1+buyer.2*w) := by
  rintro ⟨_,h,_,residual,five,terminal,_⟩
  obtain ⟨p,mem,k,address⟩ := Row314SignedThreeOrigins.source_candidates buyer member five terminal
  rcases residual.1 with ⟨even,_⟩ | ⟨_,kept⟩
  · omega
  · change Row314TwoFamilyIndependentPointed.Keep (Row314CommonRank.parent h) at kept
    rw [address] at kept
    rcases p with ⟨a,d⟩
    simp only [Prod.fst,Prod.snd] at address kept
    have covered : Row314SignedThreeOrigins.sourceRays.all (fun p =>
        Row314SignedThreeAllKeep.sources.any (fun f => decide
          (f.constant+f.slope*(p.1/f.slope)=p.1 ∧ f.slope*(p.2/f.slope)=p.2)))=true := by decide +kernel
    obtain ⟨f,hf,hit⟩ := List.any_eq_true.mp (List.all_eq_true.mp covered (a,d) mem)
    obtain ⟨first,stride⟩ := of_decide_eq_true hit
    change f.constant+f.slope*(a/f.slope)=a at first
    change f.slope*(d/f.slope)=d at stride
    have here : ThreeHeightSixGateCertificates.value f (a/f.slope+(d/f.slope)*k)=a+d*k := by
      simp only [ThreeHeightSixGateCertificates.value, Nat.mul_add, ← Nat.mul_assoc, ← Nat.add_assoc, first, stride]
    rw [←here] at kept
    exact Row314SignedThreeAllKeep.no_keep hf _ kept

#print axioms no_discount
end CollatzConjecture.Row314SignedThreeUnmarked

namespace CollatzConjecture.Row314SignedSingleCarry
open Row314CommonRank (Below parent)
open Row314CriticalTransfer (Active Inv)
open Row314CriticalOriginal (old)
open Row314TwoFamilyIndependentFootprints (Shield)
open ThreeLowPairRank (Q)
open private Discounted from Collatz.Community.Ledger.Row314CrossedFloorBatchCriterion

/-- If the buyer cannot be discounted, a genuine active instance uses Shield. -/
theorem active_shield {b : ℕ} (active : Active old b) (unmarked : ¬Discounted b) : Shield b := by
  obtain ⟨h,address,_,cb,_,_⟩ := Row314CriticalOriginal.critical active
  have nd : ¬Discounted (parent h) := by rw [← address]; exact unmarked
  rw [address]
  rcases (cb.resolve_right nd).1.1 with ⟨_,on⟩ | ⟨five,_⟩
  · exact on
  · have one := (Row314CostedPointed.only_height_one cb).1
    change (82+288*h)%576=82 at one
    omega

/-- Original Below transports along an equality with a purchased representative. -/
theorem of_single {P : ℕ → Prop} (inv : Inv P) {b : ℕ} (pos : 0<b) (unit : b%9=1)
    (below : Below old P b) (unmarked : ¬Discounted b) (w : ℕ → ℕ)
    (forced : Shield b → ∃ j, b=w j)
    (carry : ∀ j, Below old P (w j) → Q P (w j)) : Q P b := by
  classical
  by_contra bad
  have ac : Active old b := ⟨⟨pos,unit⟩,P,inv,below,bad⟩
  obtain ⟨j,eq⟩ := forced (active_shield ac unmarked)
  rw [eq] at bad below
  exact bad (carry j below)
#print axioms active_shield
#print axioms of_single
end CollatzConjecture.Row314SignedSingleCarry

namespace CollatzConjecture.Row314Signed614Shield
open ThreeHeightSixGateCertificates (Form value)
open Row314GraphModularAvoid (Ray In disjoint disjoint_sound pull pull_sound)
open Row314TwoFamilyIndependentFootprints (CheapSix Shield)
set_option maxRecDepth 90000
set_option maxHeartbeats 120000000

private def row : Ray := (589066642,1207959552)
private def licence : Form := ⟨824087993266,463856467968⟩
private structure Entry where
  src : Form
  dst : Form
  reg : Ray
  deriving DecidableEq
private def entries : List Entry := [
  ⟨⟨5240242,3359232⟩,⟨3820136338,2448880128⟩,⟨179661,262144⟩⟩,
  ⟨⟨1152946,1119744⟩,⟨1120663954,1088391168⟩,⟨34303,65536⟩⟩,
  ⟨⟨13078450,10077696⟩,⟨9534189970,7346640384⟩,⟨1632,262144⟩⟩,
  ⟨⟨13184434,10077696⟩,⟨21625767442,16529940864⟩,⟨958813,1048576⟩⟩,
  ⟨⟨42892210,30233088⟩,⟨6753978904978,4760622968832⟩,⟨31152,32768⟩⟩,
  ⟨⟨2056114,1119744⟩,⟨15176431954,8264970432⟩,⟨1708939,2097152⟩⟩,
  ⟨⟨34187698,30233088⟩,⟨6230707858,5509980288⟩,⟨56134,1048576⟩⟩,
  ⟨⟨150115762,90699264⟩,⟨492454744210,297538935552⟩,⟨85619,524288⟩⟩]
private def actual : Entry := ⟨⟨42892210,30233088⟩,⟨6753978904978,4760622968832⟩,⟨31152,32768⟩⟩
private def parentRay (e : Entry) : Ray :=
  (value e.src e.reg.1,e.src.slope*e.reg.2)
private def regions := entries.map parentRay
private def special : Ray := (941864049586,990677827584)
private def covers (r : Ray) (f : Form) : Bool :=
  disjoint f.constant f.slope r || decide (r=special ∧ f=licence)
private def safe (f : Form) : Bool := regions.all fun r => covers r f

private theorem permits {r : Ray} (member : r∈regions) {z : ℕ} (on : In r z)
    (f : Form) (ok : safe f=true) (n : ℕ) (eq : z=value f n := by rfl) :
    r=special ∧ ∃ k, z=value licence k := by
  rcases Bool.or_eq_true_iff.mp (List.all_eq_true.mp ok r member) with away | eqs
  · rw [eq] at on
    exact (disjoint_sound away n on).elim
  obtain ⟨sr,sf⟩ := of_decide_eq_true eqs
  exact ⟨sr,n,by rw [←sf]; exact eq⟩

private theorem licensed {r : Ray} (member : r∈regions) {c : ℕ} (pay : CheapSix c)
    (on : In r c) : r=special ∧ ∃ k, c=value licence k := by
  rcases pay with donor | ⟨_,_,carry⟩ | image
  · obtain ⟨_,rs,reg,a,used,n,hit⟩ := donor
    have ok : rs.all (fun q => safe q.gate.form)=true := by cases reg <;> decide +kernel
    exact permits member on _ (List.all_eq_true.mp ok a used) n hit
  · obtain ⟨f,gs,reg,g,used,n,_,hit⟩ := carry
    have ok : gs.all (fun q => safe q.form)=true := by cases reg <;> decide +kernel
    exact permits member on _ (List.all_eq_true.mp ok g used) n hit
  · cases image with
    | ray0 n _ => exact permits member on ⟨123919282,63700992⟩ (by decide +kernel) n
    | ray1 n _ => exact permits member on ⟨146867122,75497472⟩ (by decide +kernel) n
    | ray2 n _ => exact permits member on ⟨363106738,339738624⟩ (by decide +kernel) n
    | ray3 n _ => exact permits member on ⟨610846642,362797056⟩ (by decide +kernel) n
    | ray4 n _ => exact permits member on ⟨1601921458,1207959552⟩ (by decide +kernel) n
    | ray5 n _ => exact permits member on ⟨2316852658,1811939328⟩ (by decide +kernel) n
    | ray6 n _ => exact permits member on ⟨3604323250,2717908992⟩ (by decide +kernel) n
    | ray7 n _ => exact permits member on ⟨3672876466,2717908992⟩ (by decide +kernel) n
    | ray8 n _ => exact permits member on ⟨4593941938,3623878656⟩ (by decide +kernel) n
    | ray9 n _ => exact permits member on ⟨6107508658,3057647616⟩ (by decide +kernel) n
    | ray10 n _ => exact permits member on ⟨6436764082,4831838208⟩ (by decide +kernel) n
    | ray11 n _ => exact permits member on ⟨7422300082,5804752896⟩ (by decide +kernel) n
    | ray12 n _ => exact permits member on ⟨10042519474,6879707136⟩ (by decide +kernel) n
    | ray13 n _ => exact permits member on ⟨14119604146,9663676416⟩ (by decide +kernel) n

private theorem no_direct {c : ℕ} (named : Row314RepriceLower.DirectImages c) : ¬In row c := by
  cases named with
  | ray0 n => exact disjoint_sound (r:=row) (a:=(⟨169400530,143327232⟩ : Form).constant) (d:=(⟨169400530,143327232⟩ : Form).slope) (by decide +kernel) n
  | ray1 n => exact disjoint_sound (r:=row) (a:=(⟨217176274,143327232⟩ : Form).constant) (d:=(⟨217176274,143327232⟩ : Form).slope) (by decide +kernel) n
  | ray2 n => exact disjoint_sound (r:=row) (a:=(⟨301156498,254803968⟩ : Form).constant) (d:=(⟨301156498,254803968⟩ : Form).slope) (by decide +kernel) n
  | ray3 n => exact disjoint_sound (r:=row) (a:=(⟨386091154,254803968⟩ : Form).constant) (d:=(⟨386091154,254803968⟩ : Form).slope) (by decide +kernel) n
  | ray4 n => exact disjoint_sound (r:=row) (a:=(⟨5086988434,4831838208⟩ : Form).constant) (d:=(⟨5086988434,4831838208⟩ : Form).slope) (by decide +kernel) n
  | ray5 n => exact disjoint_sound (r:=row) (a:=(⟨5144340754,2579890176⟩ : Form).constant) (d:=(⟨5144340754,2579890176⟩ : Form).slope) (by decide +kernel) n
  | ray6 n => exact disjoint_sound (r:=row) (a:=(⟨23149533394,11609505792⟩ : Form).constant) (d:=(⟨23149533394,11609505792⟩ : Form).slope) (by decide +kernel) n
  | ray7 n => exact disjoint_sound (r:=row) (a:=(⟨41154726034,20639121408⟩ : Form).constant) (d:=(⟨41154726034,20639121408⟩ : Form).slope) (by decide +kernel) n
  | ray8 n => exact disjoint_sound (r:=row) (a:=(⟨94931992018,77309411328⟩ : Form).constant) (d:=(⟨94931992018,77309411328⟩ : Form).slope) (by decide +kernel) n
  | ray9 n => exact disjoint_sound (r:=row) (a:=(⟨136744552594,77309411328⟩ : Form).constant) (d:=(⟨136744552594,77309411328⟩ : Form).slope) (by decide +kernel) n
  | ray10 n => exact disjoint_sound (r:=row) (a:=(⟨154156157074,77309411328⟩ : Form).constant) (d:=(⟨154156157074,77309411328⟩ : Form).slope) (by decide +kernel) n
  | ray11 n => exact disjoint_sound (r:=row) (a:=(⟨161728380370,154618822656⟩ : Form).constant) (d:=(⟨161728380370,154618822656⟩ : Form).slope) (by decide +kernel) n
  | ray12 n => exact disjoint_sound (r:=row) (a:=(⟨173067324562,97844723712⟩ : Form).constant) (d:=(⟨173067324562,97844723712⟩ : Form).slope) (by decide +kernel) n
  | ray13 n => exact disjoint_sound (r:=row) (a:=(⟨200822465746,173946175488⟩ : Form).constant) (d:=(⟨200822465746,173946175488⟩ : Form).slope) (by decide +kernel) n
  | ray14 n => exact disjoint_sound (r:=row) (a:=(⟨280554874066,173946175488⟩ : Form).constant) (d:=(⟨280554874066,173946175488⟩ : Form).slope) (by decide +kernel) n
  | ray15 n => exact disjoint_sound (r:=row) (a:=(⟨357017716882,309237645312⟩ : Form).constant) (d:=(⟨357017716882,309237645312⟩ : Form).slope) (by decide +kernel) n
  | ray16 n => exact disjoint_sound (r:=row) (a:=(⟨498764220562,309237645312⟩ : Form).constant) (d:=(⟨498764220562,309237645312⟩ : Form).slope) (by decide +kernel) n
  | ray17 n => exact disjoint_sound (r:=row) (a:=(⟨1112012375698,660451885056⟩ : Form).constant) (d:=(⟨1112012375698,660451885056⟩ : Form).slope) (by decide +kernel) n
  | ray18 n => exact disjoint_sound (r:=row) (a:=(⟨1387729143442,1174136684544⟩ : Form).constant) (d:=(⟨1387729143442,1174136684544⟩ : Form).slope) (by decide +kernel) n
  | ray19 n => exact disjoint_sound (r:=row) (a:=(⟨1451960903314,1391569403904⟩ : Form).constant) (d:=(⟨1451960903314,1391569403904⟩ : Form).slope) (by decide +kernel) n
  | ray20 n => exact disjoint_sound (r:=row) (a:=(⟨1471344879250,1391569403904⟩ : Form).constant) (d:=(⟨1471344879250,1391569403904⟩ : Form).slope) (by decide +kernel) n
  | ray21 n => exact disjoint_sound (r:=row) (a:=(⟨1625963701906,1391569403904⟩ : Form).constant) (d:=(⟨1625963701906,1391569403904⟩ : Form).slope) (by decide +kernel) n
  | ray22 n => exact disjoint_sound (r:=row) (a:=(⟨1761198548626,1391569403904⟩ : Form).constant) (d:=(⟨1761198548626,1391569403904⟩ : Form).slope) (by decide +kernel) n
  | ray23 n => exact disjoint_sound (r:=row) (a:=(⟨1779108038290,1174136684544⟩ : Form).constant) (d:=(⟨1779108038290,1174136684544⟩ : Form).slope) (by decide +kernel) n
  | ray24 n => exact disjoint_sound (r:=row) (a:=(⟨1779342873490,1391569403904⟩ : Form).constant) (d:=(⟨1779342873490,1391569403904⟩ : Form).slope) (by decide +kernel) n
  | ray25 n => exact disjoint_sound (r:=row) (a:=(⟨2089820169874,1391569403904⟩ : Form).constant) (d:=(⟨2089820169874,1391569403904⟩ : Form).slope) (by decide +kernel) n
  | ray26 n => exact disjoint_sound (r:=row) (a:=(⟨2225055016594,1391569403904⟩ : Form).constant) (d:=(⟨2225055016594,1391569403904⟩ : Form).slope) (by decide +kernel) n
  | ray27 n => exact disjoint_sound (r:=row) (a:=(⟨2379673839250,1391569403904⟩ : Form).constant) (d:=(⟨2379673839250,1391569403904⟩ : Form).slope) (by decide +kernel) n
  | ray28 n => exact disjoint_sound (r:=row) (a:=(⟨2399057815186,1391569403904⟩ : Form).constant) (d:=(⟨2399057815186,1391569403904⟩ : Form).slope) (by decide +kernel) n
  | ray29 n => exact disjoint_sound (r:=row) (a:=(⟨5004055690642,2972033482752⟩ : Form).constant) (d:=(⟨5004055690642,2972033482752⟩ : Form).slope) (by decide +kernel) n
  | ray30 n => exact disjoint_sound (r:=row) (a:=(⟨6005282197906,4696546738176⟩ : Form).constant) (d:=(⟨6005282197906,4696546738176⟩ : Form).slope) (by decide +kernel) n
  | ray31 n => exact disjoint_sound (r:=row) (a:=(⟨6244781145490,5283615080448⟩ : Form).constant) (d:=(⟨6244781145490,5283615080448⟩ : Form).slope) (by decide +kernel) n
  | ray32 n => exact disjoint_sound (r:=row) (a:=(⟨6728384849554,4174708211712⟩ : Form).constant) (d:=(⟨6728384849554,4174708211712⟩ : Form).slope) (by decide +kernel) n
  | ray33 n => exact disjoint_sound (r:=row) (a:=(⟨7346860140178,4174708211712⟩ : Form).constant) (d:=(⟨7346860140178,4174708211712⟩ : Form).slope) (by decide +kernel) n
  | ray34 n => exact disjoint_sound (r:=row) (a:=(⟨7482094986898,4174708211712⟩ : Form).constant) (d:=(⟨7482094986898,4174708211712⟩ : Form).slope) (by decide +kernel) n
  | ray35 n => exact disjoint_sound (r:=row) (a:=(⟨8005986172306,5283615080448⟩ : Form).constant) (d:=(⟨8005986172306,5283615080448⟩ : Form).slope) (by decide +kernel) n
  | ray36 n => exact disjoint_sound (r:=row) (a:=(⟨8100570277522,4174708211712⟩ : Form).constant) (d:=(⟨8100570277522,4174708211712⟩ : Form).slope) (by decide +kernel) n
  | ray37 n => exact disjoint_sound (r:=row) (a:=(⟨8896099005586,5283615080448⟩ : Form).constant) (d:=(⟨8896099005586,5283615080448⟩ : Form).slope) (by decide +kernel) n
  | ray38 n => exact disjoint_sound (r:=row) (a:=(⟨11101833147538,9393093476352⟩ : Form).constant) (d:=(⟨11101833147538,9393093476352⟩ : Form).slope) (by decide +kernel) n
  | ray39 n => exact disjoint_sound (r:=row) (a:=(⟨14232864306322,9393093476352⟩ : Form).constant) (d:=(⟨14232864306322,9393093476352⟩ : Form).slope) (by decide +kernel) n
  | ray40 n => exact disjoint_sound (r:=row) (a:=(⟨27023769890578,21134460321792⟩ : Form).constant) (d:=(⟨27023769890578,21134460321792⟩ : Form).slope) (by decide +kernel) n
  | ray41 n => exact disjoint_sound (r:=row) (a:=(⟨189640977565330,95105071448064⟩ : Form).constant) (d:=(⟨189640977565330,95105071448064⟩ : Form).slope) (by decide +kernel) n
  | ray42 n => exact disjoint_sound (r:=row) (a:=(⟨853384399043986,427972821516288⟩ : Form).constant) (d:=(⟨853384399043986,427972821516288⟩ : Form).slope) (by decide +kernel) n
  | ray43 n => exact disjoint_sound (r:=row) (a:=(⟨1517127820522642,760840571584512⟩ : Form).constant) (d:=(⟨1517127820522642,760840571584512⟩ : Form).slope) (by decide +kernel) n

private theorem no_inside {a c : ℕ} (inside : Row314ConditionalInterior.Transition a c) : ¬In row c := by
  obtain ⟨_,f,rs,reg,g,mem,n,_,eq⟩ := inside
  have ok : rs.all (fun x => disjoint x.gate.form.constant x.gate.form.slope row)=true := by
    cases reg <;> decide +kernel
  rw [eq]
  exact disjoint_sound (List.all_eq_true.mp ok g mem) n

private def allowed (f g : Form) : Bool :=
  disjoint g.constant g.slope row || entries.any fun e => decide (e.src=f ∧ e.dst=g)

private theorem pulls : entries.all (fun e => decide (e.reg.1<e.reg.2) &&
    pull e.dst.constant e.dst.slope row [e.reg])=true := by decide +kernel

private theorem in_carry {f g : Form} (allowedPair : allowed f g=true) (n : ℕ)
    (source : CheapSix (value f n)) (on : In row (value g n)) :
    ∃ j, value g n=18243856520055648658+159739999685311463424*j := by
  rcases Bool.or_eq_true_iff.mp allowedPair with away | found
  · exact (disjoint_sound away n on).elim
  obtain ⟨e,hm,eqs⟩ := List.any_eq_true.mp found
  obtain ⟨hs,hd⟩ := of_decide_eq_true eqs
  subst f; subst g
  obtain ⟨small,ok⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp pulls e hm)
  obtain ⟨x,hx,hn⟩ := pull_sound ok on
  have xe : x=e.reg := List.mem_singleton.mp hx
  rw [xe] at hn
  have nr : n%e.reg.2=e.reg.1 := hn.trans (Nat.mod_eq_of_lt (of_decide_eq_true small))
  have split : n=e.reg.1+e.reg.2*(n/e.reg.2) := by rw [←nr,Nat.mod_add_div]
  have sourceEq : value e.src n=(parentRay e).1+(parentRay e).2*(n/e.reg.2) := by
    calc
      _ = e.src.constant+e.src.slope*(e.reg.1+e.reg.2*(n/e.reg.2)) := congrArg (fun k => value e.src k) split
      _ = _ := by unfold parentRay value; ring
  have hsOn : In (parentRay e) (value e.src n) := by
    rw [sourceEq]
    unfold In
    simp
  have member : parentRay e ∈ regions := List.mem_map.mpr ⟨e,hm,rfl⟩
  obtain ⟨only,k,hk⟩ := licensed member source hsOn
  have uniq : entries.all (fun x => decide (parentRay x=special → x=actual))=true := by decide +kernel
  have eqActual : e=actual := (of_decide_eq_true (List.all_eq_true.mp uniq e hm)) only
  subst e
  obtain ⟨q,hq⟩ : ∃ q, n=31152+32768*q := ⟨n/32768,split⟩
  have onLic : In (824087993266,463856467968) (941864049586+990677827584*q) := by
    change 42892210+30233088*n=824087993266+463856467968*k at hk
    rw [hq] at hk
    change (941864049586+990677827584*q)%463856467968=824087993266%463856467968
    have balance : 941864049586+990677827584*q=824087993266+463856467968*k := by omega
    rw [balance]
    simp
  have lift : pull 941864049586 990677827584 (824087993266,463856467968) [(116,1024)]=true := by decide +kernel
  obtain ⟨r,mem,pos⟩ := pull_sound lift onLic
  have fixR : r=(116,1024) := List.mem_singleton.mp mem
  rw [fixR] at pos
  change q%1024=116%1024 at pos
  refine ⟨q/1024,?_⟩
  change 6753978904978+4760622968832*n=18243856520055648658+159739999685311463424*(q/1024)
  omega

private theorem licensed_edge {a c : ℕ} (cheap : CheapSix a) (edge : Row314CarrySix.Edge a c)
    (on : In row c) : ∃ j, c=18243856520055648658+159739999685311463424*j := by
  obtain ⟨f,gs,reg,g,mem,n,src,dst⟩ := edge
  have ok : gs.all (fun x => allowed f x.form)=true := by cases reg <;> decide +kernel
  rw [dst]
  exact in_carry (List.all_eq_true.mp ok g mem) n (src ▸ cheap) (dst ▸ on)

private theorem only {c : ℕ} (held : Shield c) (on : In row c) :
    ∃ j, c=18243856520055648658+159739999685311463424*j := by
  cases held with
  | seed _ route =>
    rcases route with start | ⟨a,cheap,edge⟩
    · exact (no_direct start on).elim
    · exact licensed_edge cheap edge on
  | next _ interior => exact (no_inside interior on).elim

/-- The single physical buyer progression allowed by Shield on signed row (6,14). -/
theorem support (t : ℕ) (held : Shield (589066642+1207959552*t)) :
    ∃ j, 589066642+1207959552*t=18243856520055648658+159739999685311463424*j :=
  only held (by unfold row In; simp)

theorem cofactor (t : ℕ) (held : Shield (589066642+1207959552*t)) :
    ∃ j, t=15103035933+132239526912*j := by
  obtain ⟨j,eqn⟩ := support t held
  exact ⟨j, by omega⟩

#print axioms support
#print axioms cofactor
end CollatzConjecture.Row314Signed614Shield

namespace CollatzConjecture.Row314Signed614Guard
open Row314CommonRank (Below parent)
open Row314CriticalTransfer (Active Inv)
open Row314CriticalOriginal (old)
open Row314TwoFamilyIndependentFootprints (Shield)
open ThreeLowPairRank (Q)
open private Discounted Extra from Collatz.Community.Ledger.Row314CrossedFloorBatchCriterion

def buyer (t : ℕ) : ℕ := 589066642 + 1207959552*t

theorem unmarked (t : ℕ) : ¬Discounted (buyer t) := by
  have eq : buyer t=3961234+18874368*(31+64*t) := by unfold buyer; omega
  rw [eq]
  exact Row314SignedThreeUnmarked.no_discount Extra (3961234,18874368) (by decide +kernel) _

theorem active (t : ℕ) (a : Active old (buyer t)) : ∃ j, t=15103035933+132239526912*j :=
  Row314Signed614Shield.cofactor t (Row314SignedSingleCarry.active_shield a (unmarked t))

theorem of_carry (t : ℕ) {P : ℕ → Prop} (inv : Inv P) (below : Below old P (buyer t))
    (carry : ∀ j, Below old P (18243856520055648658+159739999685311463424*j) → Q P (18243856520055648658+159739999685311463424*j)) : Q P (buyer t) :=
  Row314SignedSingleCarry.of_single inv (by unfold buyer; omega) (by unfold buyer; omega)
    below (unmarked t) (fun j => 18243856520055648658+159739999685311463424*j) (Row314Signed614Shield.support t) carry

#print axioms unmarked
#print axioms active
#print axioms of_carry
end CollatzConjecture.Row314Signed614Guard

namespace CollatzConjecture.Row314Signed79Shield
open ThreeHeightSixGateCertificates (Form value)
open Row314GraphModularAvoid (Ray In disjoint disjoint_sound pull pull_sound)
open Row314TwoFamilyIndependentFootprints (CheapSix Shield)
set_option maxRecDepth 90000
set_option maxHeartbeats 120000000

private def row : Ray := (47276434,75497472)
private def licence : Form := ⟨160138162,150994944⟩
private structure Entry where
  src : Form
  dst : Form
  reg : Ray
  deriving DecidableEq
private def entries : List Entry := [
  ⟨⟨5240242,3359232⟩,⟨3820136338,2448880128⟩,⟨5637,16384⟩⟩,
  ⟨⟨1152946,1119744⟩,⟨1120663954,1088391168⟩,⟨3197,4096⟩⟩,
  ⟨⟨13078450,10077696⟩,⟨9534189970,7346640384⟩,⟨9160,16384⟩⟩,
  ⟨⟨13184434,10077696⟩,⟨21625767442,16529940864⟩,⟨37373,65536⟩⟩,
  ⟨⟨42892210,30233088⟩,⟨6753978904978,4760622968832⟩,⟨1101,2048⟩⟩,
  ⟨⟨2056114,1119744⟩,⟨15176431954,8264970432⟩,⟨128203,131072⟩⟩,
  ⟨⟨34187698,30233088⟩,⟨6230707858,5509980288⟩,⟨44326,65536⟩⟩,
  ⟨⟨150115762,90699264⟩,⟨492454744210,297538935552⟩,⟨30787,32768⟩⟩,
  ⟨⟨286747570,272097792⟩,⟨27527766418,26121388032⟩,⟨204,512⟩⟩]
private def actual : Entry := ⟨⟨286747570,272097792⟩,⟨27527766418,26121388032⟩,⟨204,512⟩⟩
private def parentRay (e : Entry) : Ray :=
  (value e.src e.reg.1,e.src.slope*e.reg.2)
private def regions := entries.map parentRay
private def special : Ray := (55794697138,139314069504)
private def covers (r : Ray) (f : Form) : Bool :=
  disjoint f.constant f.slope r || decide (r=special ∧ f=licence)
private def safe (f : Form) : Bool := regions.all fun r => covers r f

private theorem permits {r : Ray} (member : r∈regions) {z : ℕ} (on : In r z)
    (f : Form) (ok : safe f=true) (n : ℕ) (eq : z=value f n := by rfl) :
    r=special ∧ ∃ k, z=value licence k := by
  rcases Bool.or_eq_true_iff.mp (List.all_eq_true.mp ok r member) with away | eqs
  · rw [eq] at on
    exact (disjoint_sound away n on).elim
  obtain ⟨sr,sf⟩ := of_decide_eq_true eqs
  exact ⟨sr,n,by rw [←sf]; exact eq⟩

private theorem licensed {r : Ray} (member : r∈regions) {c : ℕ} (pay : CheapSix c)
    (on : In r c) : r=special ∧ ∃ k, c=value licence k := by
  rcases pay with donor | ⟨_,_,carry⟩ | image
  · obtain ⟨_,rs,reg,a,used,n,hit⟩ := donor
    have ok : rs.all (fun q => safe q.gate.form)=true := by cases reg <;> decide +kernel
    exact permits member on _ (List.all_eq_true.mp ok a used) n hit
  · obtain ⟨f,gs,reg,g,used,n,_,hit⟩ := carry
    have ok : gs.all (fun q => safe q.form)=true := by cases reg <;> decide +kernel
    exact permits member on _ (List.all_eq_true.mp ok g used) n hit
  · cases image with
    | ray0 n _ => exact permits member on ⟨123919282,63700992⟩ (by decide +kernel) n
    | ray1 n _ => exact permits member on ⟨146867122,75497472⟩ (by decide +kernel) n
    | ray2 n _ => exact permits member on ⟨363106738,339738624⟩ (by decide +kernel) n
    | ray3 n _ => exact permits member on ⟨610846642,362797056⟩ (by decide +kernel) n
    | ray4 n _ => exact permits member on ⟨1601921458,1207959552⟩ (by decide +kernel) n
    | ray5 n _ => exact permits member on ⟨2316852658,1811939328⟩ (by decide +kernel) n
    | ray6 n _ => exact permits member on ⟨3604323250,2717908992⟩ (by decide +kernel) n
    | ray7 n _ => exact permits member on ⟨3672876466,2717908992⟩ (by decide +kernel) n
    | ray8 n _ => exact permits member on ⟨4593941938,3623878656⟩ (by decide +kernel) n
    | ray9 n _ => exact permits member on ⟨6107508658,3057647616⟩ (by decide +kernel) n
    | ray10 n _ => exact permits member on ⟨6436764082,4831838208⟩ (by decide +kernel) n
    | ray11 n _ => exact permits member on ⟨7422300082,5804752896⟩ (by decide +kernel) n
    | ray12 n _ => exact permits member on ⟨10042519474,6879707136⟩ (by decide +kernel) n
    | ray13 n _ => exact permits member on ⟨14119604146,9663676416⟩ (by decide +kernel) n

private theorem no_direct {c : ℕ} (named : Row314RepriceLower.DirectImages c) : ¬In row c := by
  cases named with
  | ray0 n => exact disjoint_sound (r:=row) (a:=(⟨169400530,143327232⟩ : Form).constant) (d:=(⟨169400530,143327232⟩ : Form).slope) (by decide +kernel) n
  | ray1 n => exact disjoint_sound (r:=row) (a:=(⟨217176274,143327232⟩ : Form).constant) (d:=(⟨217176274,143327232⟩ : Form).slope) (by decide +kernel) n
  | ray2 n => exact disjoint_sound (r:=row) (a:=(⟨301156498,254803968⟩ : Form).constant) (d:=(⟨301156498,254803968⟩ : Form).slope) (by decide +kernel) n
  | ray3 n => exact disjoint_sound (r:=row) (a:=(⟨386091154,254803968⟩ : Form).constant) (d:=(⟨386091154,254803968⟩ : Form).slope) (by decide +kernel) n
  | ray4 n => exact disjoint_sound (r:=row) (a:=(⟨5086988434,4831838208⟩ : Form).constant) (d:=(⟨5086988434,4831838208⟩ : Form).slope) (by decide +kernel) n
  | ray5 n => exact disjoint_sound (r:=row) (a:=(⟨5144340754,2579890176⟩ : Form).constant) (d:=(⟨5144340754,2579890176⟩ : Form).slope) (by decide +kernel) n
  | ray6 n => exact disjoint_sound (r:=row) (a:=(⟨23149533394,11609505792⟩ : Form).constant) (d:=(⟨23149533394,11609505792⟩ : Form).slope) (by decide +kernel) n
  | ray7 n => exact disjoint_sound (r:=row) (a:=(⟨41154726034,20639121408⟩ : Form).constant) (d:=(⟨41154726034,20639121408⟩ : Form).slope) (by decide +kernel) n
  | ray8 n => exact disjoint_sound (r:=row) (a:=(⟨94931992018,77309411328⟩ : Form).constant) (d:=(⟨94931992018,77309411328⟩ : Form).slope) (by decide +kernel) n
  | ray9 n => exact disjoint_sound (r:=row) (a:=(⟨136744552594,77309411328⟩ : Form).constant) (d:=(⟨136744552594,77309411328⟩ : Form).slope) (by decide +kernel) n
  | ray10 n => exact disjoint_sound (r:=row) (a:=(⟨154156157074,77309411328⟩ : Form).constant) (d:=(⟨154156157074,77309411328⟩ : Form).slope) (by decide +kernel) n
  | ray11 n => exact disjoint_sound (r:=row) (a:=(⟨161728380370,154618822656⟩ : Form).constant) (d:=(⟨161728380370,154618822656⟩ : Form).slope) (by decide +kernel) n
  | ray12 n => exact disjoint_sound (r:=row) (a:=(⟨173067324562,97844723712⟩ : Form).constant) (d:=(⟨173067324562,97844723712⟩ : Form).slope) (by decide +kernel) n
  | ray13 n => exact disjoint_sound (r:=row) (a:=(⟨200822465746,173946175488⟩ : Form).constant) (d:=(⟨200822465746,173946175488⟩ : Form).slope) (by decide +kernel) n
  | ray14 n => exact disjoint_sound (r:=row) (a:=(⟨280554874066,173946175488⟩ : Form).constant) (d:=(⟨280554874066,173946175488⟩ : Form).slope) (by decide +kernel) n
  | ray15 n => exact disjoint_sound (r:=row) (a:=(⟨357017716882,309237645312⟩ : Form).constant) (d:=(⟨357017716882,309237645312⟩ : Form).slope) (by decide +kernel) n
  | ray16 n => exact disjoint_sound (r:=row) (a:=(⟨498764220562,309237645312⟩ : Form).constant) (d:=(⟨498764220562,309237645312⟩ : Form).slope) (by decide +kernel) n
  | ray17 n => exact disjoint_sound (r:=row) (a:=(⟨1112012375698,660451885056⟩ : Form).constant) (d:=(⟨1112012375698,660451885056⟩ : Form).slope) (by decide +kernel) n
  | ray18 n => exact disjoint_sound (r:=row) (a:=(⟨1387729143442,1174136684544⟩ : Form).constant) (d:=(⟨1387729143442,1174136684544⟩ : Form).slope) (by decide +kernel) n
  | ray19 n => exact disjoint_sound (r:=row) (a:=(⟨1451960903314,1391569403904⟩ : Form).constant) (d:=(⟨1451960903314,1391569403904⟩ : Form).slope) (by decide +kernel) n
  | ray20 n => exact disjoint_sound (r:=row) (a:=(⟨1471344879250,1391569403904⟩ : Form).constant) (d:=(⟨1471344879250,1391569403904⟩ : Form).slope) (by decide +kernel) n
  | ray21 n => exact disjoint_sound (r:=row) (a:=(⟨1625963701906,1391569403904⟩ : Form).constant) (d:=(⟨1625963701906,1391569403904⟩ : Form).slope) (by decide +kernel) n
  | ray22 n => exact disjoint_sound (r:=row) (a:=(⟨1761198548626,1391569403904⟩ : Form).constant) (d:=(⟨1761198548626,1391569403904⟩ : Form).slope) (by decide +kernel) n
  | ray23 n => exact disjoint_sound (r:=row) (a:=(⟨1779108038290,1174136684544⟩ : Form).constant) (d:=(⟨1779108038290,1174136684544⟩ : Form).slope) (by decide +kernel) n
  | ray24 n => exact disjoint_sound (r:=row) (a:=(⟨1779342873490,1391569403904⟩ : Form).constant) (d:=(⟨1779342873490,1391569403904⟩ : Form).slope) (by decide +kernel) n
  | ray25 n => exact disjoint_sound (r:=row) (a:=(⟨2089820169874,1391569403904⟩ : Form).constant) (d:=(⟨2089820169874,1391569403904⟩ : Form).slope) (by decide +kernel) n
  | ray26 n => exact disjoint_sound (r:=row) (a:=(⟨2225055016594,1391569403904⟩ : Form).constant) (d:=(⟨2225055016594,1391569403904⟩ : Form).slope) (by decide +kernel) n
  | ray27 n => exact disjoint_sound (r:=row) (a:=(⟨2379673839250,1391569403904⟩ : Form).constant) (d:=(⟨2379673839250,1391569403904⟩ : Form).slope) (by decide +kernel) n
  | ray28 n => exact disjoint_sound (r:=row) (a:=(⟨2399057815186,1391569403904⟩ : Form).constant) (d:=(⟨2399057815186,1391569403904⟩ : Form).slope) (by decide +kernel) n
  | ray29 n => exact disjoint_sound (r:=row) (a:=(⟨5004055690642,2972033482752⟩ : Form).constant) (d:=(⟨5004055690642,2972033482752⟩ : Form).slope) (by decide +kernel) n
  | ray30 n => exact disjoint_sound (r:=row) (a:=(⟨6005282197906,4696546738176⟩ : Form).constant) (d:=(⟨6005282197906,4696546738176⟩ : Form).slope) (by decide +kernel) n
  | ray31 n => exact disjoint_sound (r:=row) (a:=(⟨6244781145490,5283615080448⟩ : Form).constant) (d:=(⟨6244781145490,5283615080448⟩ : Form).slope) (by decide +kernel) n
  | ray32 n => exact disjoint_sound (r:=row) (a:=(⟨6728384849554,4174708211712⟩ : Form).constant) (d:=(⟨6728384849554,4174708211712⟩ : Form).slope) (by decide +kernel) n
  | ray33 n => exact disjoint_sound (r:=row) (a:=(⟨7346860140178,4174708211712⟩ : Form).constant) (d:=(⟨7346860140178,4174708211712⟩ : Form).slope) (by decide +kernel) n
  | ray34 n => exact disjoint_sound (r:=row) (a:=(⟨7482094986898,4174708211712⟩ : Form).constant) (d:=(⟨7482094986898,4174708211712⟩ : Form).slope) (by decide +kernel) n
  | ray35 n => exact disjoint_sound (r:=row) (a:=(⟨8005986172306,5283615080448⟩ : Form).constant) (d:=(⟨8005986172306,5283615080448⟩ : Form).slope) (by decide +kernel) n
  | ray36 n => exact disjoint_sound (r:=row) (a:=(⟨8100570277522,4174708211712⟩ : Form).constant) (d:=(⟨8100570277522,4174708211712⟩ : Form).slope) (by decide +kernel) n
  | ray37 n => exact disjoint_sound (r:=row) (a:=(⟨8896099005586,5283615080448⟩ : Form).constant) (d:=(⟨8896099005586,5283615080448⟩ : Form).slope) (by decide +kernel) n
  | ray38 n => exact disjoint_sound (r:=row) (a:=(⟨11101833147538,9393093476352⟩ : Form).constant) (d:=(⟨11101833147538,9393093476352⟩ : Form).slope) (by decide +kernel) n
  | ray39 n => exact disjoint_sound (r:=row) (a:=(⟨14232864306322,9393093476352⟩ : Form).constant) (d:=(⟨14232864306322,9393093476352⟩ : Form).slope) (by decide +kernel) n
  | ray40 n => exact disjoint_sound (r:=row) (a:=(⟨27023769890578,21134460321792⟩ : Form).constant) (d:=(⟨27023769890578,21134460321792⟩ : Form).slope) (by decide +kernel) n
  | ray41 n => exact disjoint_sound (r:=row) (a:=(⟨189640977565330,95105071448064⟩ : Form).constant) (d:=(⟨189640977565330,95105071448064⟩ : Form).slope) (by decide +kernel) n
  | ray42 n => exact disjoint_sound (r:=row) (a:=(⟨853384399043986,427972821516288⟩ : Form).constant) (d:=(⟨853384399043986,427972821516288⟩ : Form).slope) (by decide +kernel) n
  | ray43 n => exact disjoint_sound (r:=row) (a:=(⟨1517127820522642,760840571584512⟩ : Form).constant) (d:=(⟨1517127820522642,760840571584512⟩ : Form).slope) (by decide +kernel) n

private theorem no_inside {a c : ℕ} (inside : Row314ConditionalInterior.Transition a c) : ¬In row c := by
  obtain ⟨_,f,rs,reg,g,mem,n,_,eq⟩ := inside
  have ok : rs.all (fun x => disjoint x.gate.form.constant x.gate.form.slope row)=true := by
    cases reg <;> decide +kernel
  rw [eq]
  exact disjoint_sound (List.all_eq_true.mp ok g mem) n

private def allowed (f g : Form) : Bool :=
  disjoint g.constant g.slope row || entries.any fun e => decide (e.src=f ∧ e.dst=g)

private theorem pulls : entries.all (fun e => decide (e.reg.1<e.reg.2) &&
    pull e.dst.constant e.dst.slope row [e.reg])=true := by decide +kernel

private theorem in_carry {f g : Form} (allowedPair : allowed f g=true) (n : ℕ)
    (source : CheapSix (value f n)) (on : In row (value g n)) :
    ∃ j, value g n=580444769837458+855945643032576*j := by
  rcases Bool.or_eq_true_iff.mp allowedPair with away | found
  · exact (disjoint_sound away n on).elim
  obtain ⟨e,hm,eqs⟩ := List.any_eq_true.mp found
  obtain ⟨hs,hd⟩ := of_decide_eq_true eqs
  subst f; subst g
  obtain ⟨small,ok⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp pulls e hm)
  obtain ⟨x,hx,hn⟩ := pull_sound ok on
  have xe : x=e.reg := List.mem_singleton.mp hx
  rw [xe] at hn
  have nr : n%e.reg.2=e.reg.1 := hn.trans (Nat.mod_eq_of_lt (of_decide_eq_true small))
  have split : n=e.reg.1+e.reg.2*(n/e.reg.2) := by rw [←nr,Nat.mod_add_div]
  have sourceEq : value e.src n=(parentRay e).1+(parentRay e).2*(n/e.reg.2) := by
    calc
      _ = e.src.constant+e.src.slope*(e.reg.1+e.reg.2*(n/e.reg.2)) := congrArg (fun k => value e.src k) split
      _ = _ := by unfold parentRay value; ring
  have hsOn : In (parentRay e) (value e.src n) := by
    rw [sourceEq]
    unfold In
    simp
  have member : parentRay e ∈ regions := List.mem_map.mpr ⟨e,hm,rfl⟩
  obtain ⟨only,k,hk⟩ := licensed member source hsOn
  have uniq : entries.all (fun x => decide (parentRay x=special → x=actual))=true := by decide +kernel
  have eqActual : e=actual := (of_decide_eq_true (List.all_eq_true.mp uniq e hm)) only
  subst e
  obtain ⟨q,hq⟩ : ∃ q, n=204+512*q := ⟨n/512,split⟩
  have onLic : In (160138162,150994944) (55794697138+139314069504*q) := by
    change 286747570+272097792*n=160138162+150994944*k at hk
    rw [hq] at hk
    change (55794697138+139314069504*q)%150994944=160138162%150994944
    have balance : 55794697138+139314069504*q=160138162+150994944*k := by omega
    rw [balance]
    simp
  have lift : pull 55794697138 139314069504 (160138162,150994944) [(43,64)]=true := by decide +kernel
  obtain ⟨r,mem,pos⟩ := pull_sound lift onLic
  have fixR : r=(43,64) := List.mem_singleton.mp mem
  rw [fixR] at pos
  change q%64=43%64 at pos
  refine ⟨q/64,?_⟩
  change 27527766418+26121388032*n=580444769837458+855945643032576*(q/64)
  omega

private theorem licensed_edge {a c : ℕ} (cheap : CheapSix a) (edge : Row314CarrySix.Edge a c)
    (on : In row c) : ∃ j, c=580444769837458+855945643032576*j := by
  obtain ⟨f,gs,reg,g,mem,n,src,dst⟩ := edge
  have ok : gs.all (fun x => allowed f x.form)=true := by cases reg <;> decide +kernel
  rw [dst]
  exact in_carry (List.all_eq_true.mp ok g mem) n (src ▸ cheap) (dst ▸ on)

private theorem only {c : ℕ} (held : Shield c) (on : In row c) :
    ∃ j, c=580444769837458+855945643032576*j := by
  cases held with
  | seed _ route =>
    rcases route with start | ⟨a,cheap,edge⟩
    · exact (no_direct start on).elim
    · exact licensed_edge cheap edge on
  | next _ interior => exact (no_inside interior on).elim

/-- The single physical buyer progression allowed by Shield on signed row (7,9). -/
theorem support (t : ℕ) (held : Shield (47276434+75497472*t)) :
    ∃ j, 47276434+75497472*t=580444769837458+855945643032576*j :=
  only held (by unfold row In; simp)

theorem cofactor (t : ℕ) (held : Shield (47276434+75497472*t)) :
    ∃ j, t=7688267+11337408*j := by
  obtain ⟨j,eqn⟩ := support t held
  exact ⟨j, by omega⟩

#print axioms support
#print axioms cofactor
end CollatzConjecture.Row314Signed79Shield

namespace CollatzConjecture.Row314Signed79Guard
open Row314CommonRank (Below parent)
open Row314CriticalTransfer (Active Inv)
open Row314CriticalOriginal (old)
open Row314TwoFamilyIndependentFootprints (Shield)
open ThreeLowPairRank (Q)
open private Discounted Extra from Collatz.Community.Ledger.Row314CrossedFloorBatchCriterion

def buyer (t : ℕ) : ℕ := 47276434 + 75497472*t

theorem unmarked (t : ℕ) : ¬Discounted (buyer t) := by
  have eq : buyer t=9527698+18874368*(2+4*t) := by unfold buyer; omega
  rw [eq]
  exact Row314SignedThreeUnmarked.no_discount Extra (9527698,18874368) (by decide +kernel) _

theorem active (t : ℕ) (a : Active old (buyer t)) : ∃ j, t=7688267+11337408*j :=
  Row314Signed79Shield.cofactor t (Row314SignedSingleCarry.active_shield a (unmarked t))

theorem of_carry (t : ℕ) {P : ℕ → Prop} (inv : Inv P) (below : Below old P (buyer t))
    (carry : ∀ j, Below old P (580444769837458+855945643032576*j) → Q P (580444769837458+855945643032576*j)) : Q P (buyer t) :=
  Row314SignedSingleCarry.of_single inv (by unfold buyer; omega) (by unfold buyer; omega)
    below (unmarked t) (fun j => 580444769837458+855945643032576*j) (Row314Signed79Shield.support t) carry

#print axioms unmarked
#print axioms active
#print axioms of_carry
end CollatzConjecture.Row314Signed79Guard

namespace CollatzConjecture.Row314Signed613Shield
open ThreeHeightSixGateCertificates (Form value)
open Row314GraphModularAvoid (Ray In disjoint disjoint_sound pull pull_sound)
open Row314TwoFamilyIndependentFootprints (CheapSix Shield)
set_option maxRecDepth 90000
set_option maxHeartbeats 120000000

private def row : Ray := (287076754,603979776)
private def licence : Form := ⟨2100033018802,1391569403904⟩
private structure Entry where
  src : Form
  dst : Form
  reg : Ray
  deriving DecidableEq
private def entries : List Entry := [
  ⟨⟨5240242,3359232⟩,⟨3820136338,2448880128⟩,⟨114125,131072⟩⟩,
  ⟨⟨1152946,1119744⟩,⟨1120663954,1088391168⟩,⟨17919,32768⟩⟩,
  ⟨⟨13078450,10077696⟩,⟨9534189970,7346640384⟩,⟨67168,131072⟩⟩,
  ⟨⟨13184434,10077696⟩,⟨21625767442,16529940864⟩,⟨172381,524288⟩⟩,
  ⟨⟨42892210,30233088⟩,⟨6753978904978,4760622968832⟩,⟨6576,16384⟩⟩,
  ⟨⟨2056114,1119744⟩,⟨15176431954,8264970432⟩,⟨136075,1048576⟩⟩,
  ⟨⟨34187698,30233088⟩,⟨6230707858,5509980288⟩,⟨318278,524288⟩⟩,
  ⟨⟨150115762,90699264⟩,⟨492454744210,297538935552⟩,⟨216691,262144⟩⟩]
private def actual : Entry := ⟨⟨42892210,30233088⟩,⟨6753978904978,4760622968832⟩,⟨6576,16384⟩⟩
private def parentRay (e : Entry) : Ray :=
  (value e.src e.reg.1,e.src.slope*e.reg.2)
private def regions := entries.map parentRay
private def special : Ray := (198855678898,495338913792)
private def covers (r : Ray) (f : Form) : Bool :=
  disjoint f.constant f.slope r || decide (r=special ∧ f=licence)
private def safe (f : Form) : Bool := regions.all fun r => covers r f

private theorem permits {r : Ray} (member : r∈regions) {z : ℕ} (on : In r z)
    (f : Form) (ok : safe f=true) (n : ℕ) (eq : z=value f n := by rfl) :
    r=special ∧ ∃ k, z=value licence k := by
  rcases Bool.or_eq_true_iff.mp (List.all_eq_true.mp ok r member) with away | eqs
  · rw [eq] at on
    exact (disjoint_sound away n on).elim
  obtain ⟨sr,sf⟩ := of_decide_eq_true eqs
  exact ⟨sr,n,by rw [←sf]; exact eq⟩

private theorem licensed {r : Ray} (member : r∈regions) {c : ℕ} (pay : CheapSix c)
    (on : In r c) : r=special ∧ ∃ k, c=value licence k := by
  rcases pay with donor | ⟨_,_,carry⟩ | image
  · obtain ⟨_,rs,reg,a,used,n,hit⟩ := donor
    have ok : rs.all (fun q => safe q.gate.form)=true := by cases reg <;> decide +kernel
    exact permits member on _ (List.all_eq_true.mp ok a used) n hit
  · obtain ⟨f,gs,reg,g,used,n,_,hit⟩ := carry
    have ok : gs.all (fun q => safe q.form)=true := by cases reg <;> decide +kernel
    exact permits member on _ (List.all_eq_true.mp ok g used) n hit
  · cases image with
    | ray0 n _ => exact permits member on ⟨123919282,63700992⟩ (by decide +kernel) n
    | ray1 n _ => exact permits member on ⟨146867122,75497472⟩ (by decide +kernel) n
    | ray2 n _ => exact permits member on ⟨363106738,339738624⟩ (by decide +kernel) n
    | ray3 n _ => exact permits member on ⟨610846642,362797056⟩ (by decide +kernel) n
    | ray4 n _ => exact permits member on ⟨1601921458,1207959552⟩ (by decide +kernel) n
    | ray5 n _ => exact permits member on ⟨2316852658,1811939328⟩ (by decide +kernel) n
    | ray6 n _ => exact permits member on ⟨3604323250,2717908992⟩ (by decide +kernel) n
    | ray7 n _ => exact permits member on ⟨3672876466,2717908992⟩ (by decide +kernel) n
    | ray8 n _ => exact permits member on ⟨4593941938,3623878656⟩ (by decide +kernel) n
    | ray9 n _ => exact permits member on ⟨6107508658,3057647616⟩ (by decide +kernel) n
    | ray10 n _ => exact permits member on ⟨6436764082,4831838208⟩ (by decide +kernel) n
    | ray11 n _ => exact permits member on ⟨7422300082,5804752896⟩ (by decide +kernel) n
    | ray12 n _ => exact permits member on ⟨10042519474,6879707136⟩ (by decide +kernel) n
    | ray13 n _ => exact permits member on ⟨14119604146,9663676416⟩ (by decide +kernel) n

private theorem no_direct {c : ℕ} (named : Row314RepriceLower.DirectImages c) : ¬In row c := by
  cases named with
  | ray0 n => exact disjoint_sound (r:=row) (a:=(⟨169400530,143327232⟩ : Form).constant) (d:=(⟨169400530,143327232⟩ : Form).slope) (by decide +kernel) n
  | ray1 n => exact disjoint_sound (r:=row) (a:=(⟨217176274,143327232⟩ : Form).constant) (d:=(⟨217176274,143327232⟩ : Form).slope) (by decide +kernel) n
  | ray2 n => exact disjoint_sound (r:=row) (a:=(⟨301156498,254803968⟩ : Form).constant) (d:=(⟨301156498,254803968⟩ : Form).slope) (by decide +kernel) n
  | ray3 n => exact disjoint_sound (r:=row) (a:=(⟨386091154,254803968⟩ : Form).constant) (d:=(⟨386091154,254803968⟩ : Form).slope) (by decide +kernel) n
  | ray4 n => exact disjoint_sound (r:=row) (a:=(⟨5086988434,4831838208⟩ : Form).constant) (d:=(⟨5086988434,4831838208⟩ : Form).slope) (by decide +kernel) n
  | ray5 n => exact disjoint_sound (r:=row) (a:=(⟨5144340754,2579890176⟩ : Form).constant) (d:=(⟨5144340754,2579890176⟩ : Form).slope) (by decide +kernel) n
  | ray6 n => exact disjoint_sound (r:=row) (a:=(⟨23149533394,11609505792⟩ : Form).constant) (d:=(⟨23149533394,11609505792⟩ : Form).slope) (by decide +kernel) n
  | ray7 n => exact disjoint_sound (r:=row) (a:=(⟨41154726034,20639121408⟩ : Form).constant) (d:=(⟨41154726034,20639121408⟩ : Form).slope) (by decide +kernel) n
  | ray8 n => exact disjoint_sound (r:=row) (a:=(⟨94931992018,77309411328⟩ : Form).constant) (d:=(⟨94931992018,77309411328⟩ : Form).slope) (by decide +kernel) n
  | ray9 n => exact disjoint_sound (r:=row) (a:=(⟨136744552594,77309411328⟩ : Form).constant) (d:=(⟨136744552594,77309411328⟩ : Form).slope) (by decide +kernel) n
  | ray10 n => exact disjoint_sound (r:=row) (a:=(⟨154156157074,77309411328⟩ : Form).constant) (d:=(⟨154156157074,77309411328⟩ : Form).slope) (by decide +kernel) n
  | ray11 n => exact disjoint_sound (r:=row) (a:=(⟨161728380370,154618822656⟩ : Form).constant) (d:=(⟨161728380370,154618822656⟩ : Form).slope) (by decide +kernel) n
  | ray12 n => exact disjoint_sound (r:=row) (a:=(⟨173067324562,97844723712⟩ : Form).constant) (d:=(⟨173067324562,97844723712⟩ : Form).slope) (by decide +kernel) n
  | ray13 n => exact disjoint_sound (r:=row) (a:=(⟨200822465746,173946175488⟩ : Form).constant) (d:=(⟨200822465746,173946175488⟩ : Form).slope) (by decide +kernel) n
  | ray14 n => exact disjoint_sound (r:=row) (a:=(⟨280554874066,173946175488⟩ : Form).constant) (d:=(⟨280554874066,173946175488⟩ : Form).slope) (by decide +kernel) n
  | ray15 n => exact disjoint_sound (r:=row) (a:=(⟨357017716882,309237645312⟩ : Form).constant) (d:=(⟨357017716882,309237645312⟩ : Form).slope) (by decide +kernel) n
  | ray16 n => exact disjoint_sound (r:=row) (a:=(⟨498764220562,309237645312⟩ : Form).constant) (d:=(⟨498764220562,309237645312⟩ : Form).slope) (by decide +kernel) n
  | ray17 n => exact disjoint_sound (r:=row) (a:=(⟨1112012375698,660451885056⟩ : Form).constant) (d:=(⟨1112012375698,660451885056⟩ : Form).slope) (by decide +kernel) n
  | ray18 n => exact disjoint_sound (r:=row) (a:=(⟨1387729143442,1174136684544⟩ : Form).constant) (d:=(⟨1387729143442,1174136684544⟩ : Form).slope) (by decide +kernel) n
  | ray19 n => exact disjoint_sound (r:=row) (a:=(⟨1451960903314,1391569403904⟩ : Form).constant) (d:=(⟨1451960903314,1391569403904⟩ : Form).slope) (by decide +kernel) n
  | ray20 n => exact disjoint_sound (r:=row) (a:=(⟨1471344879250,1391569403904⟩ : Form).constant) (d:=(⟨1471344879250,1391569403904⟩ : Form).slope) (by decide +kernel) n
  | ray21 n => exact disjoint_sound (r:=row) (a:=(⟨1625963701906,1391569403904⟩ : Form).constant) (d:=(⟨1625963701906,1391569403904⟩ : Form).slope) (by decide +kernel) n
  | ray22 n => exact disjoint_sound (r:=row) (a:=(⟨1761198548626,1391569403904⟩ : Form).constant) (d:=(⟨1761198548626,1391569403904⟩ : Form).slope) (by decide +kernel) n
  | ray23 n => exact disjoint_sound (r:=row) (a:=(⟨1779108038290,1174136684544⟩ : Form).constant) (d:=(⟨1779108038290,1174136684544⟩ : Form).slope) (by decide +kernel) n
  | ray24 n => exact disjoint_sound (r:=row) (a:=(⟨1779342873490,1391569403904⟩ : Form).constant) (d:=(⟨1779342873490,1391569403904⟩ : Form).slope) (by decide +kernel) n
  | ray25 n => exact disjoint_sound (r:=row) (a:=(⟨2089820169874,1391569403904⟩ : Form).constant) (d:=(⟨2089820169874,1391569403904⟩ : Form).slope) (by decide +kernel) n
  | ray26 n => exact disjoint_sound (r:=row) (a:=(⟨2225055016594,1391569403904⟩ : Form).constant) (d:=(⟨2225055016594,1391569403904⟩ : Form).slope) (by decide +kernel) n
  | ray27 n => exact disjoint_sound (r:=row) (a:=(⟨2379673839250,1391569403904⟩ : Form).constant) (d:=(⟨2379673839250,1391569403904⟩ : Form).slope) (by decide +kernel) n
  | ray28 n => exact disjoint_sound (r:=row) (a:=(⟨2399057815186,1391569403904⟩ : Form).constant) (d:=(⟨2399057815186,1391569403904⟩ : Form).slope) (by decide +kernel) n
  | ray29 n => exact disjoint_sound (r:=row) (a:=(⟨5004055690642,2972033482752⟩ : Form).constant) (d:=(⟨5004055690642,2972033482752⟩ : Form).slope) (by decide +kernel) n
  | ray30 n => exact disjoint_sound (r:=row) (a:=(⟨6005282197906,4696546738176⟩ : Form).constant) (d:=(⟨6005282197906,4696546738176⟩ : Form).slope) (by decide +kernel) n
  | ray31 n => exact disjoint_sound (r:=row) (a:=(⟨6244781145490,5283615080448⟩ : Form).constant) (d:=(⟨6244781145490,5283615080448⟩ : Form).slope) (by decide +kernel) n
  | ray32 n => exact disjoint_sound (r:=row) (a:=(⟨6728384849554,4174708211712⟩ : Form).constant) (d:=(⟨6728384849554,4174708211712⟩ : Form).slope) (by decide +kernel) n
  | ray33 n => exact disjoint_sound (r:=row) (a:=(⟨7346860140178,4174708211712⟩ : Form).constant) (d:=(⟨7346860140178,4174708211712⟩ : Form).slope) (by decide +kernel) n
  | ray34 n => exact disjoint_sound (r:=row) (a:=(⟨7482094986898,4174708211712⟩ : Form).constant) (d:=(⟨7482094986898,4174708211712⟩ : Form).slope) (by decide +kernel) n
  | ray35 n => exact disjoint_sound (r:=row) (a:=(⟨8005986172306,5283615080448⟩ : Form).constant) (d:=(⟨8005986172306,5283615080448⟩ : Form).slope) (by decide +kernel) n
  | ray36 n => exact disjoint_sound (r:=row) (a:=(⟨8100570277522,4174708211712⟩ : Form).constant) (d:=(⟨8100570277522,4174708211712⟩ : Form).slope) (by decide +kernel) n
  | ray37 n => exact disjoint_sound (r:=row) (a:=(⟨8896099005586,5283615080448⟩ : Form).constant) (d:=(⟨8896099005586,5283615080448⟩ : Form).slope) (by decide +kernel) n
  | ray38 n => exact disjoint_sound (r:=row) (a:=(⟨11101833147538,9393093476352⟩ : Form).constant) (d:=(⟨11101833147538,9393093476352⟩ : Form).slope) (by decide +kernel) n
  | ray39 n => exact disjoint_sound (r:=row) (a:=(⟨14232864306322,9393093476352⟩ : Form).constant) (d:=(⟨14232864306322,9393093476352⟩ : Form).slope) (by decide +kernel) n
  | ray40 n => exact disjoint_sound (r:=row) (a:=(⟨27023769890578,21134460321792⟩ : Form).constant) (d:=(⟨27023769890578,21134460321792⟩ : Form).slope) (by decide +kernel) n
  | ray41 n => exact disjoint_sound (r:=row) (a:=(⟨189640977565330,95105071448064⟩ : Form).constant) (d:=(⟨189640977565330,95105071448064⟩ : Form).slope) (by decide +kernel) n
  | ray42 n => exact disjoint_sound (r:=row) (a:=(⟨853384399043986,427972821516288⟩ : Form).constant) (d:=(⟨853384399043986,427972821516288⟩ : Form).slope) (by decide +kernel) n
  | ray43 n => exact disjoint_sound (r:=row) (a:=(⟨1517127820522642,760840571584512⟩ : Form).constant) (d:=(⟨1517127820522642,760840571584512⟩ : Form).slope) (by decide +kernel) n

private theorem no_inside {a c : ℕ} (inside : Row314ConditionalInterior.Transition a c) : ¬In row c := by
  obtain ⟨_,f,rs,reg,g,mem,n,_,eq⟩ := inside
  have ok : rs.all (fun x => disjoint x.gate.form.constant x.gate.form.slope row)=true := by
    cases reg <;> decide +kernel
  rw [eq]
  exact disjoint_sound (List.all_eq_true.mp ok g mem) n

private def allowed (f g : Form) : Bool :=
  disjoint g.constant g.slope row || entries.any fun e => decide (e.src=f ∧ e.dst=g)

private theorem pulls : entries.all (fun e => decide (e.reg.1<e.reg.2) &&
    pull e.dst.constant e.dst.slope row [e.reg])=true := by decide +kernel

private theorem in_carry {f g : Form} (allowedPair : allowed f g=true) (n : ℕ)
    (source : CheapSix (value f n)) (on : In row (value g n)) :
    ∃ j, value g n=32322503953258148242+159739999685311463424*j := by
  rcases Bool.or_eq_true_iff.mp allowedPair with away | found
  · exact (disjoint_sound away n on).elim
  obtain ⟨e,hm,eqs⟩ := List.any_eq_true.mp found
  obtain ⟨hs,hd⟩ := of_decide_eq_true eqs
  subst f; subst g
  obtain ⟨small,ok⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp pulls e hm)
  obtain ⟨x,hx,hn⟩ := pull_sound ok on
  have xe : x=e.reg := List.mem_singleton.mp hx
  rw [xe] at hn
  have nr : n%e.reg.2=e.reg.1 := hn.trans (Nat.mod_eq_of_lt (of_decide_eq_true small))
  have split : n=e.reg.1+e.reg.2*(n/e.reg.2) := by rw [←nr,Nat.mod_add_div]
  have sourceEq : value e.src n=(parentRay e).1+(parentRay e).2*(n/e.reg.2) := by
    calc
      _ = e.src.constant+e.src.slope*(e.reg.1+e.reg.2*(n/e.reg.2)) := congrArg (fun k => value e.src k) split
      _ = _ := by unfold parentRay value; ring
  have hsOn : In (parentRay e) (value e.src n) := by
    rw [sourceEq]
    unfold In
    simp
  have member : parentRay e ∈ regions := List.mem_map.mpr ⟨e,hm,rfl⟩
  obtain ⟨only,k,hk⟩ := licensed member source hsOn
  have uniq : entries.all (fun x => decide (parentRay x=special → x=actual))=true := by decide +kernel
  have eqActual : e=actual := (of_decide_eq_true (List.all_eq_true.mp uniq e hm)) only
  subst e
  obtain ⟨q,hq⟩ : ∃ q, n=6576+16384*q := ⟨n/16384,split⟩
  have onLic : In (2100033018802,1391569403904) (198855678898+495338913792*q) := by
    change 42892210+30233088*n=2100033018802+1391569403904*k at hk
    rw [hq] at hk
    change (198855678898+495338913792*q)%1391569403904=2100033018802%1391569403904
    have balance : 198855678898+495338913792*q=2100033018802+1391569403904*k := by omega
    rw [balance]
    simp
  have lift : pull 198855678898 495338913792 (2100033018802,1391569403904) [(414,2048)]=true := by decide +kernel
  obtain ⟨r,mem,pos⟩ := pull_sound lift onLic
  have fixR : r=(414,2048) := List.mem_singleton.mp mem
  rw [fixR] at pos
  change q%2048=414%2048 at pos
  refine ⟨q/2048,?_⟩
  change 6753978904978+4760622968832*n=32322503953258148242+159739999685311463424*(q/2048)
  omega

private theorem licensed_edge {a c : ℕ} (cheap : CheapSix a) (edge : Row314CarrySix.Edge a c)
    (on : In row c) : ∃ j, c=32322503953258148242+159739999685311463424*j := by
  obtain ⟨f,gs,reg,g,mem,n,src,dst⟩ := edge
  have ok : gs.all (fun x => allowed f x.form)=true := by cases reg <;> decide +kernel
  rw [dst]
  exact in_carry (List.all_eq_true.mp ok g mem) n (src ▸ cheap) (dst ▸ on)

private theorem only {c : ℕ} (held : Shield c) (on : In row c) :
    ∃ j, c=32322503953258148242+159739999685311463424*j := by
  cases held with
  | seed _ route =>
    rcases route with start | ⟨a,cheap,edge⟩
    · exact (no_direct start on).elim
    · exact licensed_edge cheap edge on
  | next _ interior => exact (no_inside interior on).elim

/-- The single physical buyer progression allowed by Shield on signed row (6,13). -/
theorem support (t : ℕ) (held : Shield (287076754+603979776*t)) :
    ∃ j, 287076754+603979776*t=32322503953258148242+159739999685311463424*j :=
  only held (by unfold row In; simp)

theorem cofactor (t : ℕ) (held : Shield (287076754+603979776*t)) :
    ∃ j, t=53515871288+264479053824*j := by
  obtain ⟨j,eqn⟩ := support t held
  exact ⟨j, by omega⟩

#print axioms support
#print axioms cofactor
end CollatzConjecture.Row314Signed613Shield

namespace CollatzConjecture.Row314Signed613Guard
open Row314CommonRank (Below parent)
open Row314CriticalTransfer (Active Inv)
open Row314CriticalOriginal (old)
open Row314TwoFamilyIndependentFootprints (Shield)
open ThreeLowPairRank (Q)
open private Discounted Extra from Collatz.Community.Ledger.Row314CrossedFloorBatchCriterion

def buyer (t : ℕ) : ℕ := 287076754 + 603979776*t

theorem unmarked (t : ℕ) : ¬Discounted (buyer t) := by
  have eq : buyer t=3961234+18874368*(15+32*t) := by unfold buyer; omega
  rw [eq]
  exact Row314SignedThreeUnmarked.no_discount Extra (3961234,18874368) (by decide +kernel) _

theorem active (t : ℕ) (a : Active old (buyer t)) : ∃ j, t=53515871288+264479053824*j :=
  Row314Signed613Shield.cofactor t (Row314SignedSingleCarry.active_shield a (unmarked t))

theorem of_carry (t : ℕ) {P : ℕ → Prop} (inv : Inv P) (below : Below old P (buyer t))
    (carry : ∀ j, Below old P (32322503953258148242+159739999685311463424*j) → Q P (32322503953258148242+159739999685311463424*j)) : Q P (buyer t) :=
  Row314SignedSingleCarry.of_single inv (by unfold buyer; omega) (by unfold buyer; omega)
    below (unmarked t) (fun j => 32322503953258148242+159739999685311463424*j) (Row314Signed613Shield.support t) carry

#print axioms unmarked
#print axioms active
#print axioms of_carry
end CollatzConjecture.Row314Signed613Guard
