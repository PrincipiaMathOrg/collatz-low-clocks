import Collatz.Community.Ledger.Row314IndexedSignTrie
import Collatz.Community.Ledger.Row314Common13EvenPhase

namespace CollatzConjecture.Row314Common13EvenIndexed
open Row314CommonSignTrie (Trie Ticket localScore)
open Row314IndexedSignTrie (IndexTree)
open Row314Common13EvenPhase (key)
set_option maxRecDepth 18000
set_option maxHeartbeats 4000000

def s56 : IndexTree :=
  (.split [10481] (.split [] (.split [10491] (.leaf [10510]) (.leaf [13422]) (.leaf [13424])) (.split [] (.split [10512] (.split [] (.leaf [1876]) (.leaf [10542]) (.leaf [4924])) (.split [] (.leaf [10541]) (.leaf [6452]) (.leaf [1552])) (.split [] (.split [] (.leaf [10578]) (.leaf [10583]) (.leaf [10584])) (.leaf [4116]) (.split [] (.leaf [5558]) (.leaf [4681]) (.leaf [11798])))) (.split [11411] (.split [] (.leaf [4489]) (.split [] (.leaf [14287]) (.split [] (.leaf [12923]) (.leaf [12929]) (.leaf [12930])) (.leaf [5465])) (.split [] (.leaf [5467]) (.leaf [7075]) (.leaf [7186]))) (.leaf [11023]) (.split [] (.split [] (.split [] (.leaf [10609]) (.leaf [10595]) (.leaf [10594])) (.leaf [11812]) (.split [] (.leaf [12649]) (.leaf [12559]) (.leaf [12489]))) (.leaf [14042]) (.split [] (.leaf [4596]) (.leaf [6790]) (.leaf [11867])))) (.split [] (.split [] (.leaf [2514]) (.leaf [2515]) (.leaf [4714])) (.leaf [1360]) (.split [] (.leaf [4845]) (.leaf [7283]) (.leaf [4375])))) (.split [] (.split [10511] (.split [] (.leaf [10544]) (.leaf [6519]) (.leaf [10543])) (.leaf [687]) (.leaf [850])) (.split [] (.split [] (.leaf [1569]) (.split [] (.leaf [3295]) (.leaf [10568]) (.leaf [3296])) (.leaf [5282])) (.leaf [6171]) (.leaf [10525, 10539])) (.leaf [10501, 10513]))) (.split [7364] (.leaf [91]) (.leaf [133]) (.split [] (.leaf [10503]) (.leaf [7517]) (.split [] (.leaf [7414]) (.leaf [11052]) (.split [] (.leaf [2186]) (.split [] (.split [] (.leaf [12817]) (.split [] (.leaf [12851]) (.leaf [12840]) (.split [] (.leaf [12860]) (.leaf [12855]) (.leaf [12854]))) (.leaf [12643])) (.leaf [6888]) (.leaf [11976])) (.leaf [2199]))))) (.leaf [7343, 7366]))

theorem s56_score : (s56.realize key).score 9281 19683 = 20282409603651670423947251286015 := by decide +kernel

def s57 : IndexTree :=
  (.split [10479, 10484] (.leaf [10846]) (.split [] (.leaf [7385]) (.split [] (.split [] (.leaf [1323]) (.leaf [688]) (.leaf [1325])) (.split [] (.leaf [4287]) (.leaf [5406]) (.split [] (.leaf [1846]) (.leaf [6463]) (.split [] (.leaf [5486]) (.leaf [6858]) (.leaf [15383])))) (.split [] (.split [] (.split [] (.leaf [13048]) (.split [] (.leaf [12809]) (.leaf [12432]) (.leaf [12620])) (.leaf [11931])) (.leaf [5235]) (.split [] (.leaf [4537]) (.leaf [4541]) (.leaf [12194]))) (.split [] (.leaf [2870]) (.leaf [3909]) (.leaf [2869])) (.split [] (.leaf [2820]) (.leaf [2871]) (.leaf [12898])))) (.split [] (.leaf [10502]) (.split [] (.leaf [10528]) (.split [] (.leaf [7233]) (.leaf [6307]) (.leaf [11632])) (.leaf [10529])) (.split [] (.leaf [10521]) (.leaf [10527]) (.split [] (.leaf [10548]) (.leaf [7584]) (.split [] (.leaf [7583]) (.leaf [4676]) (.leaf [4661])))))) (.split [] (.split [] (.leaf [4123]) (.leaf [257]) (.split [] (.leaf [1237]) (.split [] (.leaf [2146]) (.leaf [6504]) (.leaf [1515])) (.split [] (.split [] (.leaf [11948]) (.leaf [10592]) (.leaf [7012])) (.split [] (.leaf [11905]) (.leaf [5547]) (.leaf [11906])) (.leaf [6480])))) (.split [] (.split [] (.leaf [4743]) (.split [] (.leaf [4077]) (.leaf [6587]) (.leaf [2721])) (.leaf [633])) (.leaf [244]) (.split [] (.leaf [655]) (.leaf [5678]) (.leaf [1213]))) (.split [] (.split [] (.split [] (.split [] (.leaf [7057]) (.leaf [11808]) (.leaf [11809])) (.split [] (.leaf [12054]) (.leaf [15385]) (.leaf [14360])) (.leaf [4164])) (.leaf [4384]) (.leaf [6206])) (.leaf [10500]) (.leaf [6048]))))

theorem s57_score : (s57.realize key).score 15842 19683 = 20282409603651670423947251286015 := by decide +kernel

def s58 : IndexTree :=
  (.split [] (.split [10487] (.leaf [10493]) (.leaf [10492]) (.leaf [11364])) (.leaf [10853, 13257]) (.split [7773] (.leaf [13308]) (.leaf [15063]) (.leaf [13288])))

theorem s58_score : (s58.realize key).score 4907 19683 = 316912352547967874054307708927 := by decide +kernel

def s59 : IndexTree :=
  (.split [7487] (.leaf [10861]) (.split [] (.split [10506] (.split [] (.leaf [2997]) (.leaf [6309]) (.leaf [2945])) (.leaf [12988]) (.split [] (.split [] (.split [] (.leaf [10630]) (.split [] (.leaf [10700]) (.leaf [10699]) (.leaf [10701])) (.leaf [10673])) (.leaf [4447]) (.leaf [10570])) (.split [] (.split [] (.leaf [15596]) (.leaf [15598]) (.leaf [15597])) (.leaf [3445]) (.leaf [15252])) (.leaf [6071]))) (.split [] (.leaf [10522]) (.split [] (.leaf [11118]) (.leaf [5871]) (.split [] (.leaf [3446]) (.leaf [3529]) (.leaf [10585]))) (.leaf [7397])) (.split [] (.split [] (.leaf [11625]) (.leaf [11583]) (.leaf [11624])) (.leaf [681]) (.leaf [696]))) (.split [] (.leaf [11452]) (.leaf [11453]) (.split [] (.split [] (.split [] (.leaf [15449]) (.split [] (.split [] (.leaf [10710]) (.leaf [10711]) (.leaf [10709])) (.split [] (.leaf [10686]) (.leaf [10684]) (.leaf [10685])) (.leaf [10634])) (.leaf [6919])) (.leaf [2575]) (.leaf [6588])) (.leaf [11047]) (.split [] (.split [] (.split [] (.leaf [10663]) (.leaf [10662]) (.leaf [10633])) (.split [] (.leaf [12303]) (.leaf [12711]) (.leaf [12362])) (.leaf [12025])) (.split [] (.leaf [3305]) (.leaf [15541]) (.leaf [15310])) (.leaf [5706])))))

theorem s59_score : (s59.realize key).score 11468 59049 = 20282409603651670423947251286015 := by decide +kernel

def s60 : IndexTree :=
  (.split [] (.split [] (.split [] (.leaf [5918]) (.leaf [5321]) (.split [] (.leaf [3096]) (.leaf [1977]) (.leaf [1639]))) (.split [11397] (.leaf [12996]) (.leaf [13000]) (.split [] (.leaf [6618]) (.leaf [6248]) (.leaf [6617]))) (.split [] (.split [] (.leaf [6684]) (.leaf [6157]) (.leaf [6683])) (.leaf [658]) (.leaf [1118]))) (.split [] (.leaf [217]) (.leaf [345]) (.leaf [381])) (.split [] (.leaf [416]) (.split [13386] (.split [] (.leaf [11566]) (.split [] (.leaf [12126]) (.split [] (.leaf [12252]) (.leaf [12811]) (.leaf [12810])) (.leaf [5548])) (.leaf [11634])) (.split [] (.leaf [11630]) (.leaf [2467]) (.leaf [4868])) (.split [] (.leaf [13839]) (.leaf [11574]) (.leaf [13893]))) (.split [12965] (.split [] (.leaf [2400]) (.leaf [6659]) (.leaf [6658])) (.leaf [11523]) (.leaf [1086]))))

theorem s60_score : (s60.realize key).score 31151 59049 = 316912352547967874054307708927 := by decide +kernel

def s61 : IndexTree :=
  (.split [10486] (.split [] (.split [] (.leaf [10532]) (.split [] (.leaf [5336]) (.leaf [2125]) (.leaf [3908])) (.split [] (.leaf [5299]) (.leaf [10553]) (.leaf [10552]))) (.split [] (.leaf [10987]) (.leaf [11021]) (.leaf [1039])) (.leaf [10956])) (.split [] (.split [] (.leaf [12984]) (.split [] (.leaf [4002]) (.split [] (.leaf [3564]) (.leaf [3563]) (.leaf [3562])) (.leaf [14084])) (.leaf [528])) (.leaf [355]) (.split [] (.split [] (.leaf [11573]) (.leaf [1835]) (.leaf [3896])) (.leaf [691]) (.split [] (.leaf [2072]) (.leaf [5850]) (.leaf [2071])))) (.split [] (.leaf [11399]) (.split [] (.split [] (.leaf [1682]) (.leaf [2185]) (.leaf [4062])) (.leaf [7398]) (.leaf [805])) (.split [] (.split [] (.leaf [2028]) (.leaf [10551]) (.split [] (.leaf [3341]) (.leaf [15325]) (.leaf [15402]))) (.split [] (.split [] (.split [] (.leaf [10628]) (.leaf [10629]) (.leaf [10627])) (.split [] (.split [] (.leaf [10713]) (.leaf [10691]) (.leaf [10692])) (.leaf [10667]) (.split [] (.leaf [10693]) (.split [] (.leaf [10734]) (.leaf [10735]) (.leaf [10736])) (.leaf [10714]))) (.leaf [10571])) (.leaf [1986]) (.leaf [5117])) (.leaf [12983]))))

theorem s61_score : (s61.realize key).score 50834 59049 = 316912352547967874054307708927 := by decide +kernel

def s62 : IndexTree :=
  (.split [12936] (.leaf [10850]) (.leaf [11354]) (.split [] (.split [] (.split [] (.leaf [10977]) (.leaf [4452]) (.split [] (.leaf [5417]) (.leaf [6251]) (.split [] (.leaf [11880]) (.leaf [11838]) (.leaf [11949])))) (.split [] (.split [] (.leaf [4861]) (.leaf [3868]) (.split [] (.leaf [6813]) (.leaf [15444]) (.leaf [3422]))) (.leaf [577]) (.leaf [6001])) (.split [] (.leaf [921]) (.leaf [4055]) (.leaf [916]))) (.leaf [7379]) (.split [] (.leaf [5834]) (.leaf [4835]) (.split [] (.leaf [7222]) (.leaf [5689]) (.leaf [4856])))))

theorem s62_score : (s62.realize key).score 18029 19683 = 316912352547967874054307708927 := by decide +kernel

def s63 : IndexTree :=
  (.split [] (.split [8414] (.split [] (.leaf [132]) (.leaf [7381]) (.split [] (.leaf [5786]) (.leaf [11398]) (.split [] (.split [] (.leaf [6575]) (.split [] (.leaf [15297]) (.leaf [11998]) (.leaf [4586])) (.leaf [6065])) (.split [] (.leaf [2668]) (.leaf [2676]) (.leaf [6140])) (.split [] (.leaf [2681]) (.leaf [1742]) (.leaf [2070]))))) (.leaf [10851]) (.split [] (.leaf [8419]) (.split [] (.split [] (.leaf [4134]) (.leaf [849]) (.leaf [924])) (.split [] (.leaf [883]) (.leaf [4133]) (.leaf [13549])) (.leaf [14882])) (.split [] (.split [] (.leaf [1192]) (.leaf [4242]) (.split [] (.leaf [1511]) (.leaf [2042]) (.leaf [1960]))) (.leaf [13373]) (.split [] (.leaf [732]) (.split [] (.split [] (.leaf [6840]) (.leaf [3493]) (.leaf [4243])) (.split [] (.split [] (.leaf [13172]) (.leaf [13171]) (.leaf [13170])) (.leaf [7251]) (.leaf [4052])) (.leaf [2752])) (.leaf [835]))))) (.leaf [7507]) (.split [] (.split [] (.split [8421] (.leaf [8424]) (.leaf [13474]) (.split [] (.leaf [1052]) (.leaf [1057]) (.split [] (.leaf [2388]) (.leaf [2648]) (.leaf [2654])))) (.split [] (.leaf [4837]) (.leaf [197]) (.leaf [368])) (.split [] (.leaf [13479]) (.split [] (.split [] (.leaf [2507]) (.leaf [4277]) (.leaf [5260])) (.leaf [576]) (.leaf [630])) (.leaf [394]))) (.split [] (.leaf [7394]) (.leaf [8422, 8423]) (.split [] (.leaf [448]) (.leaf [151]) (.leaf [173]))) (.leaf [7333])))

theorem s63_score : (s63.realize key).score 1262 6561 = 19734207570299661005115883264 := by decide +kernel

def s64 : IndexTree :=
  (.split [] (.split [8415] (.split [] (.leaf [72]) (.split [] (.split [] (.leaf [12990]) (.leaf [12991]) (.split [] (.leaf [11633]) (.split [] (.split [] (.leaf [12613]) (.leaf [12311]) (.leaf [12446])) (.leaf [6757]) (.split [] (.leaf [12533]) (.leaf [12609]) (.leaf [12197]))) (.leaf [11570]))) (.split [] (.split [] (.split [] (.leaf [11239]) (.split [] (.leaf [8437]) (.leaf [8435]) (.leaf [8438])) (.leaf [7290])) (.leaf [5747]) (.leaf [4224])) (.split [] (.leaf [1496]) (.leaf [11638]) (.split [] (.leaf [6856]) (.leaf [6854]) (.leaf [6855]))) (.leaf [12992])) (.leaf [10958])) (.leaf [10884])) (.split [] (.leaf [77]) (.leaf [58]) (.split [] (.leaf [232]) (.leaf [314]) (.leaf [221]))) (.split [] (.split [] (.split [] (.leaf [13740]) (.leaf [7211]) (.split [] (.leaf [14887]) (.leaf [2051]) (.split [] (.split [] (.leaf [8433]) (.leaf [8434]) (.leaf [8432])) (.leaf [8431]) (.leaf [5536])))) (.leaf [5639]) (.split [] (.leaf [738]) (.split [] (.leaf [1701]) (.leaf [1785]) (.leaf [1803])) (.leaf [5154]))) (.leaf [138]) (.leaf [7762]))) (.split [] (.split [8418] (.split [] (.leaf [11441]) (.split [] (.leaf [4254]) (.leaf [526]) (.leaf [1253])) (.split [] (.leaf [13715]) (.leaf [1358]) (.leaf [1357]))) (.leaf [7776]) (.split [] (.split [] (.split [] (.split [] (.leaf [11857]) (.leaf [15208]) (.leaf [12078])) (.split [] (.leaf [4712]) (.leaf [6942]) (.leaf [4344])) (.split [] (.split [] (.leaf [8436]) (.split [] (.leaf [8440]) (.leaf [8442]) (.leaf [8439])) (.split [] (.leaf [8443]) (.split [] (.leaf [8445]) (.leaf [8444]) (.leaf [8446])) (.leaf [8441]))) (.leaf [11771]) (.leaf [6941]))) (.split [] (.split [] (.leaf [11241]) (.leaf [11267]) (.leaf [15288])) (.leaf [3993]) (.leaf [5970])) (.leaf [8425])) (.leaf [11420]) (.split [] (.split [] (.leaf [4789]) (.split [] (.leaf [6940]) (.leaf [15537]) (.split [] (.leaf [12333]) (.leaf [12307]) (.leaf [12661]))) (.leaf [4180])) (.leaf [809]) (.leaf [909])))) (.split [8417] (.split [] (.leaf [411]) (.leaf [10923]) (.split [] (.split [] (.leaf [8427]) (.leaf [8426]) (.split [] (.leaf [11259]) (.leaf [12135]) (.leaf [11306]))) (.split [] (.leaf [4089]) (.split [] (.leaf [4313]) (.leaf [6847]) (.leaf [11302])) (.leaf [6313])) (.split [] (.split [] (.leaf [8430]) (.leaf [12139]) (.leaf [11294])) (.leaf [1550]) (.split [] (.leaf [8429]) (.leaf [3317]) (.leaf [8428]))))) (.leaf [11370]) (.leaf [11367])) (.split [8416] (.split [] (.leaf [150]) (.split [] (.split [] (.leaf [7060]) (.leaf [7065]) (.leaf [6554])) (.split [] (.leaf [5962]) (.leaf [5887]) (.leaf [1678])) (.split [] (.leaf [4940]) (.leaf [2884]) (.leaf [3861]))) (.leaf [242])) (.leaf [8420]) (.split [] (.leaf [148]) (.leaf [180]) (.split [] (.split [] (.leaf [3865]) (.leaf [7281]) (.leaf [5378])) (.split [] (.split [] (.leaf [14376]) (.leaf [14184]) (.leaf [15506])) (.leaf [1640]) (.leaf [4855])) (.leaf [6067]))))) (.leaf [11351]))

theorem s64_score : (s64.realize key).score 3449 6561 = 19734207570299661005115883264 := by decide +kernel

def s65 : IndexTree :=
  (.split [15013] (.split [] (.leaf [7508]) (.leaf [7567]) (.leaf [7])) (.split [] (.leaf [7316]) (.leaf [10855]) (.leaf [7519])) (.leaf [10843]))

theorem s65_score : (s65.realize key).score 5636 6561 = 316912352547967874054307708927 := by decide +kernel

def s66 : IndexTree :=
  (.split [7503, 15184] (.split [] (.split [] (.leaf [15106]) (.leaf [135]) (.leaf [7707])) (.leaf [15088]) (.leaf [15108])) (.split [] (.leaf [19]) (.leaf [15087]) (.split [] (.split [] (.split [] (.leaf [952]) (.leaf [953]) (.leaf [954])) (.leaf [15023]) (.leaf [15001])) (.split [] (.leaf [5400]) (.leaf [15004]) (.leaf [5402])) (.split [] (.split [] (.split [] (.leaf [15065]) (.leaf [15094]) (.leaf [15062])) (.split [] (.leaf [15116]) (.leaf [15128]) (.leaf [15072])) (.split [] (.leaf [15120]) (.leaf [5753]) (.leaf [15113]))) (.leaf [5401]) (.leaf [414])))) (.leaf [15014]))

theorem s66_score : (s66.realize key).score 1991 6561 = 20282409603651670423947251286015 := by decide +kernel

def s67 : IndexTree :=
  (.split [12934, 12935] (.leaf [7372]) (.split [] (.leaf [5817]) (.leaf [5820]) (.leaf [5819])) (.split [] (.leaf [10848]) (.leaf [32]) (.split [] (.split [12955] (.split [] (.leaf [6068]) (.leaf [5261]) (.split [] (.leaf [5988]) (.leaf [1489]) (.leaf [7466]))) (.leaf [7203]) (.split [] (.leaf [12995]) (.leaf [6200]) (.split [] (.leaf [1661]) (.leaf [11186]) (.leaf [4735])))) (.leaf [7527]) (.leaf [11384]))))

theorem s67_score : (s67.realize key).score 4178 6561 = 20282409603651670423947251286015 := by decide +kernel

def s68 : IndexTree :=
  (.split [7551] (.split [] (.leaf [123]) (.leaf [129]) (.leaf [116])) (.split [] (.split [15015] (.split [] (.leaf [6647]) (.leaf [1112]) (.leaf [6648])) (.split [] (.leaf [1129]) (.leaf [15057]) (.split [] (.leaf [7681]) (.leaf [7649]) (.leaf [2640]))) (.leaf [5698])) (.leaf [7696]) (.split [] (.split [] (.leaf [1432]) (.leaf [6692]) (.leaf [1431])) (.leaf [346]) (.split [15182] (.split [] (.leaf [7683]) (.leaf [15097]) (.leaf [5055])) (.split [] (.leaf [15111]) (.leaf [15096]) (.leaf [15095])) (.leaf [7701])))) (.leaf [5194]))

theorem s68_score : (s68.realize key).score 6365 19683 = 20282409603651670423947251286015 := by decide +kernel

end CollatzConjecture.Row314Common13EvenIndexed
