import Collatz.Community.Ledger.NativeProfileFlow
import Collatz.Community.Ledger.Row314JointInteriorCore
import Collatz.Community.Ledger.Row314FootData

set_option maxHeartbeats 32000000
set_option maxRecDepth 60000

namespace CollatzConjecture.SupportedPartial217W7C4
open CollatzConjecture.NativeUpperPathAPI (Form)

def chunk : List Form := [
  ⟨4155785918779929171460507954,8470099685326704036789878784,69⟩,
  ⟨3694031927804381485793167666,7528977498068181366035447808,72⟩,
  ⟨6567167871652233752436164914,13384848885454544650729684992,76⟩,
  ⟨4378111914434822501574265138,8923232590303029767153123328,77⟩,
  ⟨8756223828869645003298064690,17846465180606059534306246656,78⟩,
  ⟨5837482552579763335482198322,11897643453737373022870831104,79⟩,
  ⟨864812230011816790426274098,1762613844998129336721604608,81⟩,
  ⟨2306165946698178107851295026,4700303586661678231257612288,84⟩,
  ⟨3074887928930904143851571506,6267071448882237641676816384,86⟩,
  ⟨9224663786792712431249803570,18801214346646712925030449152,86⟩,
  ⟨2733233714605248127918557490,5570730176784211237046059008,89⟩,
  ⟨8199701143815744383450761522,16712190530352633711138177024,89⟩,
  ⟨1168814789656855079493754162,2382215536498135510347153408,64⟩,
  ⟨6747585495699807064069804594,13752566397987380728229265408,38⟩,
  ⟨8424968812798783641097114162,17171318995932422332823371776,51⟩,
  ⟨4437843654478371629833163314,9044974615141358265849348096,58⟩,
  ⟨6233678878169893756881113650,12705149527990056055184818176,68⟩,
  ⟨8311571837559858342988124722,16940199370653408073579757568,70⟩,
  ⟨91210664884058802113778226,185900678964646453482356736,73⟩,
  ⟨4925375903739175314358309426,10038636664090908488047263744,74⟩,
  ⟨8756223828869645003215639090,17846465180606059534306246656,78⟩,
  ⟨1729624460023633580919657010,3525227689996258673443209216,82⟩,
  ⟨10377746760141801485469782578,21151366139977552040659255296,83⟩,
  ⟨768721982232726036372296242,1566767862220559410419204096,84⟩,
  ⟨4612331893396356215769698866,9400607173323356462515224576,85⟩,
  ⟨3074887928930904143769145906,6267071448882237641676816384,86⟩,
  ⟨8199701143815744383368335922,16712190530352633711138177024,89⟩,
  ⟨1972374957545942946629799730,4019988717840603673710821376,60⟩,
  ⟨2918741276289881667783610162,5948821726868686511435415552,78⟩,
  ⟨8756223828869645003415342898,17846465180606059534306246656,78⟩,
  ⟨3506444368970565238414451506,7146646609494406531041460224,64⟩,
  ⟨7108567435798973697149968690,14488300402817981343319719936,46⟩,
  ⟨3744430583466126062646010162,7631697331525521036810387456,53⟩,
  ⟨292203697414213769869730098,595553884124533877586788352,62⟩,
  ⟨7012888737941130476870508850,14293293218988813062082920448,65⟩,
  ⟨9850751807478350628657111346,20077273328181816976094527488,75⟩,
  ⟨5188873380070900742780428594,10575683069988776020329627648,82⟩,
  ⟨6918497840094534323441312050,14100910759985034693772836864,84⟩,
  ⟨923507981951095371440134450,1882244374517045341508861952,70⟩,
  ⟨1385261972926643057160201778,2823366561775568012263292928,69⟩,
  ⟨3891655035053175557000639026,7931762302491582015247220736,80⟩,
  ⟨4498390330466538042772328242,9168377598658253818819510272,39⟩,
  ⟨5917124872637828839890652978,12059966153521811021132464128,60⟩,
  ⟨3283583935826116876197334834,6692424442727272325364842496,75⟩,
  ⟨8756223828869645002446114610,17846465180606059534306246656,78⟩,
  ⟨4992574111288168083575067442,10175596442034028049080516608,55⟩,
  ⟨1945827517526587778547372850,3965881151245791007623610368,79⟩,
  ⟨10377746760141801485302551346,21151366139977552040659255296,83⟩,
  ⟨2770523945853286114254901042,5646733123551136024526585856,70⟩,
  ⟨6567167871652233752232578866,13384848885454544650729684992,76⟩,
  ⟨2249195165233269021401665330,4584188799329126909409755136,38⟩,
  ⟨104011960651836835075706674,211991592542375584355844096,51⟩,
  ⟨4992574111288168083640012594,10175596442034028049080516608,55⟩,
  ⟨1109460913619592907484024626,2261243653785339566462337024,56⟩,
  ⟨12826499749320769047613234,26142282979403407520956416,67⟩,
  ⟨615671987967396914291527474,1254829583011363561005907968,71⟩,
  ⟨1094527978608705625398693682,2230808147575757441788280832,75⟩,
  ⟨9850751807478350628544302898,20077273328181816976094527488,75⟩,
  ⟨2189055957217411250829643570,4461616295151514883576561664,76⟩,
  ⟨1729624460023633580817370930,3525227689996258673443209216,82⟩,
  ⟨5188873380070900741912645426,10575683069988776020329627648,82⟩,
  ⟨384360991116363017967882034,783383931110279705209602048,83⟩,
  ⟨6918497840094534324272222002,14100910759985034693772836864,84⟩,
  ⟨4612331893396356214459453234,9400607173323356462515224576,85⟩,
  ⟨4612331893396356215667412786,9400607173323356462515224576,85⟩,
  ⟨3074887928930904143666859826,6267071448882237641676816384,86⟩,
  ⟨1366616857302624063699799858,2785365088392105618523029504,88⟩,
  ⟨4099850571907872190861922098,8356095265176316855569088512,88⟩,
  ⟨4099850571907872191163911986,8356095265176316855569088512,88⟩,
  ⟨5466467429210496257311887154,11141460353568422474092118016,90⟩,
  ⟨5466467429210496271505411890,11141460353568422474092118016,90⟩,
  ⟨115438497743886921429122098,235280546814630667688607744,67⟩,
  ⟨4612331893396356215834639410,9400607173323356462515224576,85⟩,
  ⟨2958562436318914419892124722,6029983076760905510566232064,59⟩,
  ⟨5541047891706572228662098994,11293466247102272049053171712,71⟩,
  ⟨4099850571907872191850183730,8356095265176316855569088512,88⟩,
  ⟨78008970488877626305510450,158993694406781688266883072,49⟩,
  ⟨5616645875199189093992594482,11447545997288281555215581184,52⟩,
  ⟨8875687308956743259500805170,18089949230282716531698696192,59⟩,
  ⟨3944749915091885893298650162,8039977435681207347421642752,61⟩]
theorem ready_chunk {f : Form} (hf : f ∈ chunk) : NativeProfileFlow.Ready 9796892392366841170 19967499960663932928 f.a f.s := by
  unfold chunk at hf
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hf
  rcases hf with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact NativeProfileFlow.interior Row314JointInterior.PathData.b41472_31204Path 0 (by decide) 4155785918779929171460507954 8470099685326704036789878784 (by decide) (by decide)
  · exact NativeProfileFlow.interior Row314JointInterior.PathData.b41472_31204Path 0 (by decide) 3694031927804381485793167666 7528977498068181366035447808 (by decide) (by decide)
  · exact NativeProfileFlow.interior Row314JointInterior.PathData.b41472_31204Path 0 (by decide) 6567167871652233752436164914 13384848885454544650729684992 (by decide) (by decide)
  · exact NativeProfileFlow.interior Row314JointInterior.PathData.b41472_31204Path 0 (by decide) 4378111914434822501574265138 8923232590303029767153123328 (by decide) (by decide)
  · exact NativeProfileFlow.interior Row314JointInterior.PathData.b41472_31204Path 0 (by decide) 8756223828869645003298064690 17846465180606059534306246656 (by decide) (by decide)
  · exact NativeProfileFlow.interior Row314JointInterior.PathData.b41472_31204Path 0 (by decide) 5837482552579763335482198322 11897643453737373022870831104 (by decide) (by decide)
  · exact NativeProfileFlow.interior Row314JointInterior.PathData.b41472_31204Path 0 (by decide) 864812230011816790426274098 1762613844998129336721604608 (by decide) (by decide)
  · exact NativeProfileFlow.interior Row314JointInterior.PathData.b41472_31204Path 0 (by decide) 2306165946698178107851295026 4700303586661678231257612288 (by decide) (by decide)
  · exact NativeProfileFlow.interior Row314JointInterior.PathData.b41472_31204Path 0 (by decide) 3074887928930904143851571506 6267071448882237641676816384 (by decide) (by decide)
  · exact NativeProfileFlow.interior Row314JointInterior.PathData.b41472_31204Path 0 (by decide) 9224663786792712431249803570 18801214346646712925030449152 (by decide) (by decide)
  · exact NativeProfileFlow.interior Row314JointInterior.PathData.b41472_31204Path 0 (by decide) 2733233714605248127918557490 5570730176784211237046059008 (by decide) (by decide)
  · exact NativeProfileFlow.interior Row314JointInterior.PathData.b41472_31204Path 0 (by decide) 8199701143815744383450761522 16712190530352633711138177024 (by decide) (by decide)
  · exact NativeProfileFlow.interior Row314JointInterior.PathData.b41472_31204Path 3 (by decide) 1168814789656855079493754162 2382215536498135510347153408 (by decide) (by decide)
  · exact NativeProfileFlow.interior Row314JointInterior.PathData.b41472_33508Path 0 (by decide) 6747585495699807064069804594 13752566397987380728229265408 (by decide) (by decide)
  · exact NativeProfileFlow.interior Row314JointInterior.PathData.b41472_33508Path 0 (by decide) 8424968812798783641097114162 17171318995932422332823371776 (by decide) (by decide)
  · exact NativeProfileFlow.interior Row314JointInterior.PathData.b41472_33508Path 0 (by decide) 4437843654478371629833163314 9044974615141358265849348096 (by decide) (by decide)
  · exact NativeProfileFlow.interior Row314JointInterior.PathData.b41472_33508Path 0 (by decide) 6233678878169893756881113650 12705149527990056055184818176 (by decide) (by decide)
  · exact NativeProfileFlow.interior Row314JointInterior.PathData.b41472_33508Path 0 (by decide) 8311571837559858342988124722 16940199370653408073579757568 (by decide) (by decide)
  · exact NativeProfileFlow.interior Row314JointInterior.PathData.b41472_33508Path 0 (by decide) 91210664884058802113778226 185900678964646453482356736 (by decide) (by decide)
  · exact NativeProfileFlow.interior Row314JointInterior.PathData.b41472_33508Path 0 (by decide) 4925375903739175314358309426 10038636664090908488047263744 (by decide) (by decide)
  · exact NativeProfileFlow.interior Row314JointInterior.PathData.b41472_33508Path 0 (by decide) 8756223828869645003215639090 17846465180606059534306246656 (by decide) (by decide)
  · exact NativeProfileFlow.interior Row314JointInterior.PathData.b41472_33508Path 0 (by decide) 1729624460023633580919657010 3525227689996258673443209216 (by decide) (by decide)
  · exact NativeProfileFlow.interior Row314JointInterior.PathData.b41472_33508Path 0 (by decide) 10377746760141801485469782578 21151366139977552040659255296 (by decide) (by decide)
  · exact NativeProfileFlow.interior Row314JointInterior.PathData.b41472_33508Path 0 (by decide) 768721982232726036372296242 1566767862220559410419204096 (by decide) (by decide)
  · exact NativeProfileFlow.interior Row314JointInterior.PathData.b41472_33508Path 0 (by decide) 4612331893396356215769698866 9400607173323356462515224576 (by decide) (by decide)
  · exact NativeProfileFlow.interior Row314JointInterior.PathData.b41472_33508Path 0 (by decide) 3074887928930904143769145906 6267071448882237641676816384 (by decide) (by decide)
  · exact NativeProfileFlow.interior Row314JointInterior.PathData.b41472_33508Path 0 (by decide) 8199701143815744383368335922 16712190530352633711138177024 (by decide) (by decide)
  · exact NativeProfileFlow.interior Row314JointInterior.PathData.b41472_37042Path 0 (by decide) 1972374957545942946629799730 4019988717840603673710821376 (by decide) (by decide)
  · exact NativeProfileFlow.interior Row314JointInterior.PathData.b41472_37042Path 0 (by decide) 2918741276289881667783610162 5948821726868686511435415552 (by decide) (by decide)
  · exact NativeProfileFlow.interior Row314JointInterior.PathData.b41472_37042Path 0 (by decide) 8756223828869645003415342898 17846465180606059534306246656 (by decide) (by decide)
  · exact NativeProfileFlow.interior Row314JointInterior.PathData.b41472_7858Path 9 (by decide) 3506444368970565238414451506 7146646609494406531041460224 (by decide) (by decide)
  · exact NativeProfileFlow.interior Row314JointInterior.PathData.b4608_1202Path 2 (by decide) 7108567435798973697149968690 14488300402817981343319719936 (by decide) (by decide)
  · exact NativeProfileFlow.interior Row314JointInterior.PathData.b4608_1202Path 2 (by decide) 3744430583466126062646010162 7631697331525521036810387456 (by decide) (by decide)
  · exact NativeProfileFlow.interior Row314JointInterior.PathData.b4608_1202Path 2 (by decide) 292203697414213769869730098 595553884124533877586788352 (by decide) (by decide)
  · exact NativeProfileFlow.interior Row314JointInterior.PathData.b4608_1202Path 2 (by decide) 7012888737941130476870508850 14293293218988813062082920448 (by decide) (by decide)
  · exact NativeProfileFlow.interior Row314JointInterior.PathData.b4608_1202Path 2 (by decide) 9850751807478350628657111346 20077273328181816976094527488 (by decide) (by decide)
  · exact NativeProfileFlow.interior Row314JointInterior.PathData.b4608_1202Path 2 (by decide) 5188873380070900742780428594 10575683069988776020329627648 (by decide) (by decide)
  · exact NativeProfileFlow.interior Row314JointInterior.PathData.b4608_1202Path 2 (by decide) 6918497840094534323441312050 14100910759985034693772836864 (by decide) (by decide)
  · exact NativeProfileFlow.interior Row314JointInterior.PathData.b4608_1202Path 3 (by decide) 923507981951095371440134450 1882244374517045341508861952 (by decide) (by decide)
  · exact NativeProfileFlow.interior Row314JointInterior.PathData.b4608_1202Path 14 (by decide) 1385261972926643057160201778 2823366561775568012263292928 (by decide) (by decide)
  · exact NativeProfileFlow.interior Row314JointInterior.PathData.b4608_2738Path 1 (by decide) 3891655035053175557000639026 7931762302491582015247220736 (by decide) (by decide)
  · exact NativeProfileFlow.called Row314FootCallerCheap.Paired.of729_114 Row314FootRank.CompanionBook.of81_28 0 0 (by decide) (by decide) ((4498390330466538042772328242-(Row314JointCheap.book729_114[0]'(by decide)).form.constant)/(Row314JointCheap.book729_114[0]'(by decide)).form.slope) (9168377598658253818819510272/(Row314JointCheap.book729_114[0]'(by decide)).form.slope) 4498390330466538042772328242 9168377598658253818819510272 (by decide) (by decide)
  · exact NativeProfileFlow.called Row314FootCallerCheap.Paired.of729_114 Row314FootRank.CompanionBook.of81_73 0 0 (by decide) (by decide) ((5917124872637828839890652978-(Row314JointCheap.book729_114[0]'(by decide)).form.constant)/(Row314JointCheap.book729_114[0]'(by decide)).form.slope) (12059966153521811021132464128/(Row314JointCheap.book729_114[0]'(by decide)).form.slope) 5917124872637828839890652978 12059966153521811021132464128 (by decide) (by decide)
  · exact NativeProfileFlow.called Row314FootCallerCheap.Paired.of729_114 Row314FootRank.CompanionBook.of81_73 0 0 (by decide) (by decide) ((3283583935826116876197334834-(Row314JointCheap.book729_114[0]'(by decide)).form.constant)/(Row314JointCheap.book729_114[0]'(by decide)).form.slope) (6692424442727272325364842496/(Row314JointCheap.book729_114[0]'(by decide)).form.slope) 3283583935826116876197334834 6692424442727272325364842496 (by decide) (by decide)
  · exact NativeProfileFlow.called Row314FootCallerCheap.Paired.of729_114 Row314FootRank.CompanionBook.of81_73 0 0 (by decide) (by decide) ((8756223828869645002446114610-(Row314JointCheap.book729_114[0]'(by decide)).form.constant)/(Row314JointCheap.book729_114[0]'(by decide)).form.slope) (17846465180606059534306246656/(Row314JointCheap.book729_114[0]'(by decide)).form.slope) 8756223828869645002446114610 17846465180606059534306246656 (by decide) (by decide)
  · exact NativeProfileFlow.called Row314FootCallerCheap.Paired.of729_170 Row314FootRank.CompanionBook.of81_28 0 0 (by decide) (by decide) ((4992574111288168083575067442-(Row314JointCheap.book729_170[0]'(by decide)).form.constant)/(Row314JointCheap.book729_170[0]'(by decide)).form.slope) (10175596442034028049080516608/(Row314JointCheap.book729_170[0]'(by decide)).form.slope) 4992574111288168083575067442 10175596442034028049080516608 (by decide) (by decide)
  · exact NativeProfileFlow.called Row314FootCallerCheap.Paired.of729_170 Row314FootRank.CompanionBook.of81_28 0 0 (by decide) (by decide) ((1945827517526587778547372850-(Row314JointCheap.book729_170[0]'(by decide)).form.constant)/(Row314JointCheap.book729_170[0]'(by decide)).form.slope) (3965881151245791007623610368/(Row314JointCheap.book729_170[0]'(by decide)).form.slope) 1945827517526587778547372850 3965881151245791007623610368 (by decide) (by decide)
  · exact NativeProfileFlow.called Row314FootCallerCheap.Paired.of729_170 Row314FootRank.CompanionBook.of81_28 0 0 (by decide) (by decide) ((10377746760141801485302551346-(Row314JointCheap.book729_170[0]'(by decide)).form.constant)/(Row314JointCheap.book729_170[0]'(by decide)).form.slope) (21151366139977552040659255296/(Row314JointCheap.book729_170[0]'(by decide)).form.slope) 10377746760141801485302551346 21151366139977552040659255296 (by decide) (by decide)
  · exact NativeProfileFlow.called Row314FootCallerCheap.Paired.of729_212 Row314FootRank.CompanionBook.of81_28 0 0 (by decide) (by decide) ((2770523945853286114254901042-(Row314JointCheap.book729_212[0]'(by decide)).form.constant)/(Row314JointCheap.book729_212[0]'(by decide)).form.slope) (5646733123551136024526585856/(Row314JointCheap.book729_212[0]'(by decide)).form.slope) 2770523945853286114254901042 5646733123551136024526585856 (by decide) (by decide)
  · exact NativeProfileFlow.called Row314FootCallerCheap.Paired.of729_212 Row314FootRank.CompanionBook.of81_28 0 0 (by decide) (by decide) ((6567167871652233752232578866-(Row314JointCheap.book729_212[0]'(by decide)).form.constant)/(Row314JointCheap.book729_212[0]'(by decide)).form.slope) (13384848885454544650729684992/(Row314JointCheap.book729_212[0]'(by decide)).form.slope) 6567167871652233752232578866 13384848885454544650729684992 (by decide) (by decide)
  · exact NativeProfileFlow.called Row314FootCallerCheap.Paired.of729_212 Row314FootRank.CompanionBook.of81_28 0 1 (by decide) (by decide) ((2249195165233269021401665330-(Row314JointCheap.book729_212[0]'(by decide)).form.constant)/(Row314JointCheap.book729_212[0]'(by decide)).form.slope) (4584188799329126909409755136/(Row314JointCheap.book729_212[0]'(by decide)).form.slope) 2249195165233269021401665330 4584188799329126909409755136 (by decide) (by decide)
  · exact NativeProfileFlow.called Row314FootCallerCheap.Paired.of729_212 Row314FootRank.CompanionBook.of81_28 0 1 (by decide) (by decide) ((104011960651836835075706674-(Row314JointCheap.book729_212[0]'(by decide)).form.constant)/(Row314JointCheap.book729_212[0]'(by decide)).form.slope) (211991592542375584355844096/(Row314JointCheap.book729_212[0]'(by decide)).form.slope) 104011960651836835075706674 211991592542375584355844096 (by decide) (by decide)
  · exact NativeProfileFlow.called Row314FootCallerCheap.Paired.of729_212 Row314FootRank.CompanionBook.of81_28 0 1 (by decide) (by decide) ((4992574111288168083640012594-(Row314JointCheap.book729_212[0]'(by decide)).form.constant)/(Row314JointCheap.book729_212[0]'(by decide)).form.slope) (10175596442034028049080516608/(Row314JointCheap.book729_212[0]'(by decide)).form.slope) 4992574111288168083640012594 10175596442034028049080516608 (by decide) (by decide)
  · exact NativeProfileFlow.called Row314FootCallerCheap.Paired.of729_212 Row314FootRank.CompanionBook.of81_28 0 1 (by decide) (by decide) ((1109460913619592907484024626-(Row314JointCheap.book729_212[0]'(by decide)).form.constant)/(Row314JointCheap.book729_212[0]'(by decide)).form.slope) (2261243653785339566462337024/(Row314JointCheap.book729_212[0]'(by decide)).form.slope) 1109460913619592907484024626 2261243653785339566462337024 (by decide) (by decide)
  · exact NativeProfileFlow.called Row314FootCallerCheap.Paired.of729_212 Row314FootRank.CompanionBook.of81_28 0 1 (by decide) (by decide) ((12826499749320769047613234-(Row314JointCheap.book729_212[0]'(by decide)).form.constant)/(Row314JointCheap.book729_212[0]'(by decide)).form.slope) (26142282979403407520956416/(Row314JointCheap.book729_212[0]'(by decide)).form.slope) 12826499749320769047613234 26142282979403407520956416 (by decide) (by decide)
  · exact NativeProfileFlow.called Row314FootCallerCheap.Paired.of729_212 Row314FootRank.CompanionBook.of81_28 0 1 (by decide) (by decide) ((615671987967396914291527474-(Row314JointCheap.book729_212[0]'(by decide)).form.constant)/(Row314JointCheap.book729_212[0]'(by decide)).form.slope) (1254829583011363561005907968/(Row314JointCheap.book729_212[0]'(by decide)).form.slope) 615671987967396914291527474 1254829583011363561005907968 (by decide) (by decide)
  · exact NativeProfileFlow.called Row314FootCallerCheap.Paired.of729_212 Row314FootRank.CompanionBook.of81_28 0 1 (by decide) (by decide) ((1094527978608705625398693682-(Row314JointCheap.book729_212[0]'(by decide)).form.constant)/(Row314JointCheap.book729_212[0]'(by decide)).form.slope) (2230808147575757441788280832/(Row314JointCheap.book729_212[0]'(by decide)).form.slope) 1094527978608705625398693682 2230808147575757441788280832 (by decide) (by decide)
  · exact NativeProfileFlow.called Row314FootCallerCheap.Paired.of729_212 Row314FootRank.CompanionBook.of81_28 0 1 (by decide) (by decide) ((9850751807478350628544302898-(Row314JointCheap.book729_212[0]'(by decide)).form.constant)/(Row314JointCheap.book729_212[0]'(by decide)).form.slope) (20077273328181816976094527488/(Row314JointCheap.book729_212[0]'(by decide)).form.slope) 9850751807478350628544302898 20077273328181816976094527488 (by decide) (by decide)
  · exact NativeProfileFlow.called Row314FootCallerCheap.Paired.of729_212 Row314FootRank.CompanionBook.of81_28 0 1 (by decide) (by decide) ((2189055957217411250829643570-(Row314JointCheap.book729_212[0]'(by decide)).form.constant)/(Row314JointCheap.book729_212[0]'(by decide)).form.slope) (4461616295151514883576561664/(Row314JointCheap.book729_212[0]'(by decide)).form.slope) 2189055957217411250829643570 4461616295151514883576561664 (by decide) (by decide)
  · exact NativeProfileFlow.called Row314FootCallerCheap.Paired.of729_212 Row314FootRank.CompanionBook.of81_28 0 1 (by decide) (by decide) ((1729624460023633580817370930-(Row314JointCheap.book729_212[0]'(by decide)).form.constant)/(Row314JointCheap.book729_212[0]'(by decide)).form.slope) (3525227689996258673443209216/(Row314JointCheap.book729_212[0]'(by decide)).form.slope) 1729624460023633580817370930 3525227689996258673443209216 (by decide) (by decide)
  · exact NativeProfileFlow.called Row314FootCallerCheap.Paired.of729_212 Row314FootRank.CompanionBook.of81_28 0 1 (by decide) (by decide) ((5188873380070900741912645426-(Row314JointCheap.book729_212[0]'(by decide)).form.constant)/(Row314JointCheap.book729_212[0]'(by decide)).form.slope) (10575683069988776020329627648/(Row314JointCheap.book729_212[0]'(by decide)).form.slope) 5188873380070900741912645426 10575683069988776020329627648 (by decide) (by decide)
  · exact NativeProfileFlow.called Row314FootCallerCheap.Paired.of729_212 Row314FootRank.CompanionBook.of81_28 0 1 (by decide) (by decide) ((384360991116363017967882034-(Row314JointCheap.book729_212[0]'(by decide)).form.constant)/(Row314JointCheap.book729_212[0]'(by decide)).form.slope) (783383931110279705209602048/(Row314JointCheap.book729_212[0]'(by decide)).form.slope) 384360991116363017967882034 783383931110279705209602048 (by decide) (by decide)
  · exact NativeProfileFlow.called Row314FootCallerCheap.Paired.of729_212 Row314FootRank.CompanionBook.of81_28 0 1 (by decide) (by decide) ((6918497840094534324272222002-(Row314JointCheap.book729_212[0]'(by decide)).form.constant)/(Row314JointCheap.book729_212[0]'(by decide)).form.slope) (14100910759985034693772836864/(Row314JointCheap.book729_212[0]'(by decide)).form.slope) 6918497840094534324272222002 14100910759985034693772836864 (by decide) (by decide)
  · exact NativeProfileFlow.called Row314FootCallerCheap.Paired.of729_212 Row314FootRank.CompanionBook.of81_28 0 1 (by decide) (by decide) ((4612331893396356214459453234-(Row314JointCheap.book729_212[0]'(by decide)).form.constant)/(Row314JointCheap.book729_212[0]'(by decide)).form.slope) (9400607173323356462515224576/(Row314JointCheap.book729_212[0]'(by decide)).form.slope) 4612331893396356214459453234 9400607173323356462515224576 (by decide) (by decide)
  · exact NativeProfileFlow.called Row314FootCallerCheap.Paired.of729_212 Row314FootRank.CompanionBook.of81_28 0 1 (by decide) (by decide) ((4612331893396356215667412786-(Row314JointCheap.book729_212[0]'(by decide)).form.constant)/(Row314JointCheap.book729_212[0]'(by decide)).form.slope) (9400607173323356462515224576/(Row314JointCheap.book729_212[0]'(by decide)).form.slope) 4612331893396356215667412786 9400607173323356462515224576 (by decide) (by decide)
  · exact NativeProfileFlow.called Row314FootCallerCheap.Paired.of729_212 Row314FootRank.CompanionBook.of81_28 0 1 (by decide) (by decide) ((3074887928930904143666859826-(Row314JointCheap.book729_212[0]'(by decide)).form.constant)/(Row314JointCheap.book729_212[0]'(by decide)).form.slope) (6267071448882237641676816384/(Row314JointCheap.book729_212[0]'(by decide)).form.slope) 3074887928930904143666859826 6267071448882237641676816384 (by decide) (by decide)
  · exact NativeProfileFlow.called Row314FootCallerCheap.Paired.of729_212 Row314FootRank.CompanionBook.of81_28 0 1 (by decide) (by decide) ((1366616857302624063699799858-(Row314JointCheap.book729_212[0]'(by decide)).form.constant)/(Row314JointCheap.book729_212[0]'(by decide)).form.slope) (2785365088392105618523029504/(Row314JointCheap.book729_212[0]'(by decide)).form.slope) 1366616857302624063699799858 2785365088392105618523029504 (by decide) (by decide)
  · exact NativeProfileFlow.called Row314FootCallerCheap.Paired.of729_212 Row314FootRank.CompanionBook.of81_28 0 1 (by decide) (by decide) ((4099850571907872190861922098-(Row314JointCheap.book729_212[0]'(by decide)).form.constant)/(Row314JointCheap.book729_212[0]'(by decide)).form.slope) (8356095265176316855569088512/(Row314JointCheap.book729_212[0]'(by decide)).form.slope) 4099850571907872190861922098 8356095265176316855569088512 (by decide) (by decide)
  · exact NativeProfileFlow.called Row314FootCallerCheap.Paired.of729_212 Row314FootRank.CompanionBook.of81_28 0 1 (by decide) (by decide) ((4099850571907872191163911986-(Row314JointCheap.book729_212[0]'(by decide)).form.constant)/(Row314JointCheap.book729_212[0]'(by decide)).form.slope) (8356095265176316855569088512/(Row314JointCheap.book729_212[0]'(by decide)).form.slope) 4099850571907872191163911986 8356095265176316855569088512 (by decide) (by decide)
  · exact NativeProfileFlow.called Row314FootCallerCheap.Paired.of729_212 Row314FootRank.CompanionBook.of81_28 0 1 (by decide) (by decide) ((5466467429210496257311887154-(Row314JointCheap.book729_212[0]'(by decide)).form.constant)/(Row314JointCheap.book729_212[0]'(by decide)).form.slope) (11141460353568422474092118016/(Row314JointCheap.book729_212[0]'(by decide)).form.slope) 5466467429210496257311887154 11141460353568422474092118016 (by decide) (by decide)
  · exact NativeProfileFlow.called Row314FootCallerCheap.Paired.of729_212 Row314FootRank.CompanionBook.of81_28 0 1 (by decide) (by decide) ((5466467429210496271505411890-(Row314JointCheap.book729_212[0]'(by decide)).form.constant)/(Row314JointCheap.book729_212[0]'(by decide)).form.slope) (11141460353568422474092118016/(Row314JointCheap.book729_212[0]'(by decide)).form.slope) 5466467429210496271505411890 11141460353568422474092118016 (by decide) (by decide)
  · exact NativeProfileFlow.called Row314FootCallerCheap.Paired.of729_220 Row314FootRank.CompanionBook.of2187_20 0 12 (by decide) (by decide) ((115438497743886921429122098-(Row314JointCheap.book729_220[0]'(by decide)).form.constant)/(Row314JointCheap.book729_220[0]'(by decide)).form.slope) (235280546814630667688607744/(Row314JointCheap.book729_220[0]'(by decide)).form.slope) 115438497743886921429122098 235280546814630667688607744 (by decide) (by decide)
  · exact NativeProfileFlow.called Row314FootCallerCheap.Paired.of729_220 Row314FootRank.CompanionBook.of2187_492 0 15 (by decide) (by decide) ((4612331893396356215834639410-(Row314JointCheap.book729_220[0]'(by decide)).form.constant)/(Row314JointCheap.book729_220[0]'(by decide)).form.slope) (9400607173323356462515224576/(Row314JointCheap.book729_220[0]'(by decide)).form.slope) 4612331893396356215834639410 9400607173323356462515224576 (by decide) (by decide)
  · exact NativeProfileFlow.called Row314FootCallerCheap.Paired.of729_220 Row314FootRank.CompanionBook.of81_28 0 0 (by decide) (by decide) ((2958562436318914419892124722-(Row314JointCheap.book729_220[0]'(by decide)).form.constant)/(Row314JointCheap.book729_220[0]'(by decide)).form.slope) (6029983076760905510566232064/(Row314JointCheap.book729_220[0]'(by decide)).form.slope) 2958562436318914419892124722 6029983076760905510566232064 (by decide) (by decide)
  · exact NativeProfileFlow.called Row314FootCallerCheap.Paired.of729_220 Row314FootRank.CompanionBook.of81_28 0 0 (by decide) (by decide) ((5541047891706572228662098994-(Row314JointCheap.book729_220[0]'(by decide)).form.constant)/(Row314JointCheap.book729_220[0]'(by decide)).form.slope) (11293466247102272049053171712/(Row314JointCheap.book729_220[0]'(by decide)).form.slope) 5541047891706572228662098994 11293466247102272049053171712 (by decide) (by decide)
  · exact NativeProfileFlow.called Row314FootCallerCheap.Paired.of729_220 Row314FootRank.CompanionBook.of81_28 0 0 (by decide) (by decide) ((4099850571907872191850183730-(Row314JointCheap.book729_220[0]'(by decide)).form.constant)/(Row314JointCheap.book729_220[0]'(by decide)).form.slope) (8356095265176316855569088512/(Row314JointCheap.book729_220[0]'(by decide)).form.slope) 4099850571907872191850183730 8356095265176316855569088512 (by decide) (by decide)
  · exact NativeProfileFlow.called Row314FootCallerCheap.Paired.of729_220 Row314FootRank.CompanionBook.of81_64 0 0 (by decide) (by decide) ((78008970488877626305510450-(Row314JointCheap.book729_220[0]'(by decide)).form.constant)/(Row314JointCheap.book729_220[0]'(by decide)).form.slope) (158993694406781688266883072/(Row314JointCheap.book729_220[0]'(by decide)).form.slope) 78008970488877626305510450 158993694406781688266883072 (by decide) (by decide)
  · exact NativeProfileFlow.called Row314FootCallerCheap.Paired.of729_220 Row314FootRank.CompanionBook.of81_64 0 0 (by decide) (by decide) ((5616645875199189093992594482-(Row314JointCheap.book729_220[0]'(by decide)).form.constant)/(Row314JointCheap.book729_220[0]'(by decide)).form.slope) (11447545997288281555215581184/(Row314JointCheap.book729_220[0]'(by decide)).form.slope) 5616645875199189093992594482 11447545997288281555215581184 (by decide) (by decide)
  · exact NativeProfileFlow.called Row314FootCallerCheap.Paired.of729_220 Row314FootRank.CompanionBook.of81_64 0 0 (by decide) (by decide) ((8875687308956743259500805170-(Row314JointCheap.book729_220[0]'(by decide)).form.constant)/(Row314JointCheap.book729_220[0]'(by decide)).form.slope) (18089949230282716531698696192/(Row314JointCheap.book729_220[0]'(by decide)).form.slope) 8875687308956743259500805170 18089949230282716531698696192 (by decide) (by decide)
  · exact NativeProfileFlow.called Row314FootCallerCheap.Paired.of729_220 Row314FootRank.CompanionBook.of81_64 0 0 (by decide) (by decide) ((3944749915091885893298650162-(Row314JointCheap.book729_220[0]'(by decide)).form.constant)/(Row314JointCheap.book729_220[0]'(by decide)).form.slope) (8039977435681207347421642752/(Row314JointCheap.book729_220[0]'(by decide)).form.slope) 3944749915091885893298650162 8039977435681207347421642752 (by decide) (by decide)
end CollatzConjecture.SupportedPartial217W7C4
