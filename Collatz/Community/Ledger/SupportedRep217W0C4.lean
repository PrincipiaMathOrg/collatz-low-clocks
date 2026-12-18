import Collatz.Community.Ledger.NativeProfileFlow
import Collatz.Community.Ledger.Row314JointInteriorCore
import Collatz.Community.Ledger.Row314FootData

set_option maxHeartbeats 32000000
set_option maxRecDepth 60000

namespace CollatzConjecture.SupportedRep217W0C4
open CollatzConjecture.NativeUpperPathAPI (Form)

def chunk : List Form := [
  ⟨270375333949140406101231922,5087798221017014024540258304,54⟩,
  ⟨5274812184955033071536434,99258980687422312931131392,61⟩,
  ⟨450117306449496155364935986,8470099685326704036789878784,69⟩,
  ⟨400104272399552138152659250,7528977498068181366035447808,72⟩,
  ⟨237098828088623489147619634,4461616295151514883576561664,76⟩,
  ⟨711296484265870467741927730,13384848885454544650729684992,76⟩,
  ⟨948395312354493957039081778,17846465180606059534306246656,78⟩,
  ⟨632263541569662637976209714,11897643453737373022870831104,79⟩,
  ⟨421509027713108425468954930,7931762302491582015247220736,80⟩,
  ⟨93668672825135205610572082,1762613844998129336721604608,81⟩,
  ⟨562012036950811233807124786,10575683069988776020329627648,82⟩,
  ⟨249783127533693881676089650,4700303586661678231257612288,84⟩,
  ⟨333044170044925175617964338,6267071448882237641676816384,86⟩,
  ⟨888117786786467134827809074,16712190530352633711138177024,89⟩,
  ⟨126595492438920793716874546,2382215536498135510347153408,64⟩,
  ⟨649633508071402662613783090,12224503464877671758426013696,41⟩,
  ⟨866178010761870216895697458,16299337953170229011234684928,43⟩,
  ⟨912516752078348870486889010,17171318995932422332823371776,51⟩,
  ⟨811126001847421217916359218,15263394663051042073620774912,54⟩,
  ⟨520969104686916853076530,9803356117276277820358656,64⟩,
  ⟨3125814628121501070299698,58820136703657666922151936,65⟩,
  ⟨8335505674990669504746034,156853697876420445125738496,68⟩,
  ⟨900234612898992310796980786,16940199370653408073579757568,70⟩,
  ⟨9879117837025978715247154,185900678964646453482356736,73⟩,
  ⟨533472363199402850837631538,10038636664090908488047263744,74⟩,
  ⟨948395312354493956956656178,17846465180606059534306246656,78⟩,
  ⟨20815260627807823404503602,391691965555139852604801024,82⟩,
  ⟨187337345650270411288252978,3525227689996258673443209216,82⟩,
  ⟨1124024073901622467681358386,21151366139977552040659255296,83⟩,
  ⟨499566255067387763419288114,9400607173323356462515224576,85⟩,
  ⟨333044170044925175535538738,6267071448882237641676816384,86⟩,
  ⟨222029446696616785626305074,4178047632588158427784544256,87⟩,
  ⟨666088340089850351303037490,12534142897764475283353632768,87⟩,
  ⟨888117786786467134745383474,16712190530352633711138177024,89⟩,
  ⟨961334520708054777177820978,18089949230282716531698696192,59⟩,
  ⟨213629893490678839381315378,4019988717840603673710821376,60⟩,
  ⟨854519573962715357320040242,16079954871362414694843285504,62⟩,
  ⟨225058653224748077724978994,4235049842663352018394939392,68⟩,
  ⟨316131770784831319030615858,5948821726868686511435415552,78⟩,
  ⟨948395312354493957156359986,17846465180606059534306246656,78⟩,
  ⟨379786477316762381083812658,7146646609494406531041460224,64⟩,
  ⟨405563000923710609041465650,7631697331525521036810387456,53⟩,
  ⟨759572954633524762209231154,14293293218988813062082920448,65⟩,
  ⟨900234612898992310958498098,16940199370653408073579757568,70⟩,
  ⟨1066944726398805701615755570,20077273328181816976094527488,75⟩,
  ⟨562012036950811233886216498,10575683069988776020329627648,82⟩,
  ⟨150039102149832051795011122,2823366561775568012263292928,69⟩,
  ⟨421509027713108425329979954,7931762302491582015247220736,80⟩,
  ⟨487225131053551997038792498,9168377598658253818819510272,39⟩,
  ⟨640889680472036518145199922,12059966153521811021132464128,60⟩,
  ⟨355648242132935233850216242,6692424442727272325364842496,75⟩,
  ⟨749349382601081642663448370,14100910759985034693772836864,84⟩,
  ⟨540750667898280812102341426,10175596442034028049080516608,55⟩,
  ⟨210754513856554212712043314,3965881151245791007623610368,79⟩,
  ⟨1124024073901622467514127154,21151366139977552040659255296,83⟩,
  ⟨182709424145081998893109042,3438141599496845182057316352,36⟩,
  ⟨243612565526775998534897458,4584188799329126909409755136,38⟩,
  ⟨487225131053551997102051122,9168377598658253818819510272,39⟩,
  ⟨11265638914547516920024882,211991592542375584355844096,51⟩,
  ⟨120166815088506847156752178,2261243653785339566462337024,56⟩,
  ⟨1081501335796561624366829362,20351192884068056098161033216,56⟩,
  ⟨1389250945831778257194802,26142282979403407520956416,67⟩,
  ⟨675175959674244232635469618,12705149527990056055184818176,68⟩,
  ⟨450117306449496155482214194,8470099685326704036789878784,69⟩,
  ⟨66684045399925356351442738,1254829583011363561005907968,71⟩,
  ⟨118549414044311744616320818,2230808147575757441788280832,75⟩,
  ⟨1066944726398805701502947122,20077273328181816976094527488,75⟩,
  ⟨237098828088623489264897842,4461616295151514883576561664,76⟩,
  ⟨316131770784831318728625970,5948821726868686511435415552,78⟩,
  ⟨948395312354493959270289202,17846465180606059534306246656,78⟩,
  ⟨187337345650270411185966898,3525227689996258673443209216,82⟩,
  ⟨41630521255615646938681138,783383931110279705209602048,83⟩,
  ⟨249783127533693880887398194,4700303586661678231257612288,84⟩,
  ⟨499566255067387763317002034,9400607173323356462515224576,85⟩,
  ⟨111014723348308391990906674,2089023816294079213892272128,86⟩,
  ⟨333044170044925175433252658,6267071448882237641676816384,86⟩,
  ⟨444058893393233566550445874,8356095265176316855569088512,88⟩,
  ⟨444058893393233566852435762,8356095265176316855569088512,88⟩,
  ⟨592078524524311439090110258,11141460353568422474092118016,90⟩,
  ⟨749349382601081645187169330,14100910759985034693772836864,84⟩]
theorem ready_chunk {f : Form} (hf : f ∈ chunk) : NativeProfileFlow.Ready 1061111159576370514 19967499960663932928 f.a f.s := by
  unfold chunk at hf
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hf
  rcases hf with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact NativeProfileFlow.interior Row314JointInterior.PathData.b41472_31204Path 0 (by decide) 270375333949140406101231922 5087798221017014024540258304 (by decide) (by decide)
  · exact NativeProfileFlow.interior Row314JointInterior.PathData.b41472_31204Path 0 (by decide) 5274812184955033071536434 99258980687422312931131392 (by decide) (by decide)
  · exact NativeProfileFlow.interior Row314JointInterior.PathData.b41472_31204Path 0 (by decide) 450117306449496155364935986 8470099685326704036789878784 (by decide) (by decide)
  · exact NativeProfileFlow.interior Row314JointInterior.PathData.b41472_31204Path 0 (by decide) 400104272399552138152659250 7528977498068181366035447808 (by decide) (by decide)
  · exact NativeProfileFlow.interior Row314JointInterior.PathData.b41472_31204Path 0 (by decide) 237098828088623489147619634 4461616295151514883576561664 (by decide) (by decide)
  · exact NativeProfileFlow.interior Row314JointInterior.PathData.b41472_31204Path 0 (by decide) 711296484265870467741927730 13384848885454544650729684992 (by decide) (by decide)
  · exact NativeProfileFlow.interior Row314JointInterior.PathData.b41472_31204Path 0 (by decide) 948395312354493957039081778 17846465180606059534306246656 (by decide) (by decide)
  · exact NativeProfileFlow.interior Row314JointInterior.PathData.b41472_31204Path 0 (by decide) 632263541569662637976209714 11897643453737373022870831104 (by decide) (by decide)
  · exact NativeProfileFlow.interior Row314JointInterior.PathData.b41472_31204Path 0 (by decide) 421509027713108425468954930 7931762302491582015247220736 (by decide) (by decide)
  · exact NativeProfileFlow.interior Row314JointInterior.PathData.b41472_31204Path 0 (by decide) 93668672825135205610572082 1762613844998129336721604608 (by decide) (by decide)
  · exact NativeProfileFlow.interior Row314JointInterior.PathData.b41472_31204Path 0 (by decide) 562012036950811233807124786 10575683069988776020329627648 (by decide) (by decide)
  · exact NativeProfileFlow.interior Row314JointInterior.PathData.b41472_31204Path 0 (by decide) 249783127533693881676089650 4700303586661678231257612288 (by decide) (by decide)
  · exact NativeProfileFlow.interior Row314JointInterior.PathData.b41472_31204Path 0 (by decide) 333044170044925175617964338 6267071448882237641676816384 (by decide) (by decide)
  · exact NativeProfileFlow.interior Row314JointInterior.PathData.b41472_31204Path 0 (by decide) 888117786786467134827809074 16712190530352633711138177024 (by decide) (by decide)
  · exact NativeProfileFlow.interior Row314JointInterior.PathData.b41472_31204Path 3 (by decide) 126595492438920793716874546 2382215536498135510347153408 (by decide) (by decide)
  · exact NativeProfileFlow.interior Row314JointInterior.PathData.b41472_33508Path 0 (by decide) 649633508071402662613783090 12224503464877671758426013696 (by decide) (by decide)
  · exact NativeProfileFlow.interior Row314JointInterior.PathData.b41472_33508Path 0 (by decide) 866178010761870216895697458 16299337953170229011234684928 (by decide) (by decide)
  · exact NativeProfileFlow.interior Row314JointInterior.PathData.b41472_33508Path 0 (by decide) 912516752078348870486889010 17171318995932422332823371776 (by decide) (by decide)
  · exact NativeProfileFlow.interior Row314JointInterior.PathData.b41472_33508Path 0 (by decide) 811126001847421217916359218 15263394663051042073620774912 (by decide) (by decide)
  · exact NativeProfileFlow.interior Row314JointInterior.PathData.b41472_33508Path 0 (by decide) 520969104686916853076530 9803356117276277820358656 (by decide) (by decide)
  · exact NativeProfileFlow.interior Row314JointInterior.PathData.b41472_33508Path 0 (by decide) 3125814628121501070299698 58820136703657666922151936 (by decide) (by decide)
  · exact NativeProfileFlow.interior Row314JointInterior.PathData.b41472_33508Path 0 (by decide) 8335505674990669504746034 156853697876420445125738496 (by decide) (by decide)
  · exact NativeProfileFlow.interior Row314JointInterior.PathData.b41472_33508Path 0 (by decide) 900234612898992310796980786 16940199370653408073579757568 (by decide) (by decide)
  · exact NativeProfileFlow.interior Row314JointInterior.PathData.b41472_33508Path 0 (by decide) 9879117837025978715247154 185900678964646453482356736 (by decide) (by decide)
  · exact NativeProfileFlow.interior Row314JointInterior.PathData.b41472_33508Path 0 (by decide) 533472363199402850837631538 10038636664090908488047263744 (by decide) (by decide)
  · exact NativeProfileFlow.interior Row314JointInterior.PathData.b41472_33508Path 0 (by decide) 948395312354493956956656178 17846465180606059534306246656 (by decide) (by decide)
  · exact NativeProfileFlow.interior Row314JointInterior.PathData.b41472_33508Path 0 (by decide) 20815260627807823404503602 391691965555139852604801024 (by decide) (by decide)
  · exact NativeProfileFlow.interior Row314JointInterior.PathData.b41472_33508Path 0 (by decide) 187337345650270411288252978 3525227689996258673443209216 (by decide) (by decide)
  · exact NativeProfileFlow.interior Row314JointInterior.PathData.b41472_33508Path 0 (by decide) 1124024073901622467681358386 21151366139977552040659255296 (by decide) (by decide)
  · exact NativeProfileFlow.interior Row314JointInterior.PathData.b41472_33508Path 0 (by decide) 499566255067387763419288114 9400607173323356462515224576 (by decide) (by decide)
  · exact NativeProfileFlow.interior Row314JointInterior.PathData.b41472_33508Path 0 (by decide) 333044170044925175535538738 6267071448882237641676816384 (by decide) (by decide)
  · exact NativeProfileFlow.interior Row314JointInterior.PathData.b41472_33508Path 0 (by decide) 222029446696616785626305074 4178047632588158427784544256 (by decide) (by decide)
  · exact NativeProfileFlow.interior Row314JointInterior.PathData.b41472_33508Path 0 (by decide) 666088340089850351303037490 12534142897764475283353632768 (by decide) (by decide)
  · exact NativeProfileFlow.interior Row314JointInterior.PathData.b41472_33508Path 0 (by decide) 888117786786467134745383474 16712190530352633711138177024 (by decide) (by decide)
  · exact NativeProfileFlow.interior Row314JointInterior.PathData.b41472_37042Path 0 (by decide) 961334520708054777177820978 18089949230282716531698696192 (by decide) (by decide)
  · exact NativeProfileFlow.interior Row314JointInterior.PathData.b41472_37042Path 0 (by decide) 213629893490678839381315378 4019988717840603673710821376 (by decide) (by decide)
  · exact NativeProfileFlow.interior Row314JointInterior.PathData.b41472_37042Path 0 (by decide) 854519573962715357320040242 16079954871362414694843285504 (by decide) (by decide)
  · exact NativeProfileFlow.interior Row314JointInterior.PathData.b41472_37042Path 0 (by decide) 225058653224748077724978994 4235049842663352018394939392 (by decide) (by decide)
  · exact NativeProfileFlow.interior Row314JointInterior.PathData.b41472_37042Path 0 (by decide) 316131770784831319030615858 5948821726868686511435415552 (by decide) (by decide)
  · exact NativeProfileFlow.interior Row314JointInterior.PathData.b41472_37042Path 0 (by decide) 948395312354493957156359986 17846465180606059534306246656 (by decide) (by decide)
  · exact NativeProfileFlow.interior Row314JointInterior.PathData.b41472_7858Path 9 (by decide) 379786477316762381083812658 7146646609494406531041460224 (by decide) (by decide)
  · exact NativeProfileFlow.interior Row314JointInterior.PathData.b4608_1202Path 2 (by decide) 405563000923710609041465650 7631697331525521036810387456 (by decide) (by decide)
  · exact NativeProfileFlow.interior Row314JointInterior.PathData.b4608_1202Path 2 (by decide) 759572954633524762209231154 14293293218988813062082920448 (by decide) (by decide)
  · exact NativeProfileFlow.interior Row314JointInterior.PathData.b4608_1202Path 2 (by decide) 900234612898992310958498098 16940199370653408073579757568 (by decide) (by decide)
  · exact NativeProfileFlow.interior Row314JointInterior.PathData.b4608_1202Path 2 (by decide) 1066944726398805701615755570 20077273328181816976094527488 (by decide) (by decide)
  · exact NativeProfileFlow.interior Row314JointInterior.PathData.b4608_1202Path 2 (by decide) 562012036950811233886216498 10575683069988776020329627648 (by decide) (by decide)
  · exact NativeProfileFlow.interior Row314JointInterior.PathData.b4608_1202Path 14 (by decide) 150039102149832051795011122 2823366561775568012263292928 (by decide) (by decide)
  · exact NativeProfileFlow.interior Row314JointInterior.PathData.b4608_2738Path 1 (by decide) 421509027713108425329979954 7931762302491582015247220736 (by decide) (by decide)
  · exact NativeProfileFlow.called Row314FootCallerCheap.Paired.of729_114 Row314FootRank.CompanionBook.of81_28 0 0 (by decide) (by decide) ((487225131053551997038792498-(Row314JointCheap.book729_114[0]'(by decide)).form.constant)/(Row314JointCheap.book729_114[0]'(by decide)).form.slope) (9168377598658253818819510272/(Row314JointCheap.book729_114[0]'(by decide)).form.slope) 487225131053551997038792498 9168377598658253818819510272 (by decide) (by decide)
  · exact NativeProfileFlow.called Row314FootCallerCheap.Paired.of729_114 Row314FootRank.CompanionBook.of81_73 0 0 (by decide) (by decide) ((640889680472036518145199922-(Row314JointCheap.book729_114[0]'(by decide)).form.constant)/(Row314JointCheap.book729_114[0]'(by decide)).form.slope) (12059966153521811021132464128/(Row314JointCheap.book729_114[0]'(by decide)).form.slope) 640889680472036518145199922 12059966153521811021132464128 (by decide) (by decide)
  · exact NativeProfileFlow.called Row314FootCallerCheap.Paired.of729_114 Row314FootRank.CompanionBook.of81_73 0 0 (by decide) (by decide) ((355648242132935233850216242-(Row314JointCheap.book729_114[0]'(by decide)).form.constant)/(Row314JointCheap.book729_114[0]'(by decide)).form.slope) (6692424442727272325364842496/(Row314JointCheap.book729_114[0]'(by decide)).form.slope) 355648242132935233850216242 6692424442727272325364842496 (by decide) (by decide)
  · exact NativeProfileFlow.called Row314FootCallerCheap.Paired.of729_114 Row314FootRank.CompanionBook.of81_73 0 0 (by decide) (by decide) ((749349382601081642663448370-(Row314JointCheap.book729_114[0]'(by decide)).form.constant)/(Row314JointCheap.book729_114[0]'(by decide)).form.slope) (14100910759985034693772836864/(Row314JointCheap.book729_114[0]'(by decide)).form.slope) 749349382601081642663448370 14100910759985034693772836864 (by decide) (by decide)
  · exact NativeProfileFlow.called Row314FootCallerCheap.Paired.of729_170 Row314FootRank.CompanionBook.of81_28 0 0 (by decide) (by decide) ((540750667898280812102341426-(Row314JointCheap.book729_170[0]'(by decide)).form.constant)/(Row314JointCheap.book729_170[0]'(by decide)).form.slope) (10175596442034028049080516608/(Row314JointCheap.book729_170[0]'(by decide)).form.slope) 540750667898280812102341426 10175596442034028049080516608 (by decide) (by decide)
  · exact NativeProfileFlow.called Row314FootCallerCheap.Paired.of729_170 Row314FootRank.CompanionBook.of81_28 0 0 (by decide) (by decide) ((210754513856554212712043314-(Row314JointCheap.book729_170[0]'(by decide)).form.constant)/(Row314JointCheap.book729_170[0]'(by decide)).form.slope) (3965881151245791007623610368/(Row314JointCheap.book729_170[0]'(by decide)).form.slope) 210754513856554212712043314 3965881151245791007623610368 (by decide) (by decide)
  · exact NativeProfileFlow.called Row314FootCallerCheap.Paired.of729_170 Row314FootRank.CompanionBook.of81_28 0 0 (by decide) (by decide) ((1124024073901622467514127154-(Row314JointCheap.book729_170[0]'(by decide)).form.constant)/(Row314JointCheap.book729_170[0]'(by decide)).form.slope) (21151366139977552040659255296/(Row314JointCheap.book729_170[0]'(by decide)).form.slope) 1124024073901622467514127154 21151366139977552040659255296 (by decide) (by decide)
  · exact NativeProfileFlow.called Row314FootCallerCheap.Paired.of729_212 Row314FootRank.CompanionBook.of81_28 0 1 (by decide) (by decide) ((182709424145081998893109042-(Row314JointCheap.book729_212[0]'(by decide)).form.constant)/(Row314JointCheap.book729_212[0]'(by decide)).form.slope) (3438141599496845182057316352/(Row314JointCheap.book729_212[0]'(by decide)).form.slope) 182709424145081998893109042 3438141599496845182057316352 (by decide) (by decide)
  · exact NativeProfileFlow.called Row314FootCallerCheap.Paired.of729_212 Row314FootRank.CompanionBook.of81_28 0 1 (by decide) (by decide) ((243612565526775998534897458-(Row314JointCheap.book729_212[0]'(by decide)).form.constant)/(Row314JointCheap.book729_212[0]'(by decide)).form.slope) (4584188799329126909409755136/(Row314JointCheap.book729_212[0]'(by decide)).form.slope) 243612565526775998534897458 4584188799329126909409755136 (by decide) (by decide)
  · exact NativeProfileFlow.called Row314FootCallerCheap.Paired.of729_212 Row314FootRank.CompanionBook.of81_28 0 1 (by decide) (by decide) ((487225131053551997102051122-(Row314JointCheap.book729_212[0]'(by decide)).form.constant)/(Row314JointCheap.book729_212[0]'(by decide)).form.slope) (9168377598658253818819510272/(Row314JointCheap.book729_212[0]'(by decide)).form.slope) 487225131053551997102051122 9168377598658253818819510272 (by decide) (by decide)
  · exact NativeProfileFlow.called Row314FootCallerCheap.Paired.of729_212 Row314FootRank.CompanionBook.of81_28 0 1 (by decide) (by decide) ((11265638914547516920024882-(Row314JointCheap.book729_212[0]'(by decide)).form.constant)/(Row314JointCheap.book729_212[0]'(by decide)).form.slope) (211991592542375584355844096/(Row314JointCheap.book729_212[0]'(by decide)).form.slope) 11265638914547516920024882 211991592542375584355844096 (by decide) (by decide)
  · exact NativeProfileFlow.called Row314FootCallerCheap.Paired.of729_212 Row314FootRank.CompanionBook.of81_28 0 1 (by decide) (by decide) ((120166815088506847156752178-(Row314JointCheap.book729_212[0]'(by decide)).form.constant)/(Row314JointCheap.book729_212[0]'(by decide)).form.slope) (2261243653785339566462337024/(Row314JointCheap.book729_212[0]'(by decide)).form.slope) 120166815088506847156752178 2261243653785339566462337024 (by decide) (by decide)
  · exact NativeProfileFlow.called Row314FootCallerCheap.Paired.of729_212 Row314FootRank.CompanionBook.of81_28 0 1 (by decide) (by decide) ((1081501335796561624366829362-(Row314JointCheap.book729_212[0]'(by decide)).form.constant)/(Row314JointCheap.book729_212[0]'(by decide)).form.slope) (20351192884068056098161033216/(Row314JointCheap.book729_212[0]'(by decide)).form.slope) 1081501335796561624366829362 20351192884068056098161033216 (by decide) (by decide)
  · exact NativeProfileFlow.called Row314FootCallerCheap.Paired.of729_212 Row314FootRank.CompanionBook.of81_28 0 1 (by decide) (by decide) ((1389250945831778257194802-(Row314JointCheap.book729_212[0]'(by decide)).form.constant)/(Row314JointCheap.book729_212[0]'(by decide)).form.slope) (26142282979403407520956416/(Row314JointCheap.book729_212[0]'(by decide)).form.slope) 1389250945831778257194802 26142282979403407520956416 (by decide) (by decide)
  · exact NativeProfileFlow.called Row314FootCallerCheap.Paired.of729_212 Row314FootRank.CompanionBook.of81_28 0 1 (by decide) (by decide) ((675175959674244232635469618-(Row314JointCheap.book729_212[0]'(by decide)).form.constant)/(Row314JointCheap.book729_212[0]'(by decide)).form.slope) (12705149527990056055184818176/(Row314JointCheap.book729_212[0]'(by decide)).form.slope) 675175959674244232635469618 12705149527990056055184818176 (by decide) (by decide)
  · exact NativeProfileFlow.called Row314FootCallerCheap.Paired.of729_212 Row314FootRank.CompanionBook.of81_28 0 1 (by decide) (by decide) ((450117306449496155482214194-(Row314JointCheap.book729_212[0]'(by decide)).form.constant)/(Row314JointCheap.book729_212[0]'(by decide)).form.slope) (8470099685326704036789878784/(Row314JointCheap.book729_212[0]'(by decide)).form.slope) 450117306449496155482214194 8470099685326704036789878784 (by decide) (by decide)
  · exact NativeProfileFlow.called Row314FootCallerCheap.Paired.of729_212 Row314FootRank.CompanionBook.of81_28 0 1 (by decide) (by decide) ((66684045399925356351442738-(Row314JointCheap.book729_212[0]'(by decide)).form.constant)/(Row314JointCheap.book729_212[0]'(by decide)).form.slope) (1254829583011363561005907968/(Row314JointCheap.book729_212[0]'(by decide)).form.slope) 66684045399925356351442738 1254829583011363561005907968 (by decide) (by decide)
  · exact NativeProfileFlow.called Row314FootCallerCheap.Paired.of729_212 Row314FootRank.CompanionBook.of81_28 0 1 (by decide) (by decide) ((118549414044311744616320818-(Row314JointCheap.book729_212[0]'(by decide)).form.constant)/(Row314JointCheap.book729_212[0]'(by decide)).form.slope) (2230808147575757441788280832/(Row314JointCheap.book729_212[0]'(by decide)).form.slope) 118549414044311744616320818 2230808147575757441788280832 (by decide) (by decide)
  · exact NativeProfileFlow.called Row314FootCallerCheap.Paired.of729_212 Row314FootRank.CompanionBook.of81_28 0 1 (by decide) (by decide) ((1066944726398805701502947122-(Row314JointCheap.book729_212[0]'(by decide)).form.constant)/(Row314JointCheap.book729_212[0]'(by decide)).form.slope) (20077273328181816976094527488/(Row314JointCheap.book729_212[0]'(by decide)).form.slope) 1066944726398805701502947122 20077273328181816976094527488 (by decide) (by decide)
  · exact NativeProfileFlow.called Row314FootCallerCheap.Paired.of729_212 Row314FootRank.CompanionBook.of81_28 0 1 (by decide) (by decide) ((237098828088623489264897842-(Row314JointCheap.book729_212[0]'(by decide)).form.constant)/(Row314JointCheap.book729_212[0]'(by decide)).form.slope) (4461616295151514883576561664/(Row314JointCheap.book729_212[0]'(by decide)).form.slope) 237098828088623489264897842 4461616295151514883576561664 (by decide) (by decide)
  · exact NativeProfileFlow.called Row314FootCallerCheap.Paired.of729_212 Row314FootRank.CompanionBook.of81_28 0 1 (by decide) (by decide) ((316131770784831318728625970-(Row314JointCheap.book729_212[0]'(by decide)).form.constant)/(Row314JointCheap.book729_212[0]'(by decide)).form.slope) (5948821726868686511435415552/(Row314JointCheap.book729_212[0]'(by decide)).form.slope) 316131770784831318728625970 5948821726868686511435415552 (by decide) (by decide)
  · exact NativeProfileFlow.called Row314FootCallerCheap.Paired.of729_212 Row314FootRank.CompanionBook.of81_28 0 1 (by decide) (by decide) ((948395312354493959270289202-(Row314JointCheap.book729_212[0]'(by decide)).form.constant)/(Row314JointCheap.book729_212[0]'(by decide)).form.slope) (17846465180606059534306246656/(Row314JointCheap.book729_212[0]'(by decide)).form.slope) 948395312354493959270289202 17846465180606059534306246656 (by decide) (by decide)
  · exact NativeProfileFlow.called Row314FootCallerCheap.Paired.of729_212 Row314FootRank.CompanionBook.of81_28 0 1 (by decide) (by decide) ((187337345650270411185966898-(Row314JointCheap.book729_212[0]'(by decide)).form.constant)/(Row314JointCheap.book729_212[0]'(by decide)).form.slope) (3525227689996258673443209216/(Row314JointCheap.book729_212[0]'(by decide)).form.slope) 187337345650270411185966898 3525227689996258673443209216 (by decide) (by decide)
  · exact NativeProfileFlow.called Row314FootCallerCheap.Paired.of729_212 Row314FootRank.CompanionBook.of81_28 0 1 (by decide) (by decide) ((41630521255615646938681138-(Row314JointCheap.book729_212[0]'(by decide)).form.constant)/(Row314JointCheap.book729_212[0]'(by decide)).form.slope) (783383931110279705209602048/(Row314JointCheap.book729_212[0]'(by decide)).form.slope) 41630521255615646938681138 783383931110279705209602048 (by decide) (by decide)
  · exact NativeProfileFlow.called Row314FootCallerCheap.Paired.of729_212 Row314FootRank.CompanionBook.of81_28 0 1 (by decide) (by decide) ((249783127533693880887398194-(Row314JointCheap.book729_212[0]'(by decide)).form.constant)/(Row314JointCheap.book729_212[0]'(by decide)).form.slope) (4700303586661678231257612288/(Row314JointCheap.book729_212[0]'(by decide)).form.slope) 249783127533693880887398194 4700303586661678231257612288 (by decide) (by decide)
  · exact NativeProfileFlow.called Row314FootCallerCheap.Paired.of729_212 Row314FootRank.CompanionBook.of81_28 0 1 (by decide) (by decide) ((499566255067387763317002034-(Row314JointCheap.book729_212[0]'(by decide)).form.constant)/(Row314JointCheap.book729_212[0]'(by decide)).form.slope) (9400607173323356462515224576/(Row314JointCheap.book729_212[0]'(by decide)).form.slope) 499566255067387763317002034 9400607173323356462515224576 (by decide) (by decide)
  · exact NativeProfileFlow.called Row314FootCallerCheap.Paired.of729_212 Row314FootRank.CompanionBook.of81_28 0 1 (by decide) (by decide) ((111014723348308391990906674-(Row314JointCheap.book729_212[0]'(by decide)).form.constant)/(Row314JointCheap.book729_212[0]'(by decide)).form.slope) (2089023816294079213892272128/(Row314JointCheap.book729_212[0]'(by decide)).form.slope) 111014723348308391990906674 2089023816294079213892272128 (by decide) (by decide)
  · exact NativeProfileFlow.called Row314FootCallerCheap.Paired.of729_212 Row314FootRank.CompanionBook.of81_28 0 1 (by decide) (by decide) ((333044170044925175433252658-(Row314JointCheap.book729_212[0]'(by decide)).form.constant)/(Row314JointCheap.book729_212[0]'(by decide)).form.slope) (6267071448882237641676816384/(Row314JointCheap.book729_212[0]'(by decide)).form.slope) 333044170044925175433252658 6267071448882237641676816384 (by decide) (by decide)
  · exact NativeProfileFlow.called Row314FootCallerCheap.Paired.of729_212 Row314FootRank.CompanionBook.of81_28 0 1 (by decide) (by decide) ((444058893393233566550445874-(Row314JointCheap.book729_212[0]'(by decide)).form.constant)/(Row314JointCheap.book729_212[0]'(by decide)).form.slope) (8356095265176316855569088512/(Row314JointCheap.book729_212[0]'(by decide)).form.slope) 444058893393233566550445874 8356095265176316855569088512 (by decide) (by decide)
  · exact NativeProfileFlow.called Row314FootCallerCheap.Paired.of729_212 Row314FootRank.CompanionBook.of81_28 0 1 (by decide) (by decide) ((444058893393233566852435762-(Row314JointCheap.book729_212[0]'(by decide)).form.constant)/(Row314JointCheap.book729_212[0]'(by decide)).form.slope) (8356095265176316855569088512/(Row314JointCheap.book729_212[0]'(by decide)).form.slope) 444058893393233566852435762 8356095265176316855569088512 (by decide) (by decide)
  · exact NativeProfileFlow.called Row314FootCallerCheap.Paired.of729_212 Row314FootRank.CompanionBook.of81_28 0 1 (by decide) (by decide) ((592078524524311439090110258-(Row314JointCheap.book729_212[0]'(by decide)).form.constant)/(Row314JointCheap.book729_212[0]'(by decide)).form.slope) (11141460353568422474092118016/(Row314JointCheap.book729_212[0]'(by decide)).form.slope) 592078524524311439090110258 11141460353568422474092118016 (by decide) (by decide)
  · exact NativeProfileFlow.called Row314FootCallerCheap.Paired.of729_220 Row314FootRank.CompanionBook.of2187_20 0 12 (by decide) (by decide) ((749349382601081645187169330-(Row314JointCheap.book729_220[0]'(by decide)).form.constant)/(Row314JointCheap.book729_220[0]'(by decide)).form.slope) (14100910759985034693772836864/(Row314JointCheap.book729_220[0]'(by decide)).form.slope) 749349382601081645187169330 14100910759985034693772836864 (by decide) (by decide)
end CollatzConjecture.SupportedRep217W0C4
