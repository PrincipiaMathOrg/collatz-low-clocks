import Collatz.Community.Ledger.NativeProfileFlow
import Collatz.Community.Ledger.Row314JointInteriorCore
import Collatz.Community.Ledger.Row314FootData

set_option maxHeartbeats 32000000
set_option maxRecDepth 60000

namespace CollatzConjecture.SupportedRep217W1
open CollatzConjecture.NativeUpperPathAPI (Form Tree)

/-- Buyer form: v = 217+256*1+4096*t, i.e. w = 1+16*t. -/
def buyer : Form := ⟨2309079907117866322,19967499960663932928,34⟩
def pool : List Form := [
  ⟨1547849539606779508319658802,13384848885454544650729684992,76⟩,
  ⟨1288419796622337827872911922,11141460353568422474092118016,90⟩,
  ⟨815328152550073156618307890,7050455379992517346886418432,83⟩,
  ⟨773924769803389754273199922,6692424442727272325364842496,75⟩,
  ⟨483157423733376685473036082,4178047632588158427784544256,87⟩,
  ⟨101916019068759144619402546,881306922499064668360802304,80⟩,
  ⟨1547849539606779508563527986,13384848885454544650729684992,76⟩,
  ⟨2831000529687754027977010,24480747847196240787800064,78⟩,
  ⟨2174208406800195084514380082,18801214346646712925030449152,86⟩,
  ⟨2174208406800195084665375026,18801214346646712925030449152,86⟩,
  ⟨1449472271200130056293075250,12534142897764475283353632768,87⟩,
  ⟨1222992228825109734995300914,10575683069988776020329627648,82⟩,
  ⟨483157423733376685550899762,4178047632588158427784544256,87⟩,
  ⟨1958997073564830315251648818,16940199370653408073579757568,70⟩,
  ⟨580443577352542315645896754,5019318332045454244023631872,73⟩,
  ⟨1741330732057626946916452402,15057954996136362732070895616,73⟩,
  ⟨1834488343237664602700515378,15863524604983164030494441472,81⟩,
  ⟨697318782533574853449781810,6029983076760905510566232064,59⟩,
  ⟨163249756130402526271672882,1411683280887784006131646464,68⟩,
  ⟨1630656305100146313303724594,14100910759985034693772836864,84⟩,
  ⟨18138861792266947365791026,156853697876420445125738496,68⟩,
  ⟨1834488343237664601702961714,15863524604983164030494441472,81⟩,
  ⟨3023143632044491227254578,26142282979403407520956416,67⟩,
  ⟨435332683014406738619387698,3764488749034090683017723904,71⟩,
  ⟨257974923267796584728088370,2230808147575757441788280832,75⟩,
  ⟨407664076275036578276167474,3525227689996258673443209216,82⟩,
  ⟨90592016950008128514281266,783383931110279705209602048,83⟩,
  ⟨1087104203400097542224203570,9400607173323356462515224576,85⟩,
  ⟨966314847466753370023513906,8356095265176316855569088512,88⟩,
  ⟨1834488343237664602513439794,15863524604983164030494441472,81⟩,
  ⟨181184033900016257067613234,1566767862220559410419204096,84⟩,
  ⟨1958997073564830315315077938,16940199370653408073579757568,70⟩,
  ⟨122437317097801894705025842,1058762460665838004598734848,66⟩,
  ⟨1288419796622337827979363634,11141460353568422474092118016,90⟩,
  ⟨2174208406800195084503975218,18801214346646712925030449152,86⟩,
  ⟨235916710807312834463026,2040062320599686732316672,76⟩,
  ⟨1741330732057626947118662962,15057954996136362732070895616,73⟩,
  ⟨229311042904708075303699762,1982940575622895503811805184,78⟩,
  ⟨734623902586811368196423218,6352574763995028027592409088,67⟩]
def tree : Tree := (NativeUpperPathAPI.Tree.fork ((NativeUpperPathAPI.Tree.fork (NativeUpperPathAPI.Tree.done [15,70,40,73,67,33,3,68,28]) (NativeUpperPathAPI.Tree.done [10,24,50,28]))) ((NativeUpperPathAPI.Tree.fork ((NativeUpperPathAPI.Tree.fork ((NativeUpperPathAPI.Tree.fork ((NativeUpperPathAPI.Tree.fork (NativeUpperPathAPI.Tree.done [15,50,3,68,28]) (NativeUpperPathAPI.Tree.done [15,70,40,73,67,33,3,68,28]))) ((NativeUpperPathAPI.Tree.fork ((NativeUpperPathAPI.Tree.fork ((NativeUpperPathAPI.Tree.fork (NativeUpperPathAPI.Tree.done [15,24,50,34,62,28]) ((NativeUpperPathAPI.Tree.fork (NativeUpperPathAPI.Tree.done [47,36,22,28]) (NativeUpperPathAPI.Tree.done [15,24,70,40,73,67,33,3,68,17]))))) ((NativeUpperPathAPI.Tree.fork ((NativeUpperPathAPI.Tree.fork ((NativeUpperPathAPI.Tree.fork (NativeUpperPathAPI.Tree.done [15,24,56,36,77,75,28]) (NativeUpperPathAPI.Tree.done [15,24,56,42,77,75,28]))) ((NativeUpperPathAPI.Tree.fork (NativeUpperPathAPI.Tree.done [15,24,50,34,62,28]) (NativeUpperPathAPI.Tree.done [15,24,53,1,26,77,75,28]))))) (NativeUpperPathAPI.Tree.done [15,24,56,36,22,28]))))) (NativeUpperPathAPI.Tree.done [15,60,4,77,75,28]))))) ((NativeUpperPathAPI.Tree.fork ((NativeUpperPathAPI.Tree.fork ((NativeUpperPathAPI.Tree.fork (NativeUpperPathAPI.Tree.done [10,24,56,36,22,28]) (NativeUpperPathAPI.Tree.done [10,24,70,40,73,67,33,3,68,28]))) ((NativeUpperPathAPI.Tree.fork (NativeUpperPathAPI.Tree.done [10,24,70,18]) (NativeUpperPathAPI.Tree.done [10,24,53,39]))))) ((NativeUpperPathAPI.Tree.fork ((NativeUpperPathAPI.Tree.fork (NativeUpperPathAPI.Tree.done [10,24,49,30,65,28]) ((NativeUpperPathAPI.Tree.fork ((NativeUpperPathAPI.Tree.fork (NativeUpperPathAPI.Tree.done [10,60,4,77,75,28]) (NativeUpperPathAPI.Tree.done [10,24,56,36,65,28]))) (NativeUpperPathAPI.Tree.done [10,60,4,75,28]))))) (NativeUpperPathAPI.Tree.done [10,24,50,3,68,28]))))))) ((NativeUpperPathAPI.Tree.fork ((NativeUpperPathAPI.Tree.fork ((NativeUpperPathAPI.Tree.fork ((NativeUpperPathAPI.Tree.fork ((NativeUpperPathAPI.Tree.fork ((NativeUpperPathAPI.Tree.fork ((NativeUpperPathAPI.Tree.fork (NativeUpperPathAPI.Tree.done [10,60,20,22,28]) ((NativeUpperPathAPI.Tree.fork ((NativeUpperPathAPI.Tree.fork (NativeUpperPathAPI.Tree.done [10,24,70,40,73,13]) (NativeUpperPathAPI.Tree.done [10,24,56,4,65]))) (NativeUpperPathAPI.Tree.done [10,24,70,18]))))) ((NativeUpperPathAPI.Tree.fork (NativeUpperPathAPI.Tree.done [10,24,70,18]) ((NativeUpperPathAPI.Tree.fork (NativeUpperPathAPI.Tree.done [10,24,56,20,22,28]) (NativeUpperPathAPI.Tree.done [10,24,70,40,73,67]))))))) (NativeUpperPathAPI.Tree.done [10,24,8]))) (NativeUpperPathAPI.Tree.done [10,24,49,55,65,28]))) ((NativeUpperPathAPI.Tree.fork (NativeUpperPathAPI.Tree.done [15,24,53,1,22,28]) ((NativeUpperPathAPI.Tree.fork (NativeUpperPathAPI.Tree.done [15,24,49,55,65,28]) ((NativeUpperPathAPI.Tree.fork ((NativeUpperPathAPI.Tree.fork ((NativeUpperPathAPI.Tree.fork (NativeUpperPathAPI.Tree.done [15,60,32,66,72,41,4]) (NativeUpperPathAPI.Tree.done [15,60,32,66,72,7]))) (NativeUpperPathAPI.Tree.done [15,24,70,40]))) (NativeUpperPathAPI.Tree.done [15,24,53,1,59,65,28]))))))))) ((NativeUpperPathAPI.Tree.fork (NativeUpperPathAPI.Tree.done [10,24,49,55,65,28]) ((NativeUpperPathAPI.Tree.fork ((NativeUpperPathAPI.Tree.fork ((NativeUpperPathAPI.Tree.fork (NativeUpperPathAPI.Tree.done [15,24,8]) (NativeUpperPathAPI.Tree.done [10,24,53,1,22]))) ((NativeUpperPathAPI.Tree.fork (NativeUpperPathAPI.Tree.done [10,24,70,40,73,67,68,65,28]) (NativeUpperPathAPI.Tree.done [10,24,56,20,44,65,28]))))) ((NativeUpperPathAPI.Tree.fork (NativeUpperPathAPI.Tree.done [15,24,53,1,22,28]) (NativeUpperPathAPI.Tree.done [10,24,70,40,73,67,33,3,68,65,28]))))))))) (NativeUpperPathAPI.Tree.done [10,24,50,3,68,28]))))))
theorem tree_ok : NativeUpperPathAPI.verify pool.toArray buyer (NativeUpperPathAPI.upper buyer) 0 0 tree = true := by decide +kernel
theorem ready_all {f : Form} (hf : f ∈ pool) : NativeProfileFlow.Ready 2309079907117866322 19967499960663932928 f.a f.s := by
  unfold pool at hf
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hf
  rcases hf with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact NativeProfileFlow.from127 Row314FootRank.CompanionBook.of243_104 12 (by decide) 18661380444719081649301 161372117156811157536768 1547849539606779508319658802 13384848885454544650729684992 (by decide) (by decide)
  · exact NativeProfileFlow.interior Row314JointInterior.PathData.b124416_37554Path 0 (by decide) 1288419796622337827872911922 11141460353568422474092118016 (by decide) (by decide)
  · exact NativeProfileFlow.interior Row314JointInterior.PathData.b124416_46258Path 0 (by decide) 815328152550073156618307890 7050455379992517346886418432 (by decide) (by decide)
  · exact NativeProfileFlow.interior Row314JointInterior.PathData.b124416_60594Path 0 (by decide) 773924769803389754273199922 6692424442727272325364842496 (by decide) (by decide)
  · exact NativeProfileFlow.interior Row314JointInterior.PathData.b124416_60594Path 0 (by decide) 483157423733376685473036082 4178047632588158427784544256 (by decide) (by decide)
  · exact NativeProfileFlow.interior Row314JointInterior.PathData.b124416_77490Path 1 (by decide) 101916019068759144619402546 881306922499064668360802304 (by decide) (by decide)
  · exact NativeProfileFlow.interior Row314JointInterior.PathData.b41472_100Path 0 (by decide) 1547849539606779508563527986 13384848885454544650729684992 (by decide) (by decide)
  · exact NativeProfileFlow.interior Row314JointInterior.PathData.b41472_100Path 0 (by decide) 2831000529687754027977010 24480747847196240787800064 (by decide) (by decide)
  · exact NativeProfileFlow.interior Row314JointInterior.PathData.b41472_100Path 0 (by decide) 2174208406800195084514380082 18801214346646712925030449152 (by decide) (by decide)
  · exact NativeProfileFlow.interior Row314JointInterior.PathData.b41472_10468Path 0 (by decide) 2174208406800195084665375026 18801214346646712925030449152 (by decide) (by decide)
  · exact NativeProfileFlow.interior Row314JointInterior.PathData.b41472_10468Path 0 (by decide) 1449472271200130056293075250 12534142897764475283353632768 (by decide) (by decide)
  · exact NativeProfileFlow.interior Row314JointInterior.PathData.b41472_12772Path 0 (by decide) 1222992228825109734995300914 10575683069988776020329627648 (by decide) (by decide)
  · exact NativeProfileFlow.interior Row314JointInterior.PathData.b41472_12772Path 0 (by decide) 483157423733376685550899762 4178047632588158427784544256 (by decide) (by decide)
  · exact NativeProfileFlow.interior Row314JointInterior.PathData.b41472_18610Path 0 (by decide) 1958997073564830315251648818 16940199370653408073579757568 (by decide) (by decide)
  · exact NativeProfileFlow.interior Row314JointInterior.PathData.b41472_22194Path 0 (by decide) 580443577352542315645896754 5019318332045454244023631872 (by decide) (by decide)
  · exact NativeProfileFlow.interior Row314JointInterior.PathData.b41472_22194Path 0 (by decide) 1741330732057626946916452402 15057954996136362732070895616 (by decide) (by decide)
  · exact NativeProfileFlow.interior Row314JointInterior.PathData.b41472_22194Path 0 (by decide) 1834488343237664602700515378 15863524604983164030494441472 (by decide) (by decide)
  · exact NativeProfileFlow.interior Row314JointInterior.PathData.b41472_23140Path 0 (by decide) 697318782533574853449781810 6029983076760905510566232064 (by decide) (by decide)
  · exact NativeProfileFlow.interior Row314JointInterior.PathData.b41472_23140Path 0 (by decide) 163249756130402526271672882 1411683280887784006131646464 (by decide) (by decide)
  · exact NativeProfileFlow.interior Row314JointInterior.PathData.b41472_2404Path 0 (by decide) 1630656305100146313303724594 14100910759985034693772836864 (by decide) (by decide)
  · exact NativeProfileFlow.interior Row314JointInterior.PathData.b41472_28338Path 0 (by decide) 18138861792266947365791026 156853697876420445125738496 (by decide) (by decide)
  · exact NativeProfileFlow.interior Row314JointInterior.PathData.b41472_33508Path 0 (by decide) 1834488343237664601702961714 15863524604983164030494441472 (by decide) (by decide)
  · exact NativeProfileFlow.called Row314FootCallerCheap.Paired.of729_212 Row314FootRank.CompanionBook.of81_28 0 1 (by decide) (by decide) ((3023143632044491227254578-(Row314JointCheap.book729_212[0]'(by decide)).form.constant)/(Row314JointCheap.book729_212[0]'(by decide)).form.slope) (26142282979403407520956416/(Row314JointCheap.book729_212[0]'(by decide)).form.slope) 3023143632044491227254578 26142282979403407520956416 (by decide) (by decide)
  · exact NativeProfileFlow.called Row314FootCallerCheap.Paired.of729_212 Row314FootRank.CompanionBook.of81_28 0 1 (by decide) (by decide) ((435332683014406738619387698-(Row314JointCheap.book729_212[0]'(by decide)).form.constant)/(Row314JointCheap.book729_212[0]'(by decide)).form.slope) (3764488749034090683017723904/(Row314JointCheap.book729_212[0]'(by decide)).form.slope) 435332683014406738619387698 3764488749034090683017723904 (by decide) (by decide)
  · exact NativeProfileFlow.called Row314FootCallerCheap.Paired.of729_212 Row314FootRank.CompanionBook.of81_28 0 1 (by decide) (by decide) ((257974923267796584728088370-(Row314JointCheap.book729_212[0]'(by decide)).form.constant)/(Row314JointCheap.book729_212[0]'(by decide)).form.slope) (2230808147575757441788280832/(Row314JointCheap.book729_212[0]'(by decide)).form.slope) 257974923267796584728088370 2230808147575757441788280832 (by decide) (by decide)
  · exact NativeProfileFlow.called Row314FootCallerCheap.Paired.of729_212 Row314FootRank.CompanionBook.of81_28 0 1 (by decide) (by decide) ((407664076275036578276167474-(Row314JointCheap.book729_212[0]'(by decide)).form.constant)/(Row314JointCheap.book729_212[0]'(by decide)).form.slope) (3525227689996258673443209216/(Row314JointCheap.book729_212[0]'(by decide)).form.slope) 407664076275036578276167474 3525227689996258673443209216 (by decide) (by decide)
  · exact NativeProfileFlow.called Row314FootCallerCheap.Paired.of729_212 Row314FootRank.CompanionBook.of81_28 0 1 (by decide) (by decide) ((90592016950008128514281266-(Row314JointCheap.book729_212[0]'(by decide)).form.constant)/(Row314JointCheap.book729_212[0]'(by decide)).form.slope) (783383931110279705209602048/(Row314JointCheap.book729_212[0]'(by decide)).form.slope) 90592016950008128514281266 783383931110279705209602048 (by decide) (by decide)
  · exact NativeProfileFlow.called Row314FootCallerCheap.Paired.of729_212 Row314FootRank.CompanionBook.of81_28 0 1 (by decide) (by decide) ((1087104203400097542224203570-(Row314JointCheap.book729_212[0]'(by decide)).form.constant)/(Row314JointCheap.book729_212[0]'(by decide)).form.slope) (9400607173323356462515224576/(Row314JointCheap.book729_212[0]'(by decide)).form.slope) 1087104203400097542224203570 9400607173323356462515224576 (by decide) (by decide)
  · exact NativeProfileFlow.called Row314FootCallerCheap.Paired.of729_212 Row314FootRank.CompanionBook.of81_28 0 1 (by decide) (by decide) ((966314847466753370023513906-(Row314JointCheap.book729_212[0]'(by decide)).form.constant)/(Row314JointCheap.book729_212[0]'(by decide)).form.slope) (8356095265176316855569088512/(Row314JointCheap.book729_212[0]'(by decide)).form.slope) 966314847466753370023513906 8356095265176316855569088512 (by decide) (by decide)
  · exact NativeProfileFlow.called Row314FootCallerCheap.Paired.of729_220 Row314FootRank.CompanionBook.of81_64 0 0 (by decide) (by decide) ((1834488343237664602513439794-(Row314JointCheap.book729_220[0]'(by decide)).form.constant)/(Row314JointCheap.book729_220[0]'(by decide)).form.slope) (15863524604983164030494441472/(Row314JointCheap.book729_220[0]'(by decide)).form.slope) 1834488343237664602513439794 15863524604983164030494441472 (by decide) (by decide)
  · exact NativeProfileFlow.called Row314FootCallerCheap.Paired.of729_220 Row314FootRank.CompanionBook.of81_64 0 0 (by decide) (by decide) ((181184033900016257067613234-(Row314JointCheap.book729_220[0]'(by decide)).form.constant)/(Row314JointCheap.book729_220[0]'(by decide)).form.slope) (1566767862220559410419204096/(Row314JointCheap.book729_220[0]'(by decide)).form.slope) 181184033900016257067613234 1566767862220559410419204096 (by decide) (by decide)
  · exact NativeProfileFlow.called Row314FootCallerCheap.Paired.of729_548 Row314FootRank.CompanionBook.of81_28 0 0 (by decide) (by decide) ((1958997073564830315315077938-(Row314JointCheap.book729_548[0]'(by decide)).form.constant)/(Row314JointCheap.book729_548[0]'(by decide)).form.slope) (16940199370653408073579757568/(Row314JointCheap.book729_548[0]'(by decide)).form.slope) 1958997073564830315315077938 16940199370653408073579757568 (by decide) (by decide)
  · exact NativeProfileFlow.called Row314FootCallerCheap.Paired.of729_656 Row314FootRank.CompanionBook.of81_28 0 0 (by decide) (by decide) ((122437317097801894705025842-(Row314JointCheap.book729_656[0]'(by decide)).form.constant)/(Row314JointCheap.book729_656[0]'(by decide)).form.slope) (1058762460665838004598734848/(Row314JointCheap.book729_656[0]'(by decide)).form.slope) 122437317097801894705025842 1058762460665838004598734848 (by decide) (by decide)
  · exact NativeProfileFlow.called Row314FootCallerCheap.Paired.of729_76 Row314FootRank.CompanionBook.of2187_20 0 12 (by decide) (by decide) ((1288419796622337827979363634-(Row314JointCheap.book729_76[0]'(by decide)).form.constant)/(Row314JointCheap.book729_76[0]'(by decide)).form.slope) (11141460353568422474092118016/(Row314JointCheap.book729_76[0]'(by decide)).form.slope) 1288419796622337827979363634 11141460353568422474092118016 (by decide) (by decide)
  · exact NativeProfileFlow.called Row314FootCallerCheap.Paired.of729_76 Row314FootRank.CompanionBook.of2187_492 0 15 (by decide) (by decide) ((2174208406800195084503975218-(Row314JointCheap.book729_76[0]'(by decide)).form.constant)/(Row314JointCheap.book729_76[0]'(by decide)).form.slope) (18801214346646712925030449152/(Row314JointCheap.book729_76[0]'(by decide)).form.slope) 2174208406800195084503975218 18801214346646712925030449152 (by decide) (by decide)
  · exact NativeProfileFlow.called Row314FootCallerCheap.Paired.of729_76 Row314FootRank.CompanionBook.of81_28 0 0 (by decide) (by decide) ((235916710807312834463026-(Row314JointCheap.book729_76[0]'(by decide)).form.constant)/(Row314JointCheap.book729_76[0]'(by decide)).form.slope) (2040062320599686732316672/(Row314JointCheap.book729_76[0]'(by decide)).form.slope) 235916710807312834463026 2040062320599686732316672 (by decide) (by decide)
  · exact NativeProfileFlow.called Row314FootCallerCheap.Paired.of729_76 Row314FootRank.CompanionBook.of81_64 0 0 (by decide) (by decide) ((1741330732057626947118662962-(Row314JointCheap.book729_76[0]'(by decide)).form.constant)/(Row314JointCheap.book729_76[0]'(by decide)).form.slope) (15057954996136362732070895616/(Row314JointCheap.book729_76[0]'(by decide)).form.slope) 1741330732057626947118662962 15057954996136362732070895616 (by decide) (by decide)
  · exact NativeProfileFlow.called Row314FootCallerCheap.Paired.of729_76 Row314FootRank.CompanionBook.of81_64 0 0 (by decide) (by decide) ((229311042904708075303699762-(Row314JointCheap.book729_76[0]'(by decide)).form.constant)/(Row314JointCheap.book729_76[0]'(by decide)).form.slope) (1982940575622895503811805184/(Row314JointCheap.book729_76[0]'(by decide)).form.slope) 229311042904708075303699762 1982940575622895503811805184 (by decide) (by decide)
  · exact NativeProfileFlow.called Row314FootCallerCheap.Paired.of729_76 Row314FootRank.CompanionBook.of81_28 15 0 (by decide) (by decide) ((734623902586811368196423218-(Row314JointCheap.book729_76[15]'(by decide)).form.constant)/(Row314JointCheap.book729_76[15]'(by decide)).form.slope) (6352574763995028027592409088/(Row314JointCheap.book729_76[15]'(by decide)).form.slope) 734623902586811368196423218 6352574763995028027592409088 (by decide) (by decide)
theorem supported : NativeProfileFlow.Supported (3262650918149458 + 4874877920083968 * (217 + 256 * 1)) := by
  have h := NativeProfileFlow.assemble (b := buyer) (fs := pool) (by decide) ready_all
    (fun {P H} inv fund => NativeUpperPathAPI.sound inv fund tree_ok) 0
  have e : (3262650918149458 + 4874877920083968 * (217 + 256 * 1) : ℕ) = NativeUpperPathAPI.value buyer 0 := by
    simp [buyer, NativeUpperPathAPI.value]
  rw [e]
  exact h
#print axioms supported
end CollatzConjecture.SupportedRep217W1
