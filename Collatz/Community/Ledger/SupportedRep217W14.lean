import Collatz.Community.Ledger.NativeProfileFlow
import Collatz.Community.Ledger.Row314JointInteriorCore
import Collatz.Community.Ledger.Row314FootData

set_option maxHeartbeats 32000000
set_option maxRecDepth 60000

namespace CollatzConjecture.SupportedRep217W14
open CollatzConjecture.NativeUpperPathAPI (Form Tree)

/-- Buyer form: v = 217+256*14+4096*t, i.e. w = 14+16*t. -/
def buyer : Form := ⟨18532673625157311826,19967499960663932928,34⟩
def pool : List Form := [
  ⟨12423039259038597037037527858,13384848885454544650729684992,76⟩,
  ⟨10340856333896681088072757810,11141460353568422474092118016,90⟩,
  ⟨3930727265555181093844973362,4235049842663352018394939392,68⟩,
  ⟨15511284500845021632224708914,16712190530352633711138177024,89⟩,
  ⟨17450195063450649336252614962,18801214346646712925030449152,86⟩,
  ⟨11633463375633766224017901874,12534142897764475283353632768,87⟩,
  ⟨1552879907379824629654524466,1673106110681818081341210624,73⟩,
  ⟨6211519629519298518709998130,6692424442727272325364842496,75⟩,
  ⟨12423039259038597037047976498,13384848885454544650729684992,76⟩,
  ⟨1840450260598310672158986802,1982940575622895503811805184,78⟩,
  ⟨13087646297587987002296144434,14100910759985034693772836864,84⟩,
  ⟨4362548765862662334215244082,4700303586661678231257612288,84⟩,
  ⟨4658639722139473888915097650,5019318332045454244023631872,73⟩,
  ⟨1035253271586549753117280306,1115404073787878720894140416,74⟩,
  ⟨145582491316858559030453554,156853697876420445125738496,68⟩,
  ⟨5816731687816883110835479858,6267071448882237641676816384,86⟩,
  ⟨17450195063450649336512865586,18801214346646712925030449152,86⟩,
  ⟨7755642250422510815920350514,8356095265176316855569088512,88⟩,
  ⟨5170428166948340544084469042,5570730176784211237046059008,89⟩,
  ⟨1164659930534868472231612210,1254829583011363561005907968,71⟩,
  ⟨7755642250422510816161659954,8356095265176316855569088512,88⟩,
  ⟨4141013086346199012401183794,4461616295151514883576561664,76⟩,
  ⟨1454182921954220778033216562,1566767862220559410419204096,84⟩,
  ⟨484727640651406926024707890,522255954073519803473068032,84⟩,
  ⟨15511284500845021632429723442,16712190530352633711138177024,89⟩,
  ⟨3877821125211255407960297266,4178047632588158427784544256,87⟩,
  ⟨19631469446381980503117890866,21151366139977552040659255296,83⟩,
  ⟨1893467346294558304470322,2040062320599686732316672,76⟩,
  ⟨9815734723190990251542676786,10575683069988776020329627648,82⟩,
  ⟨11792181796665543281620256050,12705149527990056055184818176,68⟩,
  ⟨14723602084786485377679459634,15863524604983164030494441472,81⟩]
def tree : Tree := (NativeUpperPathAPI.Tree.fork ((NativeUpperPathAPI.Tree.fork ((NativeUpperPathAPI.Tree.fork (NativeUpperPathAPI.Tree.done [47,22,42,57,24]) ((NativeUpperPathAPI.Tree.fork (NativeUpperPathAPI.Tree.done [47,22,40,8]) (NativeUpperPathAPI.Tree.done [47,22,42,10,19,53,38,2]))))) ((NativeUpperPathAPI.Tree.fork ((NativeUpperPathAPI.Tree.fork ((NativeUpperPathAPI.Tree.fork (NativeUpperPathAPI.Tree.done [47,22,40,57,24]) ((NativeUpperPathAPI.Tree.fork ((NativeUpperPathAPI.Tree.fork ((NativeUpperPathAPI.Tree.fork (NativeUpperPathAPI.Tree.done [47,22,40,48]) (NativeUpperPathAPI.Tree.done [47,22,40,43,16,1,2]))) (NativeUpperPathAPI.Tree.done [47,22,40,43,50,34]))) ((NativeUpperPathAPI.Tree.fork ((NativeUpperPathAPI.Tree.fork ((NativeUpperPathAPI.Tree.fork (NativeUpperPathAPI.Tree.done [47,22,40,10,19,9,61,33,14,59,26]) ((NativeUpperPathAPI.Tree.fork (NativeUpperPathAPI.Tree.done [47,22,40,43,16,9]) (NativeUpperPathAPI.Tree.done [47,22,40,10,19]))))) ((NativeUpperPathAPI.Tree.fork (NativeUpperPathAPI.Tree.done [47,22,43,50,34]) (NativeUpperPathAPI.Tree.done [47,22,43,50,34,8]))))) (NativeUpperPathAPI.Tree.done [47,43,28,9,20,5]))))))) (NativeUpperPathAPI.Tree.done [47,22,45,37]))) (NativeUpperPathAPI.Tree.done [47,22,40,43,12,7]))))) ((NativeUpperPathAPI.Tree.fork (NativeUpperPathAPI.Tree.done [47,22,45,31,54,12,7]) (NativeUpperPathAPI.Tree.done [47,22,45,31,54,42,57,24]))))
theorem tree_ok : NativeUpperPathAPI.verify pool.toArray buyer (NativeUpperPathAPI.upper buyer) 0 0 tree = true := by decide +kernel
theorem ready_all {f : Form} (hf : f ∈ pool) : NativeProfileFlow.Ready 18532673625157311826 19967499960663932928 f.a f.s := by
  unfold pool at hf
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hf
  rcases hf with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact NativeProfileFlow.from127 Row314FootRank.CompanionBook.of243_104 12 (by decide) 149776225634628147147925 161372117156811157536768 12423039259038597037037527858 13384848885454544650729684992 (by decide) (by decide)
  · exact NativeProfileFlow.interior Row314JointInterior.PathData.b124416_37554Path 0 (by decide) 10340856333896681088072757810 11141460353568422474092118016 (by decide) (by decide)
  · exact NativeProfileFlow.interior Row314JointInterior.PathData.b124416_60594Path 0 (by decide) 3930727265555181093844973362 4235049842663352018394939392 (by decide) (by decide)
  · exact NativeProfileFlow.interior Row314JointInterior.PathData.b41472_100Path 0 (by decide) 15511284500845021632224708914 16712190530352633711138177024 (by decide) (by decide)
  · exact NativeProfileFlow.interior Row314JointInterior.PathData.b41472_10468Path 0 (by decide) 17450195063450649336252614962 18801214346646712925030449152 (by decide) (by decide)
  · exact NativeProfileFlow.interior Row314JointInterior.PathData.b41472_10468Path 0 (by decide) 11633463375633766224017901874 12534142897764475283353632768 (by decide) (by decide)
  · exact NativeProfileFlow.interior Row314JointInterior.PathData.b41472_12772Path 0 (by decide) 1552879907379824629654524466 1673106110681818081341210624 (by decide) (by decide)
  · exact NativeProfileFlow.interior Row314JointInterior.PathData.b41472_12772Path 0 (by decide) 6211519629519298518709998130 6692424442727272325364842496 (by decide) (by decide)
  · exact NativeProfileFlow.interior Row314JointInterior.PathData.b41472_12772Path 0 (by decide) 12423039259038597037047976498 13384848885454544650729684992 (by decide) (by decide)
  · exact NativeProfileFlow.interior Row314JointInterior.PathData.b41472_12772Path 0 (by decide) 1840450260598310672158986802 1982940575622895503811805184 (by decide) (by decide)
  · exact NativeProfileFlow.interior Row314JointInterior.PathData.b41472_12772Path 0 (by decide) 13087646297587987002296144434 14100910759985034693772836864 (by decide) (by decide)
  · exact NativeProfileFlow.interior Row314JointInterior.PathData.b41472_18610Path 0 (by decide) 4362548765862662334215244082 4700303586661678231257612288 (by decide) (by decide)
  · exact NativeProfileFlow.interior Row314JointInterior.PathData.b41472_22194Path 0 (by decide) 4658639722139473888915097650 5019318332045454244023631872 (by decide) (by decide)
  · exact NativeProfileFlow.interior Row314JointInterior.PathData.b41472_22194Path 0 (by decide) 1035253271586549753117280306 1115404073787878720894140416 (by decide) (by decide)
  · exact NativeProfileFlow.interior Row314JointInterior.PathData.b41472_28338Path 0 (by decide) 145582491316858559030453554 156853697876420445125738496 (by decide) (by decide)
  · exact NativeProfileFlow.interior Row314JointInterior.PathData.b41472_28338Path 0 (by decide) 5816731687816883110835479858 6267071448882237641676816384 (by decide) (by decide)
  · exact NativeProfileFlow.interior Row314JointInterior.PathData.b41472_28338Path 0 (by decide) 17450195063450649336512865586 18801214346646712925030449152 (by decide) (by decide)
  · exact NativeProfileFlow.interior Row314JointInterior.PathData.b41472_28338Path 0 (by decide) 7755642250422510815920350514 8356095265176316855569088512 (by decide) (by decide)
  · exact NativeProfileFlow.interior Row314JointInterior.PathData.b41472_28338Path 0 (by decide) 5170428166948340544084469042 5570730176784211237046059008 (by decide) (by decide)
  · exact NativeProfileFlow.called Row314FootCallerCheap.Paired.of729_212 Row314FootRank.CompanionBook.of81_28 0 1 (by decide) (by decide) ((1164659930534868472231612210-(Row314JointCheap.book729_212[0]'(by decide)).form.constant)/(Row314JointCheap.book729_212[0]'(by decide)).form.slope) (1254829583011363561005907968/(Row314JointCheap.book729_212[0]'(by decide)).form.slope) 1164659930534868472231612210 1254829583011363561005907968 (by decide) (by decide)
  · exact NativeProfileFlow.called Row314FootCallerCheap.Paired.of729_220 Row314FootRank.CompanionBook.of81_28 0 0 (by decide) (by decide) ((7755642250422510816161659954-(Row314JointCheap.book729_220[0]'(by decide)).form.constant)/(Row314JointCheap.book729_220[0]'(by decide)).form.slope) (8356095265176316855569088512/(Row314JointCheap.book729_220[0]'(by decide)).form.slope) 7755642250422510816161659954 8356095265176316855569088512 (by decide) (by decide)
  · exact NativeProfileFlow.called Row314FootCallerCheap.Paired.of729_220 Row314FootRank.CompanionBook.of81_64 0 0 (by decide) (by decide) ((4141013086346199012401183794-(Row314JointCheap.book729_220[0]'(by decide)).form.constant)/(Row314JointCheap.book729_220[0]'(by decide)).form.slope) (4461616295151514883576561664/(Row314JointCheap.book729_220[0]'(by decide)).form.slope) 4141013086346199012401183794 4461616295151514883576561664 (by decide) (by decide)
  · exact NativeProfileFlow.called Row314FootCallerCheap.Paired.of729_220 Row314FootRank.CompanionBook.of81_64 0 0 (by decide) (by decide) ((1454182921954220778033216562-(Row314JointCheap.book729_220[0]'(by decide)).form.constant)/(Row314JointCheap.book729_220[0]'(by decide)).form.slope) (1566767862220559410419204096/(Row314JointCheap.book729_220[0]'(by decide)).form.slope) 1454182921954220778033216562 1566767862220559410419204096 (by decide) (by decide)
  · exact NativeProfileFlow.called Row314FootCallerCheap.Paired.of729_357 Row314FootRank.CompanionBook.of81_73 0 0 (by decide) (by decide) ((484727640651406926024707890-(Row314JointCheap.book729_357[0]'(by decide)).form.constant)/(Row314JointCheap.book729_357[0]'(by decide)).form.slope) (522255954073519803473068032/(Row314JointCheap.book729_357[0]'(by decide)).form.slope) 484727640651406926024707890 522255954073519803473068032 (by decide) (by decide)
  · exact NativeProfileFlow.called Row314FootCallerCheap.Paired.of729_357 Row314FootRank.CompanionBook.of81_73 0 0 (by decide) (by decide) ((15511284500845021632429723442-(Row314JointCheap.book729_357[0]'(by decide)).form.constant)/(Row314JointCheap.book729_357[0]'(by decide)).form.slope) (16712190530352633711138177024/(Row314JointCheap.book729_357[0]'(by decide)).form.slope) 15511284500845021632429723442 16712190530352633711138177024 (by decide) (by decide)
  · exact NativeProfileFlow.called Row314FootCallerCheap.Paired.of729_600 Row314FootRank.CompanionBook.of81_73 0 0 (by decide) (by decide) ((3877821125211255407960297266-(Row314JointCheap.book729_600[0]'(by decide)).form.constant)/(Row314JointCheap.book729_600[0]'(by decide)).form.slope) (4178047632588158427784544256/(Row314JointCheap.book729_600[0]'(by decide)).form.slope) 3877821125211255407960297266 4178047632588158427784544256 (by decide) (by decide)
  · exact NativeProfileFlow.called Row314FootCallerCheap.Paired.of729_76 Row314FootRank.CompanionBook.of2187_20 0 12 (by decide) (by decide) ((19631469446381980503117890866-(Row314JointCheap.book729_76[0]'(by decide)).form.constant)/(Row314JointCheap.book729_76[0]'(by decide)).form.slope) (21151366139977552040659255296/(Row314JointCheap.book729_76[0]'(by decide)).form.slope) 19631469446381980503117890866 21151366139977552040659255296 (by decide) (by decide)
  · exact NativeProfileFlow.called Row314FootCallerCheap.Paired.of729_76 Row314FootRank.CompanionBook.of81_28 0 0 (by decide) (by decide) ((1893467346294558304470322-(Row314JointCheap.book729_76[0]'(by decide)).form.constant)/(Row314JointCheap.book729_76[0]'(by decide)).form.slope) (2040062320599686732316672/(Row314JointCheap.book729_76[0]'(by decide)).form.slope) 1893467346294558304470322 2040062320599686732316672 (by decide) (by decide)
  · exact NativeProfileFlow.called Row314FootCallerCheap.Paired.of729_76 Row314FootRank.CompanionBook.of81_28 0 0 (by decide) (by decide) ((9815734723190990251542676786-(Row314JointCheap.book729_76[0]'(by decide)).form.constant)/(Row314JointCheap.book729_76[0]'(by decide)).form.slope) (10575683069988776020329627648/(Row314JointCheap.book729_76[0]'(by decide)).form.slope) 9815734723190990251542676786 10575683069988776020329627648 (by decide) (by decide)
  · exact NativeProfileFlow.called Row314FootCallerCheap.Paired.of729_76 Row314FootRank.CompanionBook.of81_64 0 0 (by decide) (by decide) ((11792181796665543281620256050-(Row314JointCheap.book729_76[0]'(by decide)).form.constant)/(Row314JointCheap.book729_76[0]'(by decide)).form.slope) (12705149527990056055184818176/(Row314JointCheap.book729_76[0]'(by decide)).form.slope) 11792181796665543281620256050 12705149527990056055184818176 (by decide) (by decide)
  · exact NativeProfileFlow.called Row314FootCallerCheap.Paired.of729_76 Row314FootRank.CompanionBook.of81_64 0 0 (by decide) (by decide) ((14723602084786485377679459634-(Row314JointCheap.book729_76[0]'(by decide)).form.constant)/(Row314JointCheap.book729_76[0]'(by decide)).form.slope) (15863524604983164030494441472/(Row314JointCheap.book729_76[0]'(by decide)).form.slope) 14723602084786485377679459634 15863524604983164030494441472 (by decide) (by decide)
theorem supported : NativeProfileFlow.Supported (3262650918149458 + 4874877920083968 * (217 + 256 * 14)) := by
  have h := NativeProfileFlow.assemble (b := buyer) (fs := pool) (by decide) ready_all
    (fun {P H} inv fund => NativeUpperPathAPI.sound inv fund tree_ok) 0
  have e : (3262650918149458 + 4874877920083968 * (217 + 256 * 14) : ℕ) = NativeUpperPathAPI.value buyer 0 := by
    simp [buyer, NativeUpperPathAPI.value]
  rw [e]
  exact h
#print axioms supported
end CollatzConjecture.SupportedRep217W14
