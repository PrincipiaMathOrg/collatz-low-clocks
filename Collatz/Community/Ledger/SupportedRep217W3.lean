import Collatz.Community.Ledger.NativeProfileFlow
import Collatz.Community.Ledger.Row314JointInteriorCore
import Collatz.Community.Ledger.Row314FootData

set_option maxHeartbeats 32000000
set_option maxRecDepth 60000

namespace CollatzConjecture.SupportedRep217W3
open CollatzConjecture.NativeUpperPathAPI (Form Tree)

/-- Buyer form: v = 217+256*3+4096*t, i.e. w = 3+16*t. -/
def buyer : Form := ⟨4805017402200857938,19967499960663932928,34⟩
def pool : List Form := [
  ⟨2681102340818390637134426674,11141460353568422474092118016,90⟩,
  ⟨4524360200131034200294181170,18801214346646712925030449152,86⟩,
  ⟨1908714459430280054453342770,7931762302491582015247220736,80⟩,
  ⟨1207858368858224096148850738,5019318332045454244023631872,73⟩,
  ⟨254782624681031645296511794,1058762460665838004598734848,66⟩,
  ⟨5089905225147413475304968754,21151366139977552040659255296,83⟩,
  ⟨1005413377806896485685842738,4178047632588158427784544256,87⟩,
  ⟨301964592214556024040050482,1254829583011363561005907968,71⟩,
  ⟨848317537524568912456568626,3525227689996258673443209216,82⟩,
  ⟨188515008338793091665481522,783383931110279705209602048,83⟩,
  ⟨502706688903448244595707698,2089023816294079213892272128,86⟩,
  ⟨2010826755613792976969649970,8356095265176316855569088512,88⟩,
  ⟨1073651883429532529942297650,4461616295151514883576561664,76⟩,
  ⟨377030016677586183370013746,1566767862220559410419204096,84⟩,
  ⟨357883961143177510194041650,1487205431717171627858853888,76⟩,
  ⟨1508120066710344734390670130,6267071448882237641676816384,86⟩,
  ⟨5089905225147413475164652850,21151366139977552040659255296,83⟩,
  ⟨4524360200131034208357287218,18801214346646712925030449152,86⟩,
  ⟨3016240133420689468791666994,12534142897764475283353632768,87⟩]
def tree : Tree := (NativeUpperPathAPI.Tree.fork ((NativeUpperPathAPI.Tree.fork (NativeUpperPathAPI.Tree.done [21,24,10]) ((NativeUpperPathAPI.Tree.fork (NativeUpperPathAPI.Tree.done [31,37,19]) (NativeUpperPathAPI.Tree.done [31,37,5,26,24]))))) ((NativeUpperPathAPI.Tree.fork ((NativeUpperPathAPI.Tree.fork ((NativeUpperPathAPI.Tree.fork (NativeUpperPathAPI.Tree.done [31,37,28,19,6]) ((NativeUpperPathAPI.Tree.fork ((NativeUpperPathAPI.Tree.fork (NativeUpperPathAPI.Tree.done [31,37,5,26,17,19]) (NativeUpperPathAPI.Tree.done [31,37,5,26,24]))) ((NativeUpperPathAPI.Tree.fork (NativeUpperPathAPI.Tree.done [34,16,1,15,32,6]) ((NativeUpperPathAPI.Tree.fork (NativeUpperPathAPI.Tree.done [31,37,5,26,24]) (NativeUpperPathAPI.Tree.done [34,23,19]))))))))) (NativeUpperPathAPI.Tree.done [34,23,16,1,15,6]))) ((NativeUpperPathAPI.Tree.fork ((NativeUpperPathAPI.Tree.fork (NativeUpperPathAPI.Tree.done [21,24,10]) ((NativeUpperPathAPI.Tree.fork ((NativeUpperPathAPI.Tree.fork (NativeUpperPathAPI.Tree.done [31,37,16,1,15,32,6]) ((NativeUpperPathAPI.Tree.fork ((NativeUpperPathAPI.Tree.fork (NativeUpperPathAPI.Tree.done [21,24]) (NativeUpperPathAPI.Tree.done [34,12]))) (NativeUpperPathAPI.Tree.done [31,37,24,8]))))) (NativeUpperPathAPI.Tree.done [31,37,16,2]))))) (NativeUpperPathAPI.Tree.done [31,37,19,6]))))))
theorem tree_ok : NativeUpperPathAPI.verify pool.toArray buyer (NativeUpperPathAPI.upper buyer) 0 0 tree = true := by decide +kernel
theorem ready_all {f : Form} (hf : f ∈ pool) : NativeProfileFlow.Ready 4805017402200857938 19967499960663932928 f.a f.s := by
  unfold pool at hf
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hf
  rcases hf with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact NativeProfileFlow.interior Row314JointInterior.PathData.b124416_37554Path 0 (by decide) 2681102340818390637134426674 11141460353568422474092118016 (by decide) (by decide)
  · exact NativeProfileFlow.interior Row314JointInterior.PathData.b41472_10468Path 0 (by decide) 4524360200131034200294181170 18801214346646712925030449152 (by decide) (by decide)
  · exact NativeProfileFlow.interior Row314JointInterior.PathData.b41472_12772Path 0 (by decide) 1908714459430280054453342770 7931762302491582015247220736 (by decide) (by decide)
  · exact NativeProfileFlow.interior Row314JointInterior.PathData.b41472_22194Path 0 (by decide) 1207858368858224096148850738 5019318332045454244023631872 (by decide) (by decide)
  · exact NativeProfileFlow.interior Row314JointInterior.PathData.b41472_28338Path 4 (by decide) 254782624681031645296511794 1058762460665838004598734848 (by decide) (by decide)
  · exact NativeProfileFlow.interior Row314JointInterior.PathData.b41472_33508Path 0 (by decide) 5089905225147413475304968754 21151366139977552040659255296 (by decide) (by decide)
  · exact NativeProfileFlow.called Row314FootCallerCheap.Paired.of729_170 Row314FootRank.CompanionBook.of59049_41082 0 1 (by decide) (by decide) ((1005413377806896485685842738-(Row314JointCheap.book729_170[0]'(by decide)).form.constant)/(Row314JointCheap.book729_170[0]'(by decide)).form.slope) (4178047632588158427784544256/(Row314JointCheap.book729_170[0]'(by decide)).form.slope) 1005413377806896485685842738 4178047632588158427784544256 (by decide) (by decide)
  · exact NativeProfileFlow.called Row314FootCallerCheap.Paired.of729_212 Row314FootRank.CompanionBook.of81_28 0 1 (by decide) (by decide) ((301964592214556024040050482-(Row314JointCheap.book729_212[0]'(by decide)).form.constant)/(Row314JointCheap.book729_212[0]'(by decide)).form.slope) (1254829583011363561005907968/(Row314JointCheap.book729_212[0]'(by decide)).form.slope) 301964592214556024040050482 1254829583011363561005907968 (by decide) (by decide)
  · exact NativeProfileFlow.called Row314FootCallerCheap.Paired.of729_212 Row314FootRank.CompanionBook.of81_28 0 1 (by decide) (by decide) ((848317537524568912456568626-(Row314JointCheap.book729_212[0]'(by decide)).form.constant)/(Row314JointCheap.book729_212[0]'(by decide)).form.slope) (3525227689996258673443209216/(Row314JointCheap.book729_212[0]'(by decide)).form.slope) 848317537524568912456568626 3525227689996258673443209216 (by decide) (by decide)
  · exact NativeProfileFlow.called Row314FootCallerCheap.Paired.of729_212 Row314FootRank.CompanionBook.of81_28 0 1 (by decide) (by decide) ((188515008338793091665481522-(Row314JointCheap.book729_212[0]'(by decide)).form.constant)/(Row314JointCheap.book729_212[0]'(by decide)).form.slope) (783383931110279705209602048/(Row314JointCheap.book729_212[0]'(by decide)).form.slope) 188515008338793091665481522 783383931110279705209602048 (by decide) (by decide)
  · exact NativeProfileFlow.called Row314FootCallerCheap.Paired.of729_212 Row314FootRank.CompanionBook.of81_28 0 1 (by decide) (by decide) ((502706688903448244595707698-(Row314JointCheap.book729_212[0]'(by decide)).form.constant)/(Row314JointCheap.book729_212[0]'(by decide)).form.slope) (2089023816294079213892272128/(Row314JointCheap.book729_212[0]'(by decide)).form.slope) 502706688903448244595707698 2089023816294079213892272128 (by decide) (by decide)
  · exact NativeProfileFlow.called Row314FootCallerCheap.Paired.of729_212 Row314FootRank.CompanionBook.of81_28 0 1 (by decide) (by decide) ((2010826755613792976969649970-(Row314JointCheap.book729_212[0]'(by decide)).form.constant)/(Row314JointCheap.book729_212[0]'(by decide)).form.slope) (8356095265176316855569088512/(Row314JointCheap.book729_212[0]'(by decide)).form.slope) 2010826755613792976969649970 8356095265176316855569088512 (by decide) (by decide)
  · exact NativeProfileFlow.called Row314FootCallerCheap.Paired.of729_220 Row314FootRank.CompanionBook.of81_64 0 0 (by decide) (by decide) ((1073651883429532529942297650-(Row314JointCheap.book729_220[0]'(by decide)).form.constant)/(Row314JointCheap.book729_220[0]'(by decide)).form.slope) (4461616295151514883576561664/(Row314JointCheap.book729_220[0]'(by decide)).form.slope) 1073651883429532529942297650 4461616295151514883576561664 (by decide) (by decide)
  · exact NativeProfileFlow.called Row314FootCallerCheap.Paired.of729_220 Row314FootRank.CompanionBook.of81_64 0 0 (by decide) (by decide) ((377030016677586183370013746-(Row314JointCheap.book729_220[0]'(by decide)).form.constant)/(Row314JointCheap.book729_220[0]'(by decide)).form.slope) (1566767862220559410419204096/(Row314JointCheap.book729_220[0]'(by decide)).form.slope) 377030016677586183370013746 1566767862220559410419204096 (by decide) (by decide)
  · exact NativeProfileFlow.called Row314FootCallerCheap.Paired.of729_656 Row314FootRank.CompanionBook.of81_28 0 0 (by decide) (by decide) ((357883961143177510194041650-(Row314JointCheap.book729_656[0]'(by decide)).form.constant)/(Row314JointCheap.book729_656[0]'(by decide)).form.slope) (1487205431717171627858853888/(Row314JointCheap.book729_656[0]'(by decide)).form.slope) 357883961143177510194041650 1487205431717171627858853888 (by decide) (by decide)
  · exact NativeProfileFlow.called Row314FootCallerCheap.Paired.of729_656 Row314FootRank.CompanionBook.of81_28 0 0 (by decide) (by decide) ((1508120066710344734390670130-(Row314JointCheap.book729_656[0]'(by decide)).form.constant)/(Row314JointCheap.book729_656[0]'(by decide)).form.slope) (6267071448882237641676816384/(Row314JointCheap.book729_656[0]'(by decide)).form.slope) 1508120066710344734390670130 6267071448882237641676816384 (by decide) (by decide)
  · exact NativeProfileFlow.called Row314FootCallerCheap.Paired.of729_76 Row314FootRank.CompanionBook.of2187_20 0 12 (by decide) (by decide) ((5089905225147413475164652850-(Row314JointCheap.book729_76[0]'(by decide)).form.constant)/(Row314JointCheap.book729_76[0]'(by decide)).form.slope) (21151366139977552040659255296/(Row314JointCheap.book729_76[0]'(by decide)).form.slope) 5089905225147413475164652850 21151366139977552040659255296 (by decide) (by decide)
  · exact NativeProfileFlow.called Row314FootCallerCheap.Paired.of729_76 Row314FootRank.CompanionBook.of81_64 0 0 (by decide) (by decide) ((4524360200131034208357287218-(Row314JointCheap.book729_76[0]'(by decide)).form.constant)/(Row314JointCheap.book729_76[0]'(by decide)).form.slope) (18801214346646712925030449152/(Row314JointCheap.book729_76[0]'(by decide)).form.slope) 4524360200131034208357287218 18801214346646712925030449152 (by decide) (by decide)
  · exact NativeProfileFlow.called Row314FootCallerCheap.Paired.of729_90 Row314FootRank.CompanionBook.of729_491 0 12 (by decide) (by decide) ((3016240133420689468791666994-(Row314JointCheap.book729_90[0]'(by decide)).form.constant)/(Row314JointCheap.book729_90[0]'(by decide)).form.slope) (12534142897764475283353632768/(Row314JointCheap.book729_90[0]'(by decide)).form.slope) 3016240133420689468791666994 12534142897764475283353632768 (by decide) (by decide)
theorem supported : NativeProfileFlow.Supported (3262650918149458 + 4874877920083968 * (217 + 256 * 3)) := by
  have h := NativeProfileFlow.assemble (b := buyer) (fs := pool) (by decide) ready_all
    (fun {P H} inv fund => NativeUpperPathAPI.sound inv fund tree_ok) 0
  have e : (3262650918149458 + 4874877920083968 * (217 + 256 * 3) : ℕ) = NativeUpperPathAPI.value buyer 0 := by
    simp [buyer, NativeUpperPathAPI.value]
  rw [e]
  exact h
#print axioms supported
end CollatzConjecture.SupportedRep217W3
