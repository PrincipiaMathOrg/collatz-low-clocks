import Collatz.Community.Ledger.NativeProfileFlow
import Collatz.Community.Ledger.Row314JointInteriorCore
import Collatz.Community.Ledger.Row314FootData

set_option maxHeartbeats 32000000
set_option maxRecDepth 60000

namespace CollatzConjecture.SupportedRep217W6
open CollatzConjecture.NativeUpperPathAPI (Form Tree)

/-- Buyer form: v = 217+256*6+4096*t, i.e. w = 6+16*t. -/
def buyer : Form := ⟨8548923644825345362,19967499960663932928,34⟩
def pool : List Form := [
  ⟨894398654458588097056027186,2089023816294079213892272128,86⟩,
  ⟨377324432349716853482153266,881306922499064668360802304,80⟩,
  ⟨7155189235668704776815773746,16712190530352633711138177024,89⟩,
  ⟨2683195963375764289997071666,6267071448882237641676816384,86⟩,
  ⟨1509297729398867413727170354,3525227689996258673443209216,82⟩,
  ⟨3577594617834352387388854066,8356095265176316855569088512,88⟩,
  ⟨1910204938770441570612902962,4461616295151514883576561664,76⟩,
  ⟨873436185994714938311986,2040062320599686732316672,76⟩]
def tree : Tree := (NativeUpperPathAPI.Tree.fork ((NativeUpperPathAPI.Tree.fork ((NativeUpperPathAPI.Tree.fork ((NativeUpperPathAPI.Tree.fork (NativeUpperPathAPI.Tree.done [2,5,12]) (NativeUpperPathAPI.Tree.done [2,7,10]))) ((NativeUpperPathAPI.Tree.fork (NativeUpperPathAPI.Tree.done [2,5,8,1]) ((NativeUpperPathAPI.Tree.fork (NativeUpperPathAPI.Tree.done [2,7,10]) (NativeUpperPathAPI.Tree.done [2,7,14,12]))))))) ((NativeUpperPathAPI.Tree.fork (NativeUpperPathAPI.Tree.done [2,7,10]) (NativeUpperPathAPI.Tree.done [2,14,12]))))) ((NativeUpperPathAPI.Tree.fork (NativeUpperPathAPI.Tree.done [2,7,10]) (NativeUpperPathAPI.Tree.done [2,7,14,12]))))
theorem tree_ok : NativeUpperPathAPI.verify pool.toArray buyer (NativeUpperPathAPI.upper buyer) 0 0 tree = true := by decide +kernel
theorem ready_all {f : Form} (hf : f ∈ pool) : NativeProfileFlow.Ready 8548923644825345362 19967499960663932928 f.a f.s := by
  unfold pool at hf
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hf
  rcases hf with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact NativeProfileFlow.interior Row314JointInterior.PathData.b124416_37554Path 0 (by decide) 894398654458588097056027186 2089023816294079213892272128 (by decide) (by decide)
  · exact NativeProfileFlow.interior Row314JointInterior.PathData.b124416_77490Path 1 (by decide) 377324432349716853482153266 881306922499064668360802304 (by decide) (by decide)
  · exact NativeProfileFlow.interior Row314JointInterior.PathData.b41472_22194Path 0 (by decide) 7155189235668704776815773746 16712190530352633711138177024 (by decide) (by decide)
  · exact NativeProfileFlow.interior Row314JointInterior.PathData.b41472_28338Path 0 (by decide) 2683195963375764289997071666 6267071448882237641676816384 (by decide) (by decide)
  · exact NativeProfileFlow.called Row314FootCallerCheap.Paired.of729_212 Row314FootRank.CompanionBook.of81_28 0 1 (by decide) (by decide) ((1509297729398867413727170354-(Row314JointCheap.book729_212[0]'(by decide)).form.constant)/(Row314JointCheap.book729_212[0]'(by decide)).form.slope) (3525227689996258673443209216/(Row314JointCheap.book729_212[0]'(by decide)).form.slope) 1509297729398867413727170354 3525227689996258673443209216 (by decide) (by decide)
  · exact NativeProfileFlow.called Row314FootCallerCheap.Paired.of729_212 Row314FootRank.CompanionBook.of81_28 0 1 (by decide) (by decide) ((3577594617834352387388854066-(Row314JointCheap.book729_212[0]'(by decide)).form.constant)/(Row314JointCheap.book729_212[0]'(by decide)).form.slope) (8356095265176316855569088512/(Row314JointCheap.book729_212[0]'(by decide)).form.slope) 3577594617834352387388854066 8356095265176316855569088512 (by decide) (by decide)
  · exact NativeProfileFlow.called Row314FootCallerCheap.Paired.of729_220 Row314FootRank.CompanionBook.of81_64 0 0 (by decide) (by decide) ((1910204938770441570612902962-(Row314JointCheap.book729_220[0]'(by decide)).form.constant)/(Row314JointCheap.book729_220[0]'(by decide)).form.slope) (4461616295151514883576561664/(Row314JointCheap.book729_220[0]'(by decide)).form.slope) 1910204938770441570612902962 4461616295151514883576561664 (by decide) (by decide)
  · exact NativeProfileFlow.called Row314FootCallerCheap.Paired.of729_76 Row314FootRank.CompanionBook.of81_28 0 0 (by decide) (by decide) ((873436185994714938311986-(Row314JointCheap.book729_76[0]'(by decide)).form.constant)/(Row314JointCheap.book729_76[0]'(by decide)).form.slope) (2040062320599686732316672/(Row314JointCheap.book729_76[0]'(by decide)).form.slope) 873436185994714938311986 2040062320599686732316672 (by decide) (by decide)
theorem supported : NativeProfileFlow.Supported (3262650918149458 + 4874877920083968 * (217 + 256 * 6)) := by
  have h := NativeProfileFlow.assemble (b := buyer) (fs := pool) (by decide) ready_all
    (fun {P H} inv fund => NativeUpperPathAPI.sound inv fund tree_ok) 0
  have e : (3262650918149458 + 4874877920083968 * (217 + 256 * 6) : ℕ) = NativeUpperPathAPI.value buyer 0 := by
    simp [buyer, NativeUpperPathAPI.value]
  rw [e]
  exact h
#print axioms supported
end CollatzConjecture.SupportedRep217W6
