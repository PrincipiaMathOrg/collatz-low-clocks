import Collatz.Community.Ledger.NativeProfileFlow
import Collatz.Community.Ledger.Row314JointInteriorCore
import Collatz.Community.Ledger.Row314FootData

set_option maxHeartbeats 32000000
set_option maxRecDepth 60000

namespace CollatzConjecture.SupportedRep217W0C6
open CollatzConjecture.NativeUpperPathAPI (Form)

def chunk : List Form := [
  ⟨1081501335796561624215009586,20351192884068056098161033216,56⟩,
  ⟨427259786981357678643067186,8039977435681207347421642752,61⟩,
  ⟨316131770784831318274816306,5948821726868686511435415552,78⟩,
  ⟨421509027713108425434413362,7931762302491582015247220736,80⟩,
  ⟨499566255067387763316177202,9400607173323356462515224576,85⟩]
theorem ready_chunk {f : Form} (hf : f ∈ chunk) : NativeProfileFlow.Ready 1061111159576370514 19967499960663932928 f.a f.s := by
  unfold chunk at hf
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hf
  rcases hf with rfl|rfl|rfl|rfl|rfl
  · exact NativeProfileFlow.called Row314FootCallerCheap.Paired.of729_90 Row314FootRank.CompanionBook.of729_491 0 12 (by decide) (by decide) ((1081501335796561624215009586-(Row314JointCheap.book729_90[0]'(by decide)).form.constant)/(Row314JointCheap.book729_90[0]'(by decide)).form.slope) (20351192884068056098161033216/(Row314JointCheap.book729_90[0]'(by decide)).form.slope) 1081501335796561624215009586 20351192884068056098161033216 (by decide) (by decide)
  · exact NativeProfileFlow.called Row314FootCallerCheap.Paired.of729_90 Row314FootRank.CompanionBook.of729_491 0 12 (by decide) (by decide) ((427259786981357678643067186-(Row314JointCheap.book729_90[0]'(by decide)).form.constant)/(Row314JointCheap.book729_90[0]'(by decide)).form.slope) (8039977435681207347421642752/(Row314JointCheap.book729_90[0]'(by decide)).form.slope) 427259786981357678643067186 8039977435681207347421642752 (by decide) (by decide)
  · exact NativeProfileFlow.called Row314FootCallerCheap.Paired.of729_90 Row314FootRank.CompanionBook.of729_491 0 12 (by decide) (by decide) ((316131770784831318274816306-(Row314JointCheap.book729_90[0]'(by decide)).form.constant)/(Row314JointCheap.book729_90[0]'(by decide)).form.slope) (5948821726868686511435415552/(Row314JointCheap.book729_90[0]'(by decide)).form.slope) 316131770784831318274816306 5948821726868686511435415552 (by decide) (by decide)
  · exact NativeProfileFlow.called Row314FootCallerCheap.Paired.of729_90 Row314FootRank.CompanionBook.of729_491 0 12 (by decide) (by decide) ((421509027713108425434413362-(Row314JointCheap.book729_90[0]'(by decide)).form.constant)/(Row314JointCheap.book729_90[0]'(by decide)).form.slope) (7931762302491582015247220736/(Row314JointCheap.book729_90[0]'(by decide)).form.slope) 421509027713108425434413362 7931762302491582015247220736 (by decide) (by decide)
  · exact NativeProfileFlow.called Row314FootCallerCheap.Paired.of729_90 Row314FootRank.CompanionBook.of81_28 0 0 (by decide) (by decide) ((499566255067387763316177202-(Row314JointCheap.book729_90[0]'(by decide)).form.constant)/(Row314JointCheap.book729_90[0]'(by decide)).form.slope) (9400607173323356462515224576/(Row314JointCheap.book729_90[0]'(by decide)).form.slope) 499566255067387763316177202 9400607173323356462515224576 (by decide) (by decide)
end CollatzConjecture.SupportedRep217W0C6
