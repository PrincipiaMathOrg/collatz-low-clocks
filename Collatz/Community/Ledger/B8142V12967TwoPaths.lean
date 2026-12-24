import Collatz.Community.Ledger.NativeProfileFlow
import Collatz.Community.Ledger.Row314JointInteriorCore
import Collatz.Community.Ledger.Row314FootData

/-!
Full certificate for `lean-3eb1dc3073b0` (`n-4fa2ddc124`):
for every `u : ℕ`, `NativeProfileFlow.Supported (3262650918149458 + 4874877920083968 * (12967 + 16384 * u))`.
Uses the 15-form pool and single parity-fork tree of `n-4fa2ddc124` via
`NativeProfileFlow.assemble` and `NativeUpperPathAPI.sound`.
-/

set_option maxHeartbeats 32000000
set_option maxRecDepth 60000

namespace CollatzConjecture.B8142V12967TwoPaths
open CollatzConjecture.NativeUpperPathAPI (Form Tree)

/-- Buyer form for `b81_42`, `v = 12967 + 16384 * u`. -/
def buyer : Form := ⟨63215804640646962514, 79869999842655731712, 36⟩

/-- The 15-form helper pool from `n-4fa2ddc124` (9 even-branch helpers, 6 odd-branch helpers ending with `H`). -/
def pool : List Form := [
  ⟨3138930369088151941330110514, 3965881151245791007623610368, 79⟩,
  ⟨33481923936940287374336854066, 42302732279955104081318510592, 84⟩,
  ⟨8818284493679746468337911090, 11141460353568422474092118016, 90⟩,
  ⟨44642565249253716495575098162, 56403643039940138775091347456, 86⟩,
  ⟨47672504980526307605355825202, 60231819984545450928283582464, 75⟩,
  ⟨6613713370259809851105817138, 8356095265176316855569088512, 88⟩,
  ⟨33481923936940287371225371186, 42302732279955104081318510592, 84⟩,
  ⟨50222885905410431056858545202, 63454098419932656121977765888, 83⟩,
  ⟨21187779991345025602112360242, 26769697770909089301459369984, 77⟩,
  ⟨39682280221558859108158933042, 50136571591057901133414531072, 89⟩,
  ⟨16740961968470143686252088114, 21151366139977552040659255296, 83⟩,
  ⟨6458704463144345557501234, 8160249282398746929266688, 78⟩,
  ⟨39682280221558859106778751794, 50136571591057901133414531072, 89⟩,
  ⟨14125186660896683734779788338, 17846465180606059534306246656, 78⟩,
  ⟨66963847873880574742668152626, 84605464559910208162637021184, 85⟩
]

/-- Single parity-fork certificate tree covering both `u` parities. -/
def tree : Tree :=
  Tree.fork (Tree.done [1, 2, 4, 7, 9, 10, 12, 14, 17]) (Tree.done [18, 21, 22, 25, 27, 28])

/-- Kernel verification of both branches of the certificate tree. -/
theorem tree_ok :
    NativeUpperPathAPI.verify pool.toArray buyer (NativeUpperPathAPI.upper buyer) 0 0 tree = true := by
  decide +kernel

/-- Every helper form in `pool` satisfies `NativeProfileFlow.Ready` for `buyer`. -/
theorem ready_all {f : Form} (hf : f ∈ pool) :
    NativeProfileFlow.Ready 63215804640646962514 79869999842655731712 f.a f.s := by
  unfold pool at hf
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact NativeProfileFlow.interior Row314JointInterior.PathData.b41472_22194Path 0 (by decide) 3138930369088151941330110514 3965881151245791007623610368 (by decide +kernel) (by decide +kernel)
  · exact NativeProfileFlow.interior Row314JointInterior.PathData.b41472_22194Path 0 (by decide) 33481923936940287374336854066 42302732279955104081318510592 (by decide +kernel) (by decide +kernel)
  · exact NativeProfileFlow.called Row314FootCallerCheap.Paired.of729_76 Row314FootRank.CompanionBook.of81_64 0 0 (by decide) (by decide) 1868838096974637024844 2361183241434822606848 8818284493679746468337911090 11141460353568422474092118016 (by decide +kernel) (by decide +kernel)
  · exact NativeProfileFlow.from127 Row314FootRank.CompanionBook.of243_104 12 (by decide) 538225371928695463150741 680020773533228910772224 44642565249253716495575098162 56403643039940138775091347456 (by decide +kernel) (by decide +kernel)
  · exact NativeProfileFlow.interior Row314JointInterior.PathData.b41472_22194Path 0 (by decide) 47672504980526307605355825202 60231819984545450928283582464 (by decide +kernel) (by decide +kernel)
  · exact NativeProfileFlow.interior Row314JointInterior.PathData.b124416_37554Path 0 (by decide) 6613713370259809851105817138 8356095265176316855569088512 (by decide +kernel) (by decide +kernel)
  · exact NativeProfileFlow.interior Row314JointInterior.PathData.b41472_12772Path 0 (by decide) 33481923936940287371225371186 42302732279955104081318510592 (by decide +kernel) (by decide +kernel)
  · exact NativeProfileFlow.called Row314FootCallerCheap.Paired.of729_220 Row314FootRank.CompanionBook.of81_64 0 0 (by decide) (by decide) 5321808487087931215164 6723838214867131564032 50222885905410431056858545202 63454098419932656121977765888 (by decide +kernel) (by decide +kernel)
  · exact NativeProfileFlow.called Row314FootCallerCheap.Paired.of729_114 Row314FootRank.CompanionBook.of81_73 0 0 (by decide) (by decide) 187094829624185081782 236384937241422594048 21187779991345025602112360242 26769697770909089301459369984 (by decide +kernel) (by decide +kernel)
  · exact NativeProfileFlow.interior Row314JointInterior.PathData.b41472_22194Path 0 (by decide) 39682280221558859108158933042 50136571591057901133414531072 (by decide +kernel) (by decide +kernel)
  · exact NativeProfileFlow.interior Row314JointInterior.PathData.b41472_28338Path 4 (by decide) 16740961968470143686252088114 21151366139977552040659255296 (by decide +kernel) (by decide +kernel)
  · exact NativeProfileFlow.called Row314FootCallerCheap.Paired.of729_76 Row314FootRank.CompanionBook.of81_28 0 0 (by decide) (by decide) 1368777903057595476 1729382256910270464 6458704463144345557501234 8160249282398746929266688 (by decide +kernel) (by decide +kernel)
  · exact NativeProfileFlow.called Row314FootCallerCheap.Paired.of729_548 Row314FootRank.CompanionBook.of81_28 0 0 (by decide) (by decide) 8409771436385866611644 10625324586456701730816 39682280221558859106778751794 50136571591057901133414531072 (by decide +kernel) (by decide +kernel)
  · exact NativeProfileFlow.called Row314FootCallerCheap.Paired.of729_220 Row314FootRank.CompanionBook.of81_64 0 0 (by decide) (by decide) 1496758636993480654268 1891079497931380752384 14125186660896683734779788338 17846465180606059534306246656 (by decide +kernel) (by decide +kernel)
  · exact NativeProfileFlow.called Row314FootCallerCheap.Paired.of729_114 Row314FootRank.CompanionBook.of243_107 0 0 (by decide) (by decide) 591312054120881246130 747093134985236840448 66963847873880574742668152626 84605464559910208162637021184 (by decide +kernel) (by decide +kernel)

/-- Full chart support: `v = 12967 + 16384 * u` is supported for every `u : ℕ`. -/
theorem supported (u : ℕ) :
    NativeProfileFlow.Supported (3262650918149458 + 4874877920083968 * (12967 + 16384 * u)) := by
  have h := NativeProfileFlow.assemble (b := buyer) (fs := pool) (by decide) ready_all
    (fun {P H} inv fund => NativeUpperPathAPI.sound inv fund tree_ok) u
  have heq :
      3262650918149458 + 4874877920083968 * (12967 + 16384 * u) =
        NativeUpperPathAPI.value buyer u := by
    simp only [buyer, NativeUpperPathAPI.value]
    ring
  rw [heq]
  exact h

#print axioms tree_ok
#print axioms ready_all
#print axioms supported

end CollatzConjecture.B8142V12967TwoPaths
