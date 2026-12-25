import Collatz.Community.Ledger.CGNotShield
import Collatz.Community.Ledger.Row314CompFiveGraph

/-! Terminal witnesses for rows C-G of the 71 pure binary-slope helper
forms (notes n-2d3dd0019b, n-43c0fecfba): `pick (h / 8)` selects the
certificate node with the certificate parameter on each row, the
selected primitive edge gives `Used`, and the fee bound holds. Hence
`terminal (h t) (c t)` on C-G, so Discounted follows from not-Paid
alone. Necessity projection and the two iff statements remain open. -/
namespace CollatzConjecture.CGTerminal
open Row314CompFiveLocate (pick pick_spec)
open ThreeHeightSixGateCertificates (value)
open private tree46 prior46 tree45 prior45 tree44 prior44 from Collatz.Community.Ledger.Row314CompFiveSelectorChapter1
open private tree26 prior26 tree10 prior10 tree3 prior3 from Collatz.Community.Ledger.Row314CompFiveSelectorChapter0
open private choices46 choices45 choices44 from Collatz.Community.Ledger.Row314CompFiveLocateChapter1
open private choices26 choices10 choices3 from Collatz.Community.Ledger.Row314CompFiveLocateChapter0
open private parameter from Collatz.Community.Ledger.Row314EnvelopeLocate
open private offset stride from Collatz.Community.Ledger.Row224HeightThreeDAG

theorem pick_eq_take46 (x : ℕ) : pick x = Row314CompFiveLocate.take46 x := rfl

theorem header4687_C : Row314CompFiveData.header 4687 = some ⟨⟨18696754, 26873856⟩, 795399738544314765787516573461991012808018622103819163152⟩ := rfl

theorem header3247_D : Row314CompFiveData.header 3247 = some ⟨⟨174898, 186624⟩, 22283256476504596343729088608⟩ := rfl

theorem header2083_E : Row314CompFiveData.header 2083 = some ⟨⟨1227826, 1492992⟩, 7017675220724984185245724938506180⟩ := rfl

theorem header2083_F : Row314CompFiveData.header 2083 = some ⟨⟨1227826, 1492992⟩, 7017675220724984185245724938506180⟩ := rfl

theorem header2449_G : Row314CompFiveData.header 2449 = some ⟨⟨2193202, 5971968⟩, 166020759092698546176⟩ := rfl

theorem pick_C_index (t : ℕ) : (pick (CGWholeClassMergers.hC t / 8)).map (·.index) = some 4687 := by
  have hdiv : CGWholeClassMergers.hC t / 8 = 603430688469994037762 + 840479776858391445504 * t := by simp only [CGWholeClassMergers.hC]; omega
  rw [hdiv]
  rw [pick_eq_take46]
  simp only [Row314CompFiveLocate.take46, Row314EnvelopeLocate.locate, tree46, prior46, choices46]
  try dsimp only
  rw [if_neg (by omega : ¬ (603430688469994037762 + 840479776858391445504 * t) % 3 = 0), if_neg (by omega : ¬ (603430688469994037762 + 840479776858391445504 * t) % 3 = 1)]
  rw [show (603430688469994037762 + 840479776858391445504 * t) / 3 = 201143562823331345920 + 280159925619463815168 * t by omega]
  try simp only [Row314EnvelopeLocate.locate]
  try dsimp only
  show (Row314CompFiveLocate.take45 (parameter Row314CompFiveSelector.root45 (Row314EnvelopeFootprintCover.sub Row314CompFiveSelector.root46 2 3) (201143562823331345920 + 280159925619463815168 * t))).map (·.index) = some 4687
  have hpar : parameter Row314CompFiveSelector.root45 (Row314EnvelopeFootprintCover.sub Row314CompFiveSelector.root46 2 3) (201143562823331345920 + 280159925619463815168 * t) = 201143562823331345920 + 280159925619463815168 * t := by
    simp only [parameter, offset, stride, Row314EnvelopeFootprintCover.sub, Row314CompFiveSelector.root45, Row314CompFiveSelector.root46]
    norm_num
  rw [hpar]
  simp only [Row314CompFiveLocate.take45, Row314EnvelopeLocate.locate, tree45, prior45, choices45]
  try dsimp only
  rw [if_neg (by omega : ¬ (201143562823331345920 + 280159925619463815168 * t) % 3 = 0), if_pos (by omega : (201143562823331345920 + 280159925619463815168 * t) % 3 = 1)]
  rw [show (201143562823331345920 + 280159925619463815168 * t) / 3 = 67047854274443781973 + 93386641873154605056 * t by omega]
  try simp only [Row314EnvelopeLocate.locate]
  try dsimp only
  rw [if_neg (by omega : ¬ (67047854274443781973 + 93386641873154605056 * t) % 3 = 0), if_pos (by omega : (67047854274443781973 + 93386641873154605056 * t) % 3 = 1)]
  rw [show (67047854274443781973 + 93386641873154605056 * t) / 3 = 22349284758147927324 + 31128880624384868352 * t by omega]
  try simp only [Row314EnvelopeLocate.locate]
  try dsimp only
  rw [if_pos (by omega : (22349284758147927324 + 31128880624384868352 * t) % 3 = 0)]
  rw [show (22349284758147927324 + 31128880624384868352 * t) / 3 = 7449761586049309108 + 10376293541461622784 * t by omega]
  try simp only [Row314EnvelopeLocate.locate]
  try dsimp only
  rw [if_pos (by omega : (7449761586049309108 + 10376293541461622784 * t) % 2 = 0)]
  rw [show (7449761586049309108 + 10376293541461622784 * t) / 2 = 3724880793024654554 + 5188146770730811392 * t by omega]
  try simp only [Row314EnvelopeLocate.locate]
  try dsimp only
  rw [if_pos (by omega : (3724880793024654554 + 5188146770730811392 * t) % 2 = 0)]
  rw [show (3724880793024654554 + 5188146770730811392 * t) / 2 = 1862440396512327277 + 2594073385365405696 * t by omega]
  try simp only [Row314EnvelopeLocate.locate]
  try dsimp only
  rw [if_neg (by omega : ¬ (1862440396512327277 + 2594073385365405696 * t) % 2 = 0)]
  rw [show (1862440396512327277 + 2594073385365405696 * t) / 2 = 931220198256163638 + 1297036692682702848 * t by omega]
  try simp only [Row314EnvelopeLocate.locate]
  try dsimp only
  rw [if_pos (by omega : (931220198256163638 + 1297036692682702848 * t) % 2 = 0)]
  rw [show (931220198256163638 + 1297036692682702848 * t) / 2 = 465610099128081819 + 648518346341351424 * t by omega]
  try simp only [Row314EnvelopeLocate.locate]
  try dsimp only
  rw [if_pos (by omega : (465610099128081819 + 648518346341351424 * t) % 3 = 0)]
  rw [show (465610099128081819 + 648518346341351424 * t) / 3 = 155203366376027273 + 216172782113783808 * t by omega]
  try simp only [Row314EnvelopeLocate.locate]
  try dsimp only
  rw [if_neg (by omega : ¬ (155203366376027273 + 216172782113783808 * t) % 3 = 0), if_neg (by omega : ¬ (155203366376027273 + 216172782113783808 * t) % 3 = 1)]
  rw [show (155203366376027273 + 216172782113783808 * t) / 3 = 51734455458675757 + 72057594037927936 * t by omega]
  try simp only [Row314EnvelopeLocate.locate]
  simp only [header4687_C, Option.map_some]

theorem pick_D_index (t : ℕ) : (pick (CGWholeClassMergers.hD t / 8)).map (·.index) = some 3247 := by
  have hdiv : CGWholeClassMergers.hD t / 8 = 92652494393349595951383 + 114883079499331380707328 * t := by simp only [CGWholeClassMergers.hD]; omega
  rw [hdiv]
  rw [pick_eq_take46]
  simp only [Row314CompFiveLocate.take46, Row314EnvelopeLocate.locate, tree46, prior46, choices46]
  try dsimp only
  rw [if_pos (by omega : (92652494393349595951383 + 114883079499331380707328 * t) % 3 = 0)]
  rw [show (92652494393349595951383 + 114883079499331380707328 * t) / 3 = 30884164797783198650461 + 38294359833110460235776 * t by omega]
  try simp only [Row314EnvelopeLocate.locate]
  try dsimp only
  show (Row314CompFiveLocate.take44 (parameter Row314CompFiveSelector.root44 (Row314EnvelopeFootprintCover.sub Row314CompFiveSelector.root46 0 3) (30884164797783198650461 + 38294359833110460235776 * t))).map (·.index) = some 3247
  have hpar : parameter Row314CompFiveSelector.root44 (Row314EnvelopeFootprintCover.sub Row314CompFiveSelector.root46 0 3) (30884164797783198650461 + 38294359833110460235776 * t) = 30884164797783198650461 + 38294359833110460235776 * t := by
    simp only [parameter, offset, stride, Row314EnvelopeFootprintCover.sub, Row314CompFiveSelector.root44, Row314CompFiveSelector.root46]
    norm_num
  rw [hpar]
  simp only [Row314CompFiveLocate.take44, Row314EnvelopeLocate.locate, tree44, prior44, choices44]
  try dsimp only
  rw [if_neg (by omega : ¬ (30884164797783198650461 + 38294359833110460235776 * t) % 3 = 0), if_pos (by omega : (30884164797783198650461 + 38294359833110460235776 * t) % 3 = 1)]
  rw [show (30884164797783198650461 + 38294359833110460235776 * t) / 3 = 10294721599261066216820 + 12764786611036820078592 * t by omega]
  try simp only [Row314EnvelopeLocate.locate]
  try dsimp only
  rw [if_neg (by omega : ¬ (10294721599261066216820 + 12764786611036820078592 * t) % 3 = 0), if_neg (by omega : ¬ (10294721599261066216820 + 12764786611036820078592 * t) % 3 = 1)]
  rw [show (10294721599261066216820 + 12764786611036820078592 * t) / 3 = 3431573866420355405606 + 4254928870345606692864 * t by omega]
  try simp only [Row314EnvelopeLocate.locate]
  try dsimp only
  rw [if_neg (by omega : ¬ (3431573866420355405606 + 4254928870345606692864 * t) % 3 = 0), if_neg (by omega : ¬ (3431573866420355405606 + 4254928870345606692864 * t) % 3 = 1)]
  rw [show (3431573866420355405606 + 4254928870345606692864 * t) / 3 = 1143857955473451801868 + 1418309623448535564288 * t by omega]
  try simp only [Row314EnvelopeLocate.locate]
  simp only [header3247_D, Option.map_some]

theorem pick_E_index (t : ℕ) : (pick (CGWholeClassMergers.hE t / 8)).map (·.index) = some 2083 := by
  have hdiv : CGWholeClassMergers.hE t / 8 = 409671028182386419732 + 420239888429195722752 * t := by simp only [CGWholeClassMergers.hE]; omega
  rw [hdiv]
  rw [pick_eq_take46]
  simp only [Row314CompFiveLocate.take46, Row314EnvelopeLocate.locate, tree46, prior46, choices46]
  try dsimp only
  rw [if_neg (by omega : ¬ (409671028182386419732 + 420239888429195722752 * t) % 3 = 0), if_pos (by omega : (409671028182386419732 + 420239888429195722752 * t) % 3 = 1)]
  rw [show (409671028182386419732 + 420239888429195722752 * t) / 3 = 136557009394128806577 + 140079962809731907584 * t by omega]
  try simp only [Row314EnvelopeLocate.locate]
  try dsimp only
  rw [if_pos (by omega : (136557009394128806577 + 140079962809731907584 * t) % 3 = 0)]
  rw [show (136557009394128806577 + 140079962809731907584 * t) / 3 = 45519003131376268859 + 46693320936577302528 * t by omega]
  try simp only [Row314EnvelopeLocate.locate]
  try dsimp only
  show (Row314CompFiveLocate.take26 (parameter Row314CompFiveSelector.root26 (Row314EnvelopeFootprintCover.sub (Row314EnvelopeFootprintCover.sub Row314CompFiveSelector.root46 1 3) 0 3) (45519003131376268859 + 46693320936577302528 * t))).map (·.index) = some 2083
  have hpar : parameter Row314CompFiveSelector.root26 (Row314EnvelopeFootprintCover.sub (Row314EnvelopeFootprintCover.sub Row314CompFiveSelector.root46 1 3) 0 3) (45519003131376268859 + 46693320936577302528 * t) = 45519003131376268859 + 46693320936577302528 * t := by
    simp only [parameter, offset, stride, Row314EnvelopeFootprintCover.sub, Row314CompFiveSelector.root26, Row314CompFiveSelector.root46]
    norm_num
  rw [hpar]
  simp only [Row314CompFiveLocate.take26, Row314EnvelopeLocate.locate, tree26, prior26, choices26]
  try dsimp only
  rw [if_neg (by omega : ¬ (45519003131376268859 + 46693320936577302528 * t) % 3 = 0), if_neg (by omega : ¬ (45519003131376268859 + 46693320936577302528 * t) % 3 = 1)]
  rw [show (45519003131376268859 + 46693320936577302528 * t) / 3 = 15173001043792089619 + 15564440312192434176 * t by omega]
  try simp only [Row314EnvelopeLocate.locate]
  try dsimp only
  show (Row314CompFiveLocate.take10 (parameter Row314CompFiveSelector.root10 (Row314EnvelopeFootprintCover.sub Row314CompFiveSelector.root26 2 3) (15173001043792089619 + 15564440312192434176 * t))).map (·.index) = some 2083
  have hpar : parameter Row314CompFiveSelector.root10 (Row314EnvelopeFootprintCover.sub Row314CompFiveSelector.root26 2 3) (15173001043792089619 + 15564440312192434176 * t) = 15173001043792089619 + 15564440312192434176 * t := by
    simp only [parameter, offset, stride, Row314EnvelopeFootprintCover.sub, Row314CompFiveSelector.root10, Row314CompFiveSelector.root26]
    norm_num
  rw [hpar]
  simp only [Row314CompFiveLocate.take10, Row314EnvelopeLocate.locate, tree10, prior10, choices10]
  try dsimp only
  rw [if_neg (by omega : ¬ (15173001043792089619 + 15564440312192434176 * t) % 3 = 0), if_pos (by omega : (15173001043792089619 + 15564440312192434176 * t) % 3 = 1)]
  rw [show (15173001043792089619 + 15564440312192434176 * t) / 3 = 5057667014597363206 + 5188146770730811392 * t by omega]
  try simp only [Row314EnvelopeLocate.locate]
  try dsimp only
  rw [if_neg (by omega : ¬ (5057667014597363206 + 5188146770730811392 * t) % 3 = 0), if_pos (by omega : (5057667014597363206 + 5188146770730811392 * t) % 3 = 1)]
  rw [show (5057667014597363206 + 5188146770730811392 * t) / 3 = 1685889004865787735 + 1729382256910270464 * t by omega]
  try simp only [Row314EnvelopeLocate.locate]
  try dsimp only
  rw [if_neg (by omega : ¬ (1685889004865787735 + 1729382256910270464 * t) % 2 = 0)]
  rw [show (1685889004865787735 + 1729382256910270464 * t) / 2 = 842944502432893867 + 864691128455135232 * t by omega]
  try simp only [Row314EnvelopeLocate.locate]
  try dsimp only
  rw [if_neg (by omega : ¬ (842944502432893867 + 864691128455135232 * t) % 2 = 0)]
  rw [show (842944502432893867 + 864691128455135232 * t) / 2 = 421472251216446933 + 432345564227567616 * t by omega]
  try simp only [Row314EnvelopeLocate.locate]
  try dsimp only
  rw [if_neg (by omega : ¬ (421472251216446933 + 432345564227567616 * t) % 2 = 0)]
  rw [show (421472251216446933 + 432345564227567616 * t) / 2 = 210736125608223466 + 216172782113783808 * t by omega]
  try simp only [Row314EnvelopeLocate.locate]
  simp only [header2083_E, Option.map_some]

theorem pick_F_index (t : ℕ) : (pick (CGWholeClassMergers.hF t / 8)).map (·.index) = some 2083 := by
  have hdiv : CGWholeClassMergers.hF t / 8 = 129511102562922604564 + 420239888429195722752 * t := by simp only [CGWholeClassMergers.hF]; omega
  rw [hdiv]
  rw [pick_eq_take46]
  simp only [Row314CompFiveLocate.take46, Row314EnvelopeLocate.locate, tree46, prior46, choices46]
  try dsimp only
  rw [if_neg (by omega : ¬ (129511102562922604564 + 420239888429195722752 * t) % 3 = 0), if_pos (by omega : (129511102562922604564 + 420239888429195722752 * t) % 3 = 1)]
  rw [show (129511102562922604564 + 420239888429195722752 * t) / 3 = 43170367520974201521 + 140079962809731907584 * t by omega]
  try simp only [Row314EnvelopeLocate.locate]
  try dsimp only
  rw [if_pos (by omega : (43170367520974201521 + 140079962809731907584 * t) % 3 = 0)]
  rw [show (43170367520974201521 + 140079962809731907584 * t) / 3 = 14390122506991400507 + 46693320936577302528 * t by omega]
  try simp only [Row314EnvelopeLocate.locate]
  try dsimp only
  show (Row314CompFiveLocate.take26 (parameter Row314CompFiveSelector.root26 (Row314EnvelopeFootprintCover.sub (Row314EnvelopeFootprintCover.sub Row314CompFiveSelector.root46 1 3) 0 3) (14390122506991400507 + 46693320936577302528 * t))).map (·.index) = some 2083
  have hpar : parameter Row314CompFiveSelector.root26 (Row314EnvelopeFootprintCover.sub (Row314EnvelopeFootprintCover.sub Row314CompFiveSelector.root46 1 3) 0 3) (14390122506991400507 + 46693320936577302528 * t) = 14390122506991400507 + 46693320936577302528 * t := by
    simp only [parameter, offset, stride, Row314EnvelopeFootprintCover.sub, Row314CompFiveSelector.root26, Row314CompFiveSelector.root46]
    norm_num
  rw [hpar]
  simp only [Row314CompFiveLocate.take26, Row314EnvelopeLocate.locate, tree26, prior26, choices26]
  try dsimp only
  rw [if_neg (by omega : ¬ (14390122506991400507 + 46693320936577302528 * t) % 3 = 0), if_neg (by omega : ¬ (14390122506991400507 + 46693320936577302528 * t) % 3 = 1)]
  rw [show (14390122506991400507 + 46693320936577302528 * t) / 3 = 4796707502330466835 + 15564440312192434176 * t by omega]
  try simp only [Row314EnvelopeLocate.locate]
  try dsimp only
  show (Row314CompFiveLocate.take10 (parameter Row314CompFiveSelector.root10 (Row314EnvelopeFootprintCover.sub Row314CompFiveSelector.root26 2 3) (4796707502330466835 + 15564440312192434176 * t))).map (·.index) = some 2083
  have hpar : parameter Row314CompFiveSelector.root10 (Row314EnvelopeFootprintCover.sub Row314CompFiveSelector.root26 2 3) (4796707502330466835 + 15564440312192434176 * t) = 4796707502330466835 + 15564440312192434176 * t := by
    simp only [parameter, offset, stride, Row314EnvelopeFootprintCover.sub, Row314CompFiveSelector.root10, Row314CompFiveSelector.root26]
    norm_num
  rw [hpar]
  simp only [Row314CompFiveLocate.take10, Row314EnvelopeLocate.locate, tree10, prior10, choices10]
  try dsimp only
  rw [if_neg (by omega : ¬ (4796707502330466835 + 15564440312192434176 * t) % 3 = 0), if_pos (by omega : (4796707502330466835 + 15564440312192434176 * t) % 3 = 1)]
  rw [show (4796707502330466835 + 15564440312192434176 * t) / 3 = 1598902500776822278 + 5188146770730811392 * t by omega]
  try simp only [Row314EnvelopeLocate.locate]
  try dsimp only
  rw [if_neg (by omega : ¬ (1598902500776822278 + 5188146770730811392 * t) % 3 = 0), if_pos (by omega : (1598902500776822278 + 5188146770730811392 * t) % 3 = 1)]
  rw [show (1598902500776822278 + 5188146770730811392 * t) / 3 = 532967500258940759 + 1729382256910270464 * t by omega]
  try simp only [Row314EnvelopeLocate.locate]
  try dsimp only
  rw [if_neg (by omega : ¬ (532967500258940759 + 1729382256910270464 * t) % 2 = 0)]
  rw [show (532967500258940759 + 1729382256910270464 * t) / 2 = 266483750129470379 + 864691128455135232 * t by omega]
  try simp only [Row314EnvelopeLocate.locate]
  try dsimp only
  rw [if_neg (by omega : ¬ (266483750129470379 + 864691128455135232 * t) % 2 = 0)]
  rw [show (266483750129470379 + 864691128455135232 * t) / 2 = 133241875064735189 + 432345564227567616 * t by omega]
  try simp only [Row314EnvelopeLocate.locate]
  try dsimp only
  rw [if_neg (by omega : ¬ (133241875064735189 + 432345564227567616 * t) % 2 = 0)]
  rw [show (133241875064735189 + 432345564227567616 * t) / 2 = 66620937532367594 + 216172782113783808 * t by omega]
  try simp only [Row314EnvelopeLocate.locate]
  simp only [header2083_F, Option.map_some]

theorem pick_G_index (t : ℕ) : (pick (CGWholeClassMergers.hG t / 8)).map (·.index) = some 2449 := by
  have hdiv : CGWholeClassMergers.hG t / 8 = 1019040985065898189807629207 + 1339996239280201224570273792 * t := by simp only [CGWholeClassMergers.hG]; omega
  rw [hdiv]
  rw [pick_eq_take46]
  simp only [Row314CompFiveLocate.take46, Row314EnvelopeLocate.locate, tree46, prior46, choices46]
  try dsimp only
  rw [if_pos (by omega : (1019040985065898189807629207 + 1339996239280201224570273792 * t) % 3 = 0)]
  rw [show (1019040985065898189807629207 + 1339996239280201224570273792 * t) / 3 = 339680328355299396602543069 + 446665413093400408190091264 * t by omega]
  try simp only [Row314EnvelopeLocate.locate]
  try dsimp only
  show (Row314CompFiveLocate.take44 (parameter Row314CompFiveSelector.root44 (Row314EnvelopeFootprintCover.sub Row314CompFiveSelector.root46 0 3) (339680328355299396602543069 + 446665413093400408190091264 * t))).map (·.index) = some 2449
  have hpar : parameter Row314CompFiveSelector.root44 (Row314EnvelopeFootprintCover.sub Row314CompFiveSelector.root46 0 3) (339680328355299396602543069 + 446665413093400408190091264 * t) = 339680328355299396602543069 + 446665413093400408190091264 * t := by
    simp only [parameter, offset, stride, Row314EnvelopeFootprintCover.sub, Row314CompFiveSelector.root44, Row314CompFiveSelector.root46]
    norm_num
  rw [hpar]
  simp only [Row314CompFiveLocate.take44, Row314EnvelopeLocate.locate, tree44, prior44, choices44]
  try dsimp only
  rw [if_neg (by omega : ¬ (339680328355299396602543069 + 446665413093400408190091264 * t) % 3 = 0), if_neg (by omega : ¬ (339680328355299396602543069 + 446665413093400408190091264 * t) % 3 = 1)]
  rw [show (339680328355299396602543069 + 446665413093400408190091264 * t) / 3 = 113226776118433132200847689 + 148888471031133469396697088 * t by omega]
  try simp only [Row314EnvelopeLocate.locate]
  try dsimp only
  show (Row314CompFiveLocate.take3 (parameter Row314CompFiveSelector.root3 (Row314EnvelopeFootprintCover.sub Row314CompFiveSelector.root44 2 3) (113226776118433132200847689 + 148888471031133469396697088 * t))).map (·.index) = some 2449
  have hpar : parameter Row314CompFiveSelector.root3 (Row314EnvelopeFootprintCover.sub Row314CompFiveSelector.root44 2 3) (113226776118433132200847689 + 148888471031133469396697088 * t) = 113226776118433132200847689 + 148888471031133469396697088 * t := by
    simp only [parameter, offset, stride, Row314EnvelopeFootprintCover.sub, Row314CompFiveSelector.root3, Row314CompFiveSelector.root44]
    norm_num
  rw [hpar]
  simp only [Row314CompFiveLocate.take3, Row314EnvelopeLocate.locate, tree3, prior3, choices3]
  try dsimp only
  rw [if_pos (by omega : (113226776118433132200847689 + 148888471031133469396697088 * t) % 3 = 0)]
  rw [show (113226776118433132200847689 + 148888471031133469396697088 * t) / 3 = 37742258706144377400282563 + 49629490343711156465565696 * t by omega]
  try simp only [Row314EnvelopeLocate.locate]
  try dsimp only
  rw [if_neg (by omega : ¬ (37742258706144377400282563 + 49629490343711156465565696 * t) % 2 = 0)]
  rw [show (37742258706144377400282563 + 49629490343711156465565696 * t) / 2 = 18871129353072188700141281 + 24814745171855578232782848 * t by omega]
  try simp only [Row314EnvelopeLocate.locate]
  try dsimp only
  rw [if_neg (by omega : ¬ (18871129353072188700141281 + 24814745171855578232782848 * t) % 3 = 0), if_neg (by omega : ¬ (18871129353072188700141281 + 24814745171855578232782848 * t) % 3 = 1)]
  rw [show (18871129353072188700141281 + 24814745171855578232782848 * t) / 3 = 6290376451024062900047093 + 8271581723951859410927616 * t by omega]
  try simp only [Row314EnvelopeLocate.locate]
  try dsimp only
  rw [if_neg (by omega : ¬ (6290376451024062900047093 + 8271581723951859410927616 * t) % 2 = 0)]
  rw [show (6290376451024062900047093 + 8271581723951859410927616 * t) / 2 = 3145188225512031450023546 + 4135790861975929705463808 * t by omega]
  try simp only [Row314EnvelopeLocate.locate]
  try dsimp only
  rw [if_pos (by omega : (3145188225512031450023546 + 4135790861975929705463808 * t) % 2 = 0)]
  rw [show (3145188225512031450023546 + 4135790861975929705463808 * t) / 2 = 1572594112756015725011773 + 2067895430987964852731904 * t by omega]
  try simp only [Row314EnvelopeLocate.locate]
  try dsimp only
  rw [if_neg (by omega : ¬ (1572594112756015725011773 + 2067895430987964852731904 * t) % 2 = 0)]
  rw [show (1572594112756015725011773 + 2067895430987964852731904 * t) / 2 = 786297056378007862505886 + 1033947715493982426365952 * t by omega]
  try simp only [Row314EnvelopeLocate.locate]
  try dsimp only
  rw [if_pos (by omega : (786297056378007862505886 + 1033947715493982426365952 * t) % 2 = 0)]
  rw [show (786297056378007862505886 + 1033947715493982426365952 * t) / 2 = 393148528189003931252943 + 516973857746991213182976 * t by omega]
  try simp only [Row314EnvelopeLocate.locate]
  simp only [header2449_G, Option.map_some]

private theorem parameter_of {t node pa pb c slope fee s : ℕ}
    (hindex : (pick t).map (·.index) = some node)
    (hheader : Row314CompFiveData.header node = some ⟨⟨c, slope⟩, fee⟩)
    (hslope : 0 < slope)
    (hvalue : value ⟨2098, 2304⟩ t = c + slope * pa + (slope * pb) * s) :
    ∃ z, pick t = some z ∧ z.index = node ∧ z.parameter = pa + pb * s := by
  obtain ⟨z, hpick, hh, hval, _⟩ := pick_spec t
  have hz : z.index = node := by rw [hpick] at hindex; simpa using hindex
  rw [hz, hheader] at hh
  have hclaim : z.claim = ⟨⟨c, slope⟩, fee⟩ := Option.some.inj hh.symm
  refine ⟨z, hpick, hz, ?_⟩
  rw [hclaim] at hval
  simp only [value] at hval hvalue
  have hmul : (slope * pb) * s = slope * (pb * s) := by ring
  rw [hmul] at hvalue
  have hdist : slope * (pa + pb * s) = slope * pa + slope * (pb * s) := by ring
  have heq : slope * z.parameter = slope * (pa + pb * s) := by rw [hdist]; omega
  exact Nat.mul_left_cancel hslope heq

theorem pick_C (t : ℕ) : ∃ z, pick (CGWholeClassMergers.hC t / 8) = some z ∧ z.index = 4687 ∧ z.parameter = 51734455458675757 + 72057594037927936 * t := by
  have hdiv : CGWholeClassMergers.hC t / 8 = 603430688469994037762 + 840479776858391445504 * t := by simp only [CGWholeClassMergers.hC]; omega
  rw [hdiv]
  refine parameter_of (t := 603430688469994037762 + 840479776858391445504 * t) ?_ header4687_C (by norm_num) (by simp only [value]; ring)
  have := pick_C_index t
  rwa [hdiv] at this

theorem pick_D (t : ℕ) : ∃ z, pick (CGWholeClassMergers.hD t / 8) = some z ∧ z.index = 3247 ∧ z.parameter = 1143857955473451801868 + 1418309623448535564288 * t := by
  have hdiv : CGWholeClassMergers.hD t / 8 = 92652494393349595951383 + 114883079499331380707328 * t := by simp only [CGWholeClassMergers.hD]; omega
  rw [hdiv]
  refine parameter_of (t := 92652494393349595951383 + 114883079499331380707328 * t) ?_ header3247_D (by norm_num) (by simp only [value]; ring)
  have := pick_D_index t
  rwa [hdiv] at this

theorem pick_E (t : ℕ) : ∃ z, pick (CGWholeClassMergers.hE t / 8) = some z ∧ z.index = 2083 ∧ z.parameter = 632208376824670400 + 648518346341351424 * t := by
  have hdiv : CGWholeClassMergers.hE t / 8 = 409671028182386419732 + 420239888429195722752 * t := by simp only [CGWholeClassMergers.hE]; omega
  rw [hdiv]
  refine parameter_of (t := 409671028182386419732 + 420239888429195722752 * t) ?_ header2083_E (by norm_num) (by simp only [value]; ring)
  have := pick_E_index t
  rwa [hdiv] at this

theorem pick_F (t : ℕ) : ∃ z, pick (CGWholeClassMergers.hF t / 8) = some z ∧ z.index = 2083 ∧ z.parameter = 199862812597102784 + 648518346341351424 * t := by
  have hdiv : CGWholeClassMergers.hF t / 8 = 129511102562922604564 + 420239888429195722752 * t := by simp only [CGWholeClassMergers.hF]; omega
  rw [hdiv]
  refine parameter_of (t := 129511102562922604564 + 420239888429195722752 * t) ?_ header2083_F (by norm_num) (by simp only [value]; ring)
  have := pick_F_index t
  rwa [hdiv] at this

theorem pick_G (t : ℕ) : ∃ z, pick (CGWholeClassMergers.hG t / 8) = some z ∧ z.index = 2449 ∧ z.parameter = 393148528189003931252943 + 516973857746991213182976 * t := by
  have hdiv : CGWholeClassMergers.hG t / 8 = 1019040985065898189807629207 + 1339996239280201224570273792 * t := by simp only [CGWholeClassMergers.hG]; omega
  rw [hdiv]
  refine parameter_of (t := 1019040985065898189807629207 + 1339996239280201224570273792 * t) ?_ header2449_G (by norm_num) (by simp only [value]; ring)
  have := pick_G_index t
  rwa [hdiv] at this


set_option maxRecDepth 100000 in
theorem used_C (t : ℕ) :
    Row314CompFiveGraph.Used 4687 (51734455458675757 + 72057594037927936 * t) (CGRowArithmetic.cC t) := by
  have e : CGRowArithmetic.cC t = value ⟨15333675922, 22039921152⟩ (51734455458675757 + 72057594037927936 * t) := by
    simp only [CGRowArithmetic.cC, CGRowArithmetic.wC]
    simp only [value]
    ring
  rw [e]
  obtain ⟨n, hn⟩ := Option.isSome_iff_exists.mp
    (by decide +kernel : (Row314CompFiveGraph.book.get 4687).isSome = true)
  have hmem : (⟨⟨⟨15333675922, 22039921152⟩, 9, true⟩, none⟩ :
      Row314EnvelopePaths.Edge) ∈ n.edges := by
    have h : (⟨⟨⟨15333675922, 22039921152⟩, 9, true⟩, none⟩ :
        Row314EnvelopePaths.Edge) ∈
        ((Row314CompFiveGraph.book.get 4687).map (·.edges)).getD [] := by
      have hlen : 3 < (((Row314CompFiveGraph.book.get 4687).map (·.edges)).getD []).length := by decide +kernel
      have hget : (((Row314CompFiveGraph.book.get 4687).map (·.edges)).getD [])[3] = (⟨⟨⟨15333675922, 22039921152⟩, 9, true⟩, none⟩ : Row314EnvelopePaths.Edge) := rfl
      rw [← hget]
      exact List.getElem_mem hlen
    rw [hn] at h
    simpa using h
  exact Row314AffineTerminals.Terminal.primitive hn hmem rfl

theorem terminal_C (t : ℕ) :
    Row314CostedPointed.terminal (CGWholeClassMergers.hC t) (CGRowArithmetic.cC t) := by
  obtain ⟨z, hpick, hindex, hparam⟩ := pick_C t
  have hclaim : z.claim = ⟨⟨18696754, 26873856⟩, 795399738544314765787516573461991012808018622103819163152⟩ := by
    obtain ⟨z2, hp2, hh, _, _⟩ := pick_spec (CGWholeClassMergers.hC t / 8)
    rw [hpick] at hp2
    cases Option.some.inj hp2
    rw [hindex, header4687_C] at hh
    exact Option.some.inj hh.symm
  refine ⟨z, hpick, ?_, ?_⟩
  · rw [hindex, hparam]
    exact used_C t
  · rw [hclaim]
    have e : 795399738544314765787516573461991012808018622103819163152 * Row314CommonRank.parent (CGWholeClassMergers.hC t) =
        CGRowArithmetic.cC t + (1105847681676247554881416408964481334744087313588043631002846893241036391939883406 + 1540264077538441509300808112237120964183456983644674035798898264513959290271170560 * t) := by
      simp only [Row314CommonRank.parent, CGWholeClassMergers.hC, CGRowArithmetic.cC, CGRowArithmetic.wC]
      ring
    rw [e]
    exact Nat.le_add_right _ _

theorem discounted_C (t : ℕ)
    (unpaid : ¬ Row314CommonRank.Paid
      (Row314CostedPointed.oldWeight Row314FootRank.high
        Row314TwoFamilyIndependentPointed.fee) (CGWholeClassMergers.hC t)) :
    Row314BatchPointed.Discounted (CGRowArithmetic.cC t) :=
  CGNotShield.discounted_C t unpaid (terminal_C t)


set_option maxRecDepth 100000 in
theorem used_D (t : ℕ) :
    Row314CompFiveGraph.Used 3247 (1143857955473451801868 + 1418309623448535564288 * t) (CGRowArithmetic.cD t) := by
  have e : CGRowArithmetic.cD t = value ⟨56666962, 60466176⟩ (1143857955473451801868 + 1418309623448535564288 * t) := by
    simp only [CGRowArithmetic.cD, CGRowArithmetic.wD]
    simp only [value]
    ring
  rw [e]
  obtain ⟨n, hn⟩ := Option.isSome_iff_exists.mp
    (by decide +kernel : (Row314CompFiveGraph.book.get 3247).isSome = true)
  have hmem : (⟨⟨⟨56666962, 60466176⟩, 10, true⟩, none⟩ :
      Row314EnvelopePaths.Edge) ∈ n.edges := by
    have h : (⟨⟨⟨56666962, 60466176⟩, 10, true⟩, none⟩ :
        Row314EnvelopePaths.Edge) ∈
        ((Row314CompFiveGraph.book.get 3247).map (·.edges)).getD [] := by
      have hlen : 13 < (((Row314CompFiveGraph.book.get 3247).map (·.edges)).getD []).length := by decide +kernel
      have hget : (((Row314CompFiveGraph.book.get 3247).map (·.edges)).getD [])[13] = (⟨⟨⟨56666962, 60466176⟩, 10, true⟩, none⟩ : Row314EnvelopePaths.Edge) := rfl
      rw [← hget]
      exact List.getElem_mem hlen
    rw [hn] at h
    simpa using h
  exact Row314AffineTerminals.Terminal.primitive hn hmem rfl

theorem terminal_D (t : ℕ) :
    Row314CostedPointed.terminal (CGWholeClassMergers.hD t) (CGRowArithmetic.cD t) := by
  obtain ⟨z, hpick, hindex, hparam⟩ := pick_D t
  have hclaim : z.claim = ⟨⟨174898, 186624⟩, 22283256476504596343729088608⟩ := by
    obtain ⟨z2, hp2, hh, _, _⟩ := pick_spec (CGWholeClassMergers.hD t / 8)
    rw [hpick] at hp2
    cases Option.some.inj hp2
    rw [hindex, header3247_D] at hh
    exact Option.some.inj hh.symm
  refine ⟨z, hpick, ?_, ?_⟩
  · rw [hindex, hparam]
    exact used_D t
  · rw [hclaim]
    have e : 22283256476504596343729088608 * Row314CommonRank.parent (CGWholeClassMergers.hD t) =
        CGRowArithmetic.cD t + (4756836777419319978755918510452627382713504979805382510 + 5898168864677994413617817647716071940730584140724830208 * t) := by
      simp only [Row314CommonRank.parent, CGWholeClassMergers.hD, CGRowArithmetic.cD, CGRowArithmetic.wD]
      ring
    rw [e]
    exact Nat.le_add_right _ _

theorem discounted_D (t : ℕ)
    (unpaid : ¬ Row314CommonRank.Paid
      (Row314CostedPointed.oldWeight Row314FootRank.high
        Row314TwoFamilyIndependentPointed.fee) (CGWholeClassMergers.hD t)) :
    Row314BatchPointed.Discounted (CGRowArithmetic.cD t) :=
  CGNotShield.discounted_D t unpaid (terminal_D t)


set_option maxRecDepth 100000 in
theorem used_E (t : ℕ) :
    Row314CompFiveGraph.Used 2083 (632208376824670400 + 648518346341351424 * t) (CGRowArithmetic.cE t) := by
  have e : CGRowArithmetic.cE t = value ⟨9822610, 11943936⟩ (632208376824670400 + 648518346341351424 * t) := by
    simp only [CGRowArithmetic.cE, CGRowArithmetic.wE]
    simp only [value]
    ring
  rw [e]
  obtain ⟨n, hn⟩ := Option.isSome_iff_exists.mp
    (by decide +kernel : (Row314CompFiveGraph.book.get 2083).isSome = true)
  have hmem : (⟨⟨⟨9822610, 11943936⟩, 14, false⟩, none⟩ :
      Row314EnvelopePaths.Edge) ∈ n.edges := by
    have h : (⟨⟨⟨9822610, 11943936⟩, 14, false⟩, none⟩ :
        Row314EnvelopePaths.Edge) ∈
        ((Row314CompFiveGraph.book.get 2083).map (·.edges)).getD [] := by
      have hlen : 0 < (((Row314CompFiveGraph.book.get 2083).map (·.edges)).getD []).length := by decide +kernel
      have hget : (((Row314CompFiveGraph.book.get 2083).map (·.edges)).getD [])[0] = (⟨⟨⟨9822610, 11943936⟩, 14, false⟩, none⟩ : Row314EnvelopePaths.Edge) := rfl
      rw [← hget]
      exact List.getElem_mem hlen
    rw [hn] at h
    simpa using h
  exact Row314AffineTerminals.Terminal.primitive hn hmem rfl

theorem terminal_E (t : ℕ) :
    Row314CostedPointed.terminal (CGWholeClassMergers.hE t) (CGRowArithmetic.cE t) := by
  obtain ⟨z, hpick, hindex, hparam⟩ := pick_E t
  have hclaim : z.claim = ⟨⟨1227826, 1492992⟩, 7017675220724984185245724938506180⟩ := by
    obtain ⟨z2, hp2, hh, _, _⟩ := pick_spec (CGWholeClassMergers.hE t / 8)
    rw [hpick] at hp2
    cases Option.some.inj hp2
    rw [hindex, header2083_E] at hh
    exact Option.some.inj hh.symm
  refine ⟨z, hpick, ?_, ?_⟩
  · rw [hindex, hparam]
    exact used_E t
  · rw [hclaim]
    have e : 7017675220724984185245724938506180 * Row314CommonRank.parent (CGWholeClassMergers.hE t) =
        CGRowArithmetic.cE t + (6623857666078755459401667469687933338100748744791391871670 + 6794742647323696484061608641797771367578047800518509592576 * t) := by
      simp only [Row314CommonRank.parent, CGWholeClassMergers.hE, CGRowArithmetic.cE, CGRowArithmetic.wE]
      ring
    rw [e]
    exact Nat.le_add_right _ _

theorem discounted_E (t : ℕ)
    (unpaid : ¬ Row314CommonRank.Paid
      (Row314CostedPointed.oldWeight Row314FootRank.high
        Row314TwoFamilyIndependentPointed.fee) (CGWholeClassMergers.hE t)) :
    Row314BatchPointed.Discounted (CGRowArithmetic.cE t) :=
  CGNotShield.discounted_E t unpaid (terminal_E t)


set_option maxRecDepth 100000 in
theorem used_F (t : ℕ) :
    Row314CompFiveGraph.Used 2083 (199862812597102784 + 648518346341351424 * t) (CGRowArithmetic.cF t) := by
  have e : CGRowArithmetic.cF t = value ⟨9822610, 11943936⟩ (199862812597102784 + 648518346341351424 * t) := by
    simp only [CGRowArithmetic.cF, CGRowArithmetic.wF]
    simp only [value]
    ring
  rw [e]
  obtain ⟨n, hn⟩ := Option.isSome_iff_exists.mp
    (by decide +kernel : (Row314CompFiveGraph.book.get 2083).isSome = true)
  have hmem : (⟨⟨⟨9822610, 11943936⟩, 14, false⟩, none⟩ :
      Row314EnvelopePaths.Edge) ∈ n.edges := by
    have h : (⟨⟨⟨9822610, 11943936⟩, 14, false⟩, none⟩ :
        Row314EnvelopePaths.Edge) ∈
        ((Row314CompFiveGraph.book.get 2083).map (·.edges)).getD [] := by
      have hlen : 0 < (((Row314CompFiveGraph.book.get 2083).map (·.edges)).getD []).length := by decide +kernel
      have hget : (((Row314CompFiveGraph.book.get 2083).map (·.edges)).getD [])[0] = (⟨⟨⟨9822610, 11943936⟩, 14, false⟩, none⟩ : Row314EnvelopePaths.Edge) := rfl
      rw [← hget]
      exact List.getElem_mem hlen
    rw [hn] at h
    simpa using h
  exact Row314AffineTerminals.Terminal.primitive hn hmem rfl

theorem terminal_F (t : ℕ) :
    Row314CostedPointed.terminal (CGWholeClassMergers.hF t) (CGRowArithmetic.cF t) := by
  obtain ⟨z, hpick, hindex, hparam⟩ := pick_F t
  have hclaim : z.claim = ⟨⟨1227826, 1492992⟩, 7017675220724984185245724938506180⟩ := by
    obtain ⟨z2, hp2, hh, _, _⟩ := pick_spec (CGWholeClassMergers.hF t / 8)
    rw [hpick] at hp2
    cases Option.some.inj hp2
    rw [hindex, header2083_F] at hh
    exact Option.some.inj hh.symm
  refine ⟨z, hpick, ?_, ?_⟩
  · rw [hindex, hparam]
    exact used_F t
  · rw [hclaim]
    have e : 7017675220724984185245724938506180 * Row314CommonRank.parent (CGWholeClassMergers.hF t) =
        CGRowArithmetic.cF t + (2094029234529624470027261708489419093048716877779052143286 + 6794742647323696484061608641797771367578047800518509592576 * t) := by
      simp only [Row314CommonRank.parent, CGWholeClassMergers.hF, CGRowArithmetic.cF, CGRowArithmetic.wF]
      ring
    rw [e]
    exact Nat.le_add_right _ _

theorem discounted_F (t : ℕ)
    (unpaid : ¬ Row314CommonRank.Paid
      (Row314CostedPointed.oldWeight Row314FootRank.high
        Row314TwoFamilyIndependentPointed.fee) (CGWholeClassMergers.hF t)) :
    Row314BatchPointed.Discounted (CGRowArithmetic.cF t) :=
  CGNotShield.discounted_F t unpaid (terminal_F t)


set_option maxRecDepth 100000 in
theorem used_G (t : ℕ) :
    Row314CompFiveGraph.Used 2449 (393148528189003931252943 + 516973857746991213182976 * t) (CGRowArithmetic.cG t) := by
  have e : CGRowArithmetic.cG t = value ⟨17545618, 47775744⟩ (393148528189003931252943 + 516973857746991213182976 * t) := by
    simp only [CGRowArithmetic.cG, CGRowArithmetic.wG]
    simp only [value]
    ring
  rw [e]
  obtain ⟨n, hn⟩ := Option.isSome_iff_exists.mp
    (by decide +kernel : (Row314CompFiveGraph.book.get 2449).isSome = true)
  have hmem : (⟨⟨⟨17545618, 47775744⟩, 16, true⟩, none⟩ :
      Row314EnvelopePaths.Edge) ∈ n.edges := by
    have h : (⟨⟨⟨17545618, 47775744⟩, 16, true⟩, none⟩ :
        Row314EnvelopePaths.Edge) ∈
        ((Row314CompFiveGraph.book.get 2449).map (·.edges)).getD [] := by
      have hlen : 11 < (((Row314CompFiveGraph.book.get 2449).map (·.edges)).getD []).length := by decide +kernel
      have hget : (((Row314CompFiveGraph.book.get 2449).map (·.edges)).getD [])[11] = (⟨⟨⟨17545618, 47775744⟩, 16, true⟩, none⟩ : Row314EnvelopePaths.Edge) := rfl
      rw [← hget]
      exact List.getElem_mem hlen
    rw [hn] at h
    simpa using h
  exact Row314AffineTerminals.Terminal.primitive hn hmem rfl

theorem terminal_G (t : ℕ) :
    Row314CostedPointed.terminal (CGWholeClassMergers.hG t) (CGRowArithmetic.cG t) := by
  obtain ⟨z, hpick, hindex, hparam⟩ := pick_G t
  have hclaim : z.claim = ⟨⟨2193202, 5971968⟩, 166020759092698546176⟩ := by
    obtain ⟨z2, hp2, hh, _, _⟩ := pick_spec (CGWholeClassMergers.hG t / 8)
    rw [hpick] at hp2
    cases Option.some.inj hp2
    rw [hindex, header2449_G] at hh
    exact Option.some.inj hh.symm
  refine ⟨z, hpick, ?_, ?_⟩
  · rw [hindex, hparam]
    exact used_G t
  · rw [hclaim]
    have e : 166020759092698546176 * Row314CommonRank.parent (CGWholeClassMergers.hG t) =
        CGRowArithmetic.cG t + (389795230972135757467708478111589454593360284960366 + 512564412272625387020732341454912538012931036545024 * t) := by
      simp only [Row314CommonRank.parent, CGWholeClassMergers.hG, CGRowArithmetic.cG, CGRowArithmetic.wG]
      ring
    rw [e]
    exact Nat.le_add_right _ _

theorem discounted_G (t : ℕ)
    (unpaid : ¬ Row314CommonRank.Paid
      (Row314CostedPointed.oldWeight Row314FootRank.high
        Row314TwoFamilyIndependentPointed.fee) (CGWholeClassMergers.hG t)) :
    Row314BatchPointed.Discounted (CGRowArithmetic.cG t) :=
  CGNotShield.discounted_G t unpaid (terminal_G t)

#print axioms terminal_C
#print axioms discounted_G

end CollatzConjecture.CGTerminal
