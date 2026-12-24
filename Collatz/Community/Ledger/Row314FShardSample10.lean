import Collatz.Community.Ledger.Row314FootData
import Collatz.Community.Ledger.Row314CarrySixCatalog
import Collatz.Community.Ledger.Row314RebookCompSixCore
import Collatz.Community.Ledger.Row314TwoFamilyIndependentOneBooks
import Collatz.Community.Ledger.Row314JointOwnOne
import Collatz.Community.Ledger.Row314TwoFamilyIndependentFootprints
import Collatz.Community.Ledger.Row314FShieldConstructor

/-!
# F Shield shared catalogue facts + sample 10 records

Shared gate/ticket/seeds facts format plus the first 10 F Shield records,
each discharged through the landed generic constructor
`Row314FShieldConstructor.shield_F_of_gate_ticket`.  Chain: landed Row314
catalogue modules + generic constructor -> these shared facts/records ->
Row314 ray15 F assembly (15815 records) -> Remaining / `noDivergentOrbit`
callback.  The full assembly and callback remain open; Collatz is not proved.
-/

namespace CollatzConjecture.Row314FShardSample10
set_option exponentiation.threshold 2048
set_option maxRecDepth 30000
set_option maxHeartbeats 40000000

-- shared facts against landed lists (decide +kernel; untested)
theorem seeds_b243_217 : Row314RebookCompSix.seeds Row314FootRank.b243_217 ≠ Row314RebookCompSix.seeds Row314FootRank.b81_28 := by decide +kernel
theorem gate_b243_217_0 : (Row314FootRank.b243_217[0]'(by decide)).form = ⟨3770002, 1990656⟩ ∧ Row314FootRank.b243_217[0]'(by decide) ∈ Row314FootRank.b243_217 := ⟨by decide +kernel, List.getElem_mem _⟩
theorem ticket_tickets729_681_0 : (Row314JointOwnOne.tickets729_681[0]'(by decide)).gate.form = ⟨73019314, 37748736⟩ ∧ Row314JointOwnOne.tickets729_681[0]'(by decide) ∈ Row314JointOwnOne.tickets729_681 := ⟨by decide +kernel, List.getElem_mem _⟩
theorem seeds_b59049_41082 : Row314RebookCompSix.seeds Row314FootRank.b59049_41082 ≠ Row314RebookCompSix.seeds Row314FootRank.b81_28 := by decide +kernel
theorem gate_b59049_41082_1 : (Row314FootRank.b59049_41082[1]'(by decide)).form = ⟨96017554, 56623104⟩ ∧ Row314FootRank.b59049_41082[1]'(by decide) ∈ Row314FootRank.b59049_41082 := ⟨by decide +kernel, List.getElem_mem _⟩
theorem ticket_replace243_119_0 : (Row314IndependentOwnOne.replace243_119[0]'(by decide)).gate.form = ⟨1977778, 1327104⟩ ∧ Row314IndependentOwnOne.replace243_119[0]'(by decide) ∈ Row314IndependentOwnOne.replace243_119 := ⟨by decide +kernel, List.getElem_mem _⟩
theorem seeds_b729_494 : Row314RebookCompSix.seeds Row314FootRank.b729_494 ≠ Row314RebookCompSix.seeds Row314FootRank.b81_28 := by decide +kernel
theorem gate_b729_494_0 : (Row314FootRank.b729_494[0]'(by decide)).form = ⟨31669714, 18874368⟩ ∧ Row314FootRank.b729_494[0]'(by decide) ∈ Row314FootRank.b729_494 := ⟨by decide +kernel, List.getElem_mem _⟩
theorem ticket_replace729_528_0 : (Row314IndependentOwnOne.replace729_528[0]'(by decide)).gate.form = ⟨585871282, 339738624⟩ ∧ Row314IndependentOwnOne.replace729_528[0]'(by decide) ∈ Row314IndependentOwnOne.replace729_528 := ⟨by decide +kernel, List.getElem_mem _⟩
theorem seeds_b81_19 : Row314RebookCompSix.seeds Row314FootRank.b81_19 ≠ Row314RebookCompSix.seeds Row314FootRank.b81_28 := by decide +kernel
theorem gate_b81_19_0 : (Row314FootRank.b81_19[0]'(by decide)).form = ⟨820882, 663552⟩ ∧ Row314FootRank.b81_19[0]'(by decide) ∈ Row314FootRank.b81_19 := ⟨by decide +kernel, List.getElem_mem _⟩
theorem ticket_replace729_653_10 : (Row314IndependentOwnOne.replace729_653[10]'(by decide)).gate.form = ⟨1288250290, 679477248⟩ ∧ Row314IndependentOwnOne.replace729_653[10]'(by decide) ∈ Row314IndependentOwnOne.replace729_653 := ⟨by decide +kernel, List.getElem_mem _⟩
theorem seeds_b81_73 : Row314RebookCompSix.seeds Row314FootRank.b81_73 ≠ Row314RebookCompSix.seeds Row314FootRank.b81_28 := by decide +kernel
theorem gate_b81_73_0 : (Row314FootRank.b81_73[0]'(by decide)).form = ⟨1263250, 663552⟩ ∧ Row314FootRank.b81_73[0]'(by decide) ∈ Row314FootRank.b81_73 := ⟨by decide +kernel, List.getElem_mem _⟩
theorem ticket_replace729_308_0 : (Row314IndependentOwnOne.replace729_308[0]'(by decide)).gate.form = ⟨1718554546, 1207959552⟩ ∧ Row314IndependentOwnOne.replace729_308[0]'(by decide) ∈ Row314IndependentOwnOne.replace729_308 := ⟨by decide +kernel, List.getElem_mem _⟩
theorem seeds_b729_434 : Row314RebookCompSix.seeds Row314FootRank.b729_434 ≠ Row314RebookCompSix.seeds Row314FootRank.b81_28 := by decide +kernel
theorem gate_b729_434_0 : (Row314FootRank.b729_434[0]'(by decide)).form = ⟨481860370, 301989888⟩ ∧ Row314FootRank.b729_434[0]'(by decide) ∈ Row314FootRank.b729_434 := ⟨by decide +kernel, List.getElem_mem _⟩
theorem ticket_replace729_550_10 : (Row314IndependentOwnOne.replace729_550[10]'(by decide)).gate.form = ⟨1184450482, 429981696⟩ ∧ Row314IndependentOwnOne.replace729_550[10]'(by decide) ∈ Row314IndependentOwnOne.replace729_550 := ⟨by decide +kernel, List.getElem_mem _⟩
theorem seeds_b729_269 : Row314RebookCompSix.seeds Row314FootRank.b729_269 ≠ Row314RebookCompSix.seeds Row314FootRank.b81_28 := by decide +kernel
theorem gate_b729_269_0 : (Row314FootRank.b729_269[0]'(by decide)).form = ⟨6461074, 4718592⟩ ∧ Row314FootRank.b729_269[0]'(by decide) ∈ Row314FootRank.b729_269 := ⟨by decide +kernel, List.getElem_mem _⟩
theorem ticket_replace2187_1880_0 : (Row314IndependentOwnOne.replace2187_1880[0]'(by decide)).gate.form = ⟨710784946, 382205952⟩ ∧ Row314IndependentOwnOne.replace2187_1880[0]'(by decide) ∈ Row314IndependentOwnOne.replace2187_1880 := ⟨by decide +kernel, List.getElem_mem _⟩
theorem seeds_b81_37 : Row314RebookCompSix.seeds Row314FootRank.b81_37 ≠ Row314RebookCompSix.seeds Row314FootRank.b81_28 := by decide +kernel
theorem gate_b81_37_0 : (Row314FootRank.b81_37[0]'(by decide)).form = ⟨968338, 663552⟩ ∧ Row314FootRank.b81_37[0]'(by decide) ∈ Row314FootRank.b81_37 := ⟨by decide +kernel, List.getElem_mem _⟩
theorem ticket_replace243_129_0 : (Row314IndependentOwnOne.replace243_129[0]'(by decide)).gate.form = ⟨7226290, 4718592⟩ ∧ Row314IndependentOwnOne.replace243_129[0]'(by decide) ∈ Row314IndependentOwnOne.replace243_129 := ⟨by decide +kernel, List.getElem_mem _⟩
theorem seeds_b81_69 : Row314RebookCompSix.seeds Row314FootRank.b81_69 ≠ Row314RebookCompSix.seeds Row314FootRank.b81_28 := by decide +kernel
theorem gate_b81_69_0 : (Row314FootRank.b81_69[0]'(by decide)).form = ⟨8750098, 4718592⟩ ∧ Row314FootRank.b81_69[0]'(by decide) ∈ Row314FootRank.b81_69 := ⟨by decide +kernel, List.getElem_mem _⟩
theorem ticket_replace243_126_12 : (Row314IndependentOwnOne.replace243_126[12]'(by decide)).gate.form = ⟨193536946, 127401984⟩ ∧ Row314IndependentOwnOne.replace243_126[12]'(by decide) ∈ Row314IndependentOwnOne.replace243_126 := ⟨by decide +kernel, List.getElem_mem _⟩
theorem seeds_b243_77 : Row314RebookCompSix.seeds Row314FootRank.b243_77 ≠ Row314RebookCompSix.seeds Row314FootRank.b81_28 := by decide +kernel
theorem gate_b243_77_14 : (Row314FootRank.b243_77[14]'(by decide)).form = ⟨13989970, 10616832⟩ ∧ Row314FootRank.b243_77[14]'(by decide) ∈ Row314FootRank.b243_77 := ⟨by decide +kernel, List.getElem_mem _⟩
theorem ticket_replace729_462_0 : (Row314IndependentOwnOne.replace729_462[0]'(by decide)).gate.form = ⟨34694578, 21233664⟩ ∧ Row314IndependentOwnOne.replace729_462[0]'(by decide) ∈ Row314IndependentOwnOne.replace729_462 := ⟨by decide +kernel, List.getElem_mem _⟩
-- per-record Shield packages (landed names; untested)
-- f_idx=0 tier=1 book=b243_217 gi=0 tb=tickets729_681 ti=0
theorem shield_f0 : ∀ k, Row314TwoFamilyIndependentFootprints.Shield (175104563126366178690706 + 242058175735216736305152 * k) ∧ (175104563126366178690706 + 242058175735216736305152 * k) % 576 = 82 :=
  Row314FShieldConstructor.shield_F_of_gate_ticket (α := 87963245847783934) (β := 121597189939003392) (γ := 2609261320924253) (δ := 3606947894919168)
    .of243_217 .b243_217 seeds_b243_217
    gate_b243_217_0.2 gate_b243_217_0.1
    .btickets729_681 ticket_tickets729_681_0.2 ticket_tickets729_681_0.1
    (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
-- f_idx=1147 tier=3 book=b59049_41082 gi=1 tb=replace243_119 ti=0
theorem shield_f1147 : ∀ k, Row314TwoFamilyIndependentFootprints.Shield (212512086093509778086632594 + 293768974166354889453600768 * k) ∧ (212512086093509778086632594 + 293768974166354889453600768 * k) % 576 = 82 :=
  Row314FShieldConstructor.shield_F_of_gate_ticket (α := 3753098489505446010) (β := 5188146770730811392) (γ := 769502474676413477584) (δ := 1063732217586401673216)
    .of59049_41082 .b59049_41082 seeds_b59049_41082
    gate_b59049_41082_1.2 gate_b59049_41082_1.1
    .breplace243_119 ticket_replace243_119_0.2 ticket_replace243_119_0.1
    (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
-- f_idx=483 tier=2 book=b729_494 gi=0 tb=replace729_528 ti=0
theorem shield_f483 : ∀ k, Row314TwoFamilyIndependentFootprints.Shield (119538048427599241263922642 + 165245047968574625317650432 * k) ∧ (119538048427599241263922642 + 165245047968574625317650432 * k) % 576 = 82 :=
  Row314FShieldConstructor.shield_F_of_gate_ticket (α := 6333353701040439671) (β := 8754997675608244224) (γ := 62622271702182080) (δ := 86566749478060032)
    .of729_494 .b729_494 seeds_b729_494
    gate_b729_494_0.2 gate_b729_494_0.1
    .breplace729_528 ticket_replace729_528_0.2 ticket_replace729_528_0.1
    (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
-- f_idx=3836 tier=1 book=b81_19 gi=0 tb=replace729_653 ti=10
theorem shield_f3836 : ∀ k, Row314TwoFamilyIndependentFootprints.Shield (4427335126948118897231506 + 6120186961799060196950016 * k) ∧ (4427335126948118897231506 + 6120186961799060196950016 * k) % 576 = 82 :=
  Row314FShieldConstructor.shield_F_of_gate_ticket (α := 6672175092454124012) (β := 9223372036854775808) (γ := 3665135243657659) (δ := 5066549580791808)
    .of81_19 .b81_19 seeds_b81_19
    gate_b81_19_0.2 gate_b81_19_0.1
    .breplace729_653 ticket_replace729_653_10.2 ticket_replace729_653_10.1
    (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
-- f_idx=11634 tier=0 book=b81_73 gi=0 tb=replace729_308 ti=0
theorem shield_f11634 : ∀ k, Row314TwoFamilyIndependentFootprints.Shield (9961504035633263978137234 + 13770420664047885443137536 * k) ∧ (9961504035633263978137234 + 13770420664047885443137536 * k) % 576 = 82 :=
  Row314FShieldConstructor.shield_F_of_gate_ticket (α := 15012393958021773692) (β := 20752587082923245568) (γ := 4638686792754224) (δ := 6412351813189632)
    .of81_73 .b81_73 seeds_b81_73
    gate_b81_73_0.2 gate_b81_73_0.1
    .breplace729_308 ticket_replace729_308_0.2 ticket_replace729_308_0.1
    (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
-- f_idx=2 tier=3 book=b729_434 gi=0 tb=replace729_550 ti=10
theorem shield_f2 : ∀ k, Row314TwoFamilyIndependentFootprints.Shield (9455646408823768027274002 + 13071141489701703760478208 * k) ∧ (9455646408823768027274002 + 13071141489701703760478208 * k) % 576 = 82 :=
  Row314FShieldConstructor.shield_F_of_gate_ticket (α := 31311135851091039) (β := 43283374739030016) (γ := 244618248836646) (δ := 338151365148672)
    .of729_434 .b729_434 seeds_b729_434
    gate_b729_434_0.2 gate_b729_434_0.1
    .breplace729_550 ticket_replace729_550_10.2 ticket_replace729_550_10.1
    (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
-- f_idx=7 tier=3 book=b729_269 gi=0 tb=replace2187_1880 ti=0
theorem shield_f7 : ∀ k, Row314TwoFamilyIndependentFootprints.Shield (3320501345211088688551570 + 4590140221349295147712512 * k) ∧ (3320501345211088688551570 + 4590140221349295147712512 * k) % 576 = 82 :=
  Row314FShieldConstructor.shield_F_of_gate_ticket (α := 703705966782270788) (β := 972777519512027136) (γ := 6184915723672300) (δ := 8549802417586176)
    .of729_269 .b729_269 seeds_b729_269
    gate_b729_269_0.2 gate_b729_269_0.1
    .breplace2187_1880 ticket_replace2187_1880_0.2 ticket_replace2187_1880_0.1
    (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
-- f_idx=9 tier=1 book=b81_37 gi=0 tb=replace243_129 ti=0
theorem shield_f9 : ∀ k, Row314TwoFamilyIndependentFootprints.Shield (98496316758580919535250 + 136157723851059414171648 * k) ∧ (98496316758580919535250 + 136157723851059414171648 * k) % 576 = 82 :=
  Row314FShieldConstructor.shield_F_of_gate_ticket (α := 148437977368135306) (β := 205195258022068224) (γ := 11741675944159139) (δ := 16231265527136256)
    .of81_37 .b81_37 seeds_b81_37
    gate_b81_37_0.2 gate_b81_37_0.1
    .breplace243_129 ticket_replace243_129_0.2 ticket_replace243_129_0.1
    (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
-- f_idx=10 tier=3 book=b81_69 gi=0 tb=replace243_126 ti=12
theorem shield_f10 : ∀ k, Row314TwoFamilyIndependentFootprints.Shield (1475778375649373441066002 + 2040062320599686732316672 * k) ∧ (1475778375649373441066002 + 2040062320599686732316672 * k) % 576 = 82 :=
  Row314FShieldConstructor.shield_F_of_gate_ticket (α := 312758207458787162) (β := 432345564227567616) (γ := 916283810914414) (δ := 1266637395197952)
    .of81_69 .b81_69 seeds_b81_69
    gate_b81_69_0.2 gate_b81_69_0.1
    .breplace243_126 ticket_replace243_126_12.2 ticket_replace243_126_12.1
    (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
-- f_idx=11 tier=1 book=b243_77 gi=14 tb=replace729_462 ti=0
theorem shield_f11 : ∀ k, Row314TwoFamilyIndependentFootprints.Shield (2490376008908317505845330 + 3442605166011971360784384 * k) ∧ (2490376008908317505845330 + 3442605166011971360784384 * k) % 576 = 82 :=
  Row314FShieldConstructor.shield_F_of_gate_ticket (α := 234568655594090355) (β := 324259173170675712) (γ := 12369831447344607) (δ := 17099604835172352)
    .of243_77 .b243_77 seeds_b243_77
    gate_b243_77_14.2 gate_b243_77_14.1
    .breplace729_462 ticket_replace729_462_0.2 ticket_replace729_462_0.1
    (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)

end CollatzConjecture.Row314FShardSample10
