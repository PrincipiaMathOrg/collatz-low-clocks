-- Bulk F shard (64 records, f_idx 0..63),
-- part think-cadfddb1e4f5. Template: landed-comp/landed.lean (imports,
-- set_options, generic theorem verbatim). UNTESTED against landed
-- modules; names/forms/seeds verified in shield/ dumps by gen.py.
-- Namespace stem Row314FShardBulk64 is a placeholder (parent to rename).
import Collatz.Community.Ledger.Row314FootData
import Collatz.Community.Ledger.Row314CarrySixCatalog
import Collatz.Community.Ledger.Row314RebookCompSixCore
import Collatz.Community.Ledger.Row314TwoFamilyIndependentOneBooks
import Collatz.Community.Ledger.Row314JointOwnOne
import Collatz.Community.Ledger.Row314TwoFamilyIndependentFootprints

namespace CollatzConjecture.Row314FShardBulk64
set_option exponentiation.threshold 2048
set_option maxRecDepth 30000
set_option maxHeartbeats 40000000

theorem shield_F_of_gate_ticket
    {Gl : List ThreeHeightSixGateCertificates.Gate}
    {Tl : List Row314FootOne.Ticket}
    {g : ThreeHeightSixGateCertificates.Gate} {r : Row314FootOne.Ticket}
    {gc gs fc fs tc ts D0 Ds α β γ δ : Nat}
    (hComp : Row314FootRank.CompanionBook Gl) (hBook : Row314CarrySix.Book ⟨fc, fs⟩ Gl)
    (hSeeds : Row314RebookCompSix.seeds Gl ≠ Row314RebookCompSix.seeds Row314FootRank.b81_28)
    (hg_mem : g ∈ Gl) (hg_form : g.form = ⟨gc, gs⟩)
    (hUsed : Row314TwoFamilyIndependentOne.Used Tl) (hr_mem : r ∈ Tl) (hr_form : r.gate.form = ⟨tc, ts⟩)
    (hD0 : D0 = gc + gs * α) (hDs : Ds = gs * β)
    (hsrc0 : fc + fs * α = tc + ts * γ) (hsrc1 : fs * β = ts * δ)
    (hD576 : D0 % 576 = 82) (hDs576 : Ds % 576 = 0)
    (h946 : (fc + fs * α) % 4608 = 946) (h946s : (fs * β) % 4608 = 0) :
    ∀ k, Row314TwoFamilyIndependentFootprints.Shield (D0 + Ds * k) ∧ (D0 + Ds * k) % 576 = 82 := by
  intro k
  have h576 : (D0 + Ds * k) % 576 = 82 := by
    have h : (Ds * k) % 576 = 0 := by rw [Nat.mul_mod, hDs576]; simp
    omega
  have hD_eq : D0 + Ds * k = gc + gs * (α + β * k) := by
    rw [hD0, hDs, Nat.mul_add, Nat.mul_assoc, Nat.add_assoc]
  have hcong : (D0 + Ds * k) % g.form.slope
      = g.form.constant % g.form.slope := by
    rw [hg_form, hD_eq]
    exact Nat.add_mul_mod_self_left gc gs (α + β * k)
  have legacy : Row314RebookCompSix.LegacyH1 (D0 + Ds * k) :=
    ⟨h576, Gl, hComp, hSeeds, g, hg_mem, hcong⟩
  have hsrc_eq : fc + fs * (α + β * k) = tc + ts * (γ + δ * k) := by
    have h := congrArg (· * k) hsrc1
    have e1 : fc + fs * (α + β * k) = (fc + fs * α) + (fs * β) * k := by
      rw [Nat.mul_add, Nat.mul_assoc, Nat.add_assoc]
    have e2 : tc + ts * (γ + δ * k) = (tc + ts * γ) + (ts * δ) * k := by
      rw [Nat.mul_add, Nat.mul_assoc, Nat.add_assoc]
    rw [e1, e2, hsrc0, h]
  have h946k : (fc + fs * (α + β * k)) % 4608 = 946 := by
    have e1 : fc + fs * (α + β * k) = (fc + fs * α) + (fs * β) * k := by
      rw [Nat.mul_add, Nat.mul_assoc, Nat.add_assoc]
    have h : ((fs * β) * k) % 4608 = 0 := by rw [Nat.mul_mod, h946s]; simp
    omega
  have cheap : Row314TwoFamilyIndependentFootprints.CheapSix (fc + fs * (α + β * k)) :=
    Or.inl ⟨h946k, Tl, hUsed, r, hr_mem, γ + δ * k,
      by rw [hr_form]; exact hsrc_eq⟩
  have edge : Row314CarrySix.Edge (fc + fs * (α + β * k)) (D0 + Ds * k) :=
    ⟨⟨fc, fs⟩, Gl, hBook, g, hg_mem, α + β * k, rfl,
      by rw [hg_form]; exact hD_eq⟩
  exact ⟨.seed (.seed (Or.inl legacy))
    (Or.inr ⟨fc + fs * (α + β * k), cheap, edge⟩), h576⟩
-- shared facts against landed lists (decide +kernel; untested)
theorem seeds_b243_217 : Row314RebookCompSix.seeds Row314FootRank.b243_217 ≠ Row314RebookCompSix.seeds Row314FootRank.b81_28 := by decide +kernel
theorem gate_b243_217_0 : (Row314FootRank.b243_217[0]'(by decide)).form = ⟨3770002, 1990656⟩ ∧ Row314FootRank.b243_217[0]'(by decide) ∈ Row314FootRank.b243_217 := ⟨by decide +kernel, List.getElem_mem _⟩
theorem ticket_tickets729_681_0 : (Row314JointOwnOne.tickets729_681[0]'(by decide)).gate.form = ⟨73019314, 37748736⟩ ∧ Row314JointOwnOne.tickets729_681[0]'(by decide) ∈ Row314JointOwnOne.tickets729_681 := ⟨by decide +kernel, List.getElem_mem _⟩
theorem seeds_b243_33 : Row314RebookCompSix.seeds Row314FootRank.b243_33 ≠ Row314RebookCompSix.seeds Row314FootRank.b81_28 := by decide +kernel
theorem gate_b243_33_0 : (Row314FootRank.b243_33[0]'(by decide)).form = ⟨171627922, 150994944⟩ ∧ Row314FootRank.b243_33[0]'(by decide) ∈ Row314FootRank.b243_33 := ⟨by decide +kernel, List.getElem_mem _⟩
theorem ticket_replace729_547_30 : (Row314IndependentOwnOne.replace729_547[30]'(by decide)).gate.form = ⟨1328050, 1769472⟩ ∧ Row314IndependentOwnOne.replace729_547[30]'(by decide) ∈ Row314IndependentOwnOne.replace729_547 := ⟨by decide +kernel, List.getElem_mem _⟩
theorem seeds_b729_434 : Row314RebookCompSix.seeds Row314FootRank.b729_434 ≠ Row314RebookCompSix.seeds Row314FootRank.b81_28 := by decide +kernel
theorem gate_b729_434_0 : (Row314FootRank.b729_434[0]'(by decide)).form = ⟨481860370, 301989888⟩ ∧ Row314FootRank.b729_434[0]'(by decide) ∈ Row314FootRank.b729_434 := ⟨by decide +kernel, List.getElem_mem _⟩
theorem ticket_replace729_550_10 : (Row314IndependentOwnOne.replace729_550[10]'(by decide)).gate.form = ⟨1184450482, 429981696⟩ ∧ Row314IndependentOwnOne.replace729_550[10]'(by decide) ∈ Row314IndependentOwnOne.replace729_550 := ⟨by decide +kernel, List.getElem_mem _⟩
theorem seeds_b243_3 : Row314RebookCompSix.seeds Row314FootRank.b243_3 ≠ Row314RebookCompSix.seeds Row314FootRank.b81_28 := by decide +kernel
theorem gate_b243_3_16 : (Row314FootRank.b243_3[16]'(by decide)).form = ⟨9076114, 8957952⟩ ∧ Row314FootRank.b243_3[16]'(by decide) ∈ Row314FootRank.b243_3 := ⟨by decide +kernel, List.getElem_mem _⟩
theorem seeds_b81_19 : Row314RebookCompSix.seeds Row314FootRank.b81_19 ≠ Row314RebookCompSix.seeds Row314FootRank.b81_28 := by decide +kernel
theorem gate_b81_19_0 : (Row314FootRank.b81_19[0]'(by decide)).form = ⟨820882, 663552⟩ ∧ Row314FootRank.b81_19[0]'(by decide) ∈ Row314FootRank.b81_19 := ⟨by decide +kernel, List.getElem_mem _⟩
theorem ticket_replace2187_1834_13 : (Row314IndependentOwnOne.replace2187_1834[13]'(by decide)).gate.form = ⟨555255730, 301989888⟩ ∧ Row314IndependentOwnOne.replace2187_1834[13]'(by decide) ∈ Row314IndependentOwnOne.replace2187_1834 := ⟨by decide +kernel, List.getElem_mem _⟩
theorem seeds_b6561_3297 : Row314RebookCompSix.seeds Row314FootRank.b6561_3297 ≠ Row314RebookCompSix.seeds Row314FootRank.b81_28 := by decide +kernel
theorem gate_b6561_3297_22 : (Row314FootRank.b6561_3297[22]'(by decide)).form = ⟨340315282, 226492416⟩ ∧ Row314FootRank.b6561_3297[22]'(by decide) ∈ Row314FootRank.b6561_3297 := ⟨by decide +kernel, List.getElem_mem _⟩
theorem seeds_b729_269 : Row314RebookCompSix.seeds Row314FootRank.b729_269 ≠ Row314RebookCompSix.seeds Row314FootRank.b81_28 := by decide +kernel
theorem gate_b729_269_0 : (Row314FootRank.b729_269[0]'(by decide)).form = ⟨6461074, 4718592⟩ ∧ Row314FootRank.b729_269[0]'(by decide) ∈ Row314FootRank.b729_269 := ⟨by decide +kernel, List.getElem_mem _⟩
theorem ticket_replace2187_1880_0 : (Row314IndependentOwnOne.replace2187_1880[0]'(by decide)).gate.form = ⟨710784946, 382205952⟩ ∧ Row314IndependentOwnOne.replace2187_1880[0]'(by decide) ∈ Row314IndependentOwnOne.replace2187_1880 := ⟨by decide +kernel, List.getElem_mem _⟩
theorem ticket_replace729_588_14 : (Row314IndependentOwnOne.replace729_588[14]'(by decide)).gate.form = ⟨4910663602, 2717908992⟩ ∧ Row314IndependentOwnOne.replace729_588[14]'(by decide) ∈ Row314IndependentOwnOne.replace729_588 := ⟨by decide +kernel, List.getElem_mem _⟩
theorem seeds_b81_37 : Row314RebookCompSix.seeds Row314FootRank.b81_37 ≠ Row314RebookCompSix.seeds Row314FootRank.b81_28 := by decide +kernel
theorem gate_b81_37_0 : (Row314FootRank.b81_37[0]'(by decide)).form = ⟨968338, 663552⟩ ∧ Row314FootRank.b81_37[0]'(by decide) ∈ Row314FootRank.b81_37 := ⟨by decide +kernel, List.getElem_mem _⟩
theorem ticket_replace243_129_0 : (Row314IndependentOwnOne.replace243_129[0]'(by decide)).gate.form = ⟨7226290, 4718592⟩ ∧ Row314IndependentOwnOne.replace243_129[0]'(by decide) ∈ Row314IndependentOwnOne.replace243_129 := ⟨by decide +kernel, List.getElem_mem _⟩
theorem seeds_b81_69 : Row314RebookCompSix.seeds Row314FootRank.b81_69 ≠ Row314RebookCompSix.seeds Row314FootRank.b81_28 := by decide +kernel
theorem gate_b81_69_0 : (Row314FootRank.b81_69[0]'(by decide)).form = ⟨8750098, 4718592⟩ ∧ Row314FootRank.b81_69[0]'(by decide) ∈ Row314FootRank.b81_69 := ⟨by decide +kernel, List.getElem_mem _⟩
theorem ticket_replace243_126_12 : (Row314IndependentOwnOne.replace243_126[12]'(by decide)).gate.form = ⟨193536946, 127401984⟩ ∧ Row314IndependentOwnOne.replace243_126[12]'(by decide) ∈ Row314IndependentOwnOne.replace243_126 := ⟨by decide +kernel, List.getElem_mem _⟩
theorem seeds_b243_77 : Row314RebookCompSix.seeds Row314FootRank.b243_77 ≠ Row314RebookCompSix.seeds Row314FootRank.b81_28 := by decide +kernel
theorem gate_b243_77_14 : (Row314FootRank.b243_77[14]'(by decide)).form = ⟨13989970, 10616832⟩ ∧ Row314FootRank.b243_77[14]'(by decide) ∈ Row314FootRank.b243_77 := ⟨by decide +kernel, List.getElem_mem _⟩
theorem ticket_replace729_462_0 : (Row314IndependentOwnOne.replace729_462[0]'(by decide)).gate.form = ⟨34694578, 21233664⟩ ∧ Row314IndependentOwnOne.replace729_462[0]'(by decide) ∈ Row314IndependentOwnOne.replace729_462 := ⟨by decide +kernel, List.getElem_mem _⟩
theorem seeds_b243_107 : Row314RebookCompSix.seeds Row314FootRank.b243_107 ≠ Row314RebookCompSix.seeds Row314FootRank.b81_28 := by decide +kernel
theorem gate_b243_107_0 : (Row314FootRank.b243_107[0]'(by decide)).form = ⟨10200466, 7077888⟩ ∧ Row314FootRank.b243_107[0]'(by decide) ∈ Row314FootRank.b243_107 := ⟨by decide +kernel, List.getElem_mem _⟩
theorem ticket_tickets729_378_0 : (Row314JointOwnOne.tickets729_378[0]'(by decide)).gate.form = ⟨229318066, 150994944⟩ ∧ Row314JointOwnOne.tickets729_378[0]'(by decide) ∈ Row314JointOwnOne.tickets729_378 := ⟨by decide +kernel, List.getElem_mem _⟩
theorem ticket_replace729_227_0 : (Row314IndependentOwnOne.replace729_227[0]'(by decide)).gate.form = ⟨9203122, 3981312⟩ ∧ Row314IndependentOwnOne.replace729_227[0]'(by decide) ∈ Row314IndependentOwnOne.replace729_227 := ⟨by decide +kernel, List.getElem_mem _⟩
theorem seeds_b729_654 : Row314RebookCompSix.seeds Row314FootRank.b729_654 ≠ Row314RebookCompSix.seeds Row314FootRank.b81_28 := by decide +kernel
theorem gate_b729_654_8 : (Row314FootRank.b729_654[8]'(by decide)).form = ⟨161155090, 84934656⟩ ∧ Row314FootRank.b729_654[8]'(by decide) ∈ Row314FootRank.b729_654 := ⟨by decide +kernel, List.getElem_mem _⟩
theorem ticket_replace243_119_0 : (Row314IndependentOwnOne.replace243_119[0]'(by decide)).gate.form = ⟨1977778, 1327104⟩ ∧ Row314IndependentOwnOne.replace243_119[0]'(by decide) ∈ Row314IndependentOwnOne.replace243_119 := ⟨by decide +kernel, List.getElem_mem _⟩
theorem seeds_b81_73 : Row314RebookCompSix.seeds Row314FootRank.b81_73 ≠ Row314RebookCompSix.seeds Row314FootRank.b81_28 := by decide +kernel
theorem gate_b81_73_0 : (Row314FootRank.b81_73[0]'(by decide)).form = ⟨1263250, 663552⟩ ∧ Row314FootRank.b81_73[0]'(by decide) ∈ Row314FootRank.b81_73 := ⟨by decide +kernel, List.getElem_mem _⟩
theorem ticket_replace729_445_12 : (Row314IndependentOwnOne.replace729_445[12]'(by decide)).gate.form = ⟨60798898, 37748736⟩ ∧ Row314IndependentOwnOne.replace729_445[12]'(by decide) ∈ Row314IndependentOwnOne.replace729_445 := ⟨by decide +kernel, List.getElem_mem _⟩
theorem seeds_b243_55 : Row314RebookCompSix.seeds Row314FootRank.b243_55 ≠ Row314RebookCompSix.seeds Row314FootRank.b81_28 := by decide +kernel
theorem gate_b243_55_0 : (Row314FootRank.b243_55[0]'(by decide)).form = ⟨11581138, 9437184⟩ ∧ Row314FootRank.b243_55[0]'(by decide) ∈ Row314FootRank.b243_55 := ⟨by decide +kernel, List.getElem_mem _⟩
theorem ticket_replace2187_418_0 : (Row314IndependentOwnOne.replace2187_418[0]'(by decide)).gate.form = ⟨202347442, 169869312⟩ ∧ Row314IndependentOwnOne.replace2187_418[0]'(by decide) ∈ Row314IndependentOwnOne.replace2187_418 := ⟨by decide +kernel, List.getElem_mem _⟩
theorem seeds_b81_64 : Row314RebookCompSix.seeds Row314FootRank.b81_64 ≠ Row314RebookCompSix.seeds Row314FootRank.b81_28 := by decide +kernel
theorem gate_b81_64_0 : (Row314FootRank.b81_64[0]'(by decide)).form = ⟨1189522, 663552⟩ ∧ Row314FootRank.b81_64[0]'(by decide) ∈ Row314FootRank.b81_64 := ⟨by decide +kernel, List.getElem_mem _⟩
theorem ticket_replace243_211_9 : (Row314IndependentOwnOne.replace243_211[9]'(by decide)).gate.form = ⟨1693169074, 905969664⟩ ∧ Row314IndependentOwnOne.replace243_211[9]'(by decide) ∈ Row314IndependentOwnOne.replace243_211 := ⟨by decide +kernel, List.getElem_mem _⟩
theorem ticket_replace729_653_10 : (Row314IndependentOwnOne.replace729_653[10]'(by decide)).gate.form = ⟨1288250290, 679477248⟩ ∧ Row314IndependentOwnOne.replace729_653[10]'(by decide) ∈ Row314IndependentOwnOne.replace729_653 := ⟨by decide +kernel, List.getElem_mem _⟩
theorem gate_b243_217_1 : (Row314FootRank.b243_217[1]'(by decide)).form = ⟨285961618, 150994944⟩ ∧ Row314FootRank.b243_217[1]'(by decide) ∈ Row314FootRank.b243_217 := ⟨by decide +kernel, List.getElem_mem _⟩
theorem ticket_replace729_92_0 : (Row314IndependentOwnOne.replace729_92[0]'(by decide)).gate.form = ⟨4484530, 3981312⟩ ∧ Row314IndependentOwnOne.replace729_92[0]'(by decide) ∈ Row314IndependentOwnOne.replace729_92 := ⟨by decide +kernel, List.getElem_mem _⟩
theorem seeds_b729_663 : Row314RebookCompSix.seeds Row314FootRank.b729_663 ≠ Row314RebookCompSix.seeds Row314FootRank.b81_28 := by decide +kernel
theorem gate_b729_663_0 : (Row314FootRank.b729_663[0]'(by decide)).form = ⟨72090514, 37748736⟩ ∧ Row314FootRank.b729_663[0]'(by decide) ∈ Row314FootRank.b729_663 := ⟨by decide +kernel, List.getElem_mem _⟩
theorem ticket_replace243_117_0 : (Row314IndependentOwnOne.replace243_117[0]'(by decide)).gate.form = ⟨111892402, 75497472⟩ ∧ Row314IndependentOwnOne.replace243_117[0]'(by decide) ∈ Row314IndependentOwnOne.replace243_117 := ⟨by decide +kernel, List.getElem_mem _⟩
theorem seeds_b729_618 : Row314RebookCompSix.seeds Row314FootRank.b729_618 ≠ Row314RebookCompSix.seeds Row314FootRank.b81_28 := by decide +kernel
theorem gate_b729_618_7 : (Row314FootRank.b729_618[7]'(by decide)).form = ⟨837124498, 452984832⟩ ∧ Row314FootRank.b729_618[7]'(by decide) ∈ Row314FootRank.b729_618 := ⟨by decide +kernel, List.getElem_mem _⟩
theorem seeds_b27_13 : Row314RebookCompSix.seeds Row314FootRank.b27_13 ≠ Row314RebookCompSix.seeds Row314FootRank.b81_28 := by decide +kernel
theorem gate_b27_13_23 : (Row314FootRank.b27_13[23]'(by decide)).form = ⟨14052754, 9437184⟩ ∧ Row314FootRank.b27_13[23]'(by decide) ∈ Row314FootRank.b27_13 := ⟨by decide +kernel, List.getElem_mem _⟩
theorem ticket_replace243_124_0 : (Row314IndependentOwnOne.replace243_124[0]'(by decide)).gate.form = ⟨114067378, 75497472⟩ ∧ Row314IndependentOwnOne.replace243_124[0]'(by decide) ∈ Row314IndependentOwnOne.replace243_124 := ⟨by decide +kernel, List.getElem_mem _⟩
theorem ticket_replace729_335_0 : (Row314IndependentOwnOne.replace729_335[0]'(by decide)).gate.form = ⟨5811634, 3981312⟩ ∧ Row314IndependentOwnOne.replace729_335[0]'(by decide) ∈ Row314IndependentOwnOne.replace729_335 := ⟨by decide +kernel, List.getElem_mem _⟩
theorem seeds_b2187_1403 : Row314RebookCompSix.seeds Row314FootRank.b2187_1403 ≠ Row314RebookCompSix.seeds Row314FootRank.b81_28 := by decide +kernel
theorem gate_b2187_1403_0 : (Row314FootRank.b2187_1403[0]'(by decide)).form = ⟨104572306, 63700992⟩ ∧ Row314FootRank.b2187_1403[0]'(by decide) ∈ Row314FootRank.b2187_1403 := ⟨by decide +kernel, List.getElem_mem _⟩
theorem ticket_replace729_661_10 : (Row314IndependentOwnOne.replace729_661[10]'(by decide)).gate.form = ⟨5830678450, 3057647616⟩ ∧ Row314IndependentOwnOne.replace729_661[10]'(by decide) ∈ Row314IndependentOwnOne.replace729_661 := ⟨by decide +kernel, List.getElem_mem _⟩
theorem seeds_b243_27 : Row314RebookCompSix.seeds Row314FootRank.b243_27 ≠ Row314RebookCompSix.seeds Row314FootRank.b81_28 := by decide +kernel
theorem gate_b243_27_0 : (Row314FootRank.b243_27[0]'(by decide)).form = ⟨5246866, 4718592⟩ ∧ Row314FootRank.b243_27[0]'(by decide) ∈ Row314FootRank.b243_27 := ⟨by decide +kernel, List.getElem_mem _⟩
theorem seeds_b2187_20 : Row314RebookCompSix.seeds Row314FootRank.b2187_20 ≠ Row314RebookCompSix.seeds Row314FootRank.b81_28 := by decide +kernel
theorem gate_b2187_20_12 : (Row314FootRank.b2187_20[12]'(by decide)).form = ⟨5357458, 5308416⟩ ∧ Row314FootRank.b2187_20[12]'(by decide) ∈ Row314FootRank.b2187_20 := ⟨by decide +kernel, List.getElem_mem _⟩
theorem ticket_replace729_225_15 : (Row314IndependentOwnOne.replace729_225[15]'(by decide)).gate.form = ⟨882451378, 382205952⟩ ∧ Row314IndependentOwnOne.replace729_225[15]'(by decide) ∈ Row314IndependentOwnOne.replace729_225 := ⟨by decide +kernel, List.getElem_mem _⟩
theorem seeds_b243_23 : Row314RebookCompSix.seeds Row314FootRank.b243_23 ≠ Row314RebookCompSix.seeds Row314FootRank.b81_28 := by decide +kernel
theorem gate_b243_23_0 : (Row314FootRank.b243_23[0]'(by decide)).form = ⟨2584594, 2359296⟩ ∧ Row314FootRank.b243_23[0]'(by decide) ∈ Row314FootRank.b243_23 := ⟨by decide +kernel, List.getElem_mem _⟩
theorem ticket_tickets243_68_0 : (Row314JointOwnOne.tickets243_68[0]'(by decide)).gate.form = ⟨48334258, 37748736⟩ ∧ Row314JointOwnOne.tickets243_68[0]'(by decide) ∈ Row314JointOwnOne.tickets243_68 := ⟨by decide +kernel, List.getElem_mem _⟩
theorem ticket_replace2187_945_0 : (Row314IndependentOwnOne.replace2187_945[0]'(by decide)).gate.form = ⟨1946245042, 1358954496⟩ ∧ Row314IndependentOwnOne.replace2187_945[0]'(by decide) ∈ Row314IndependentOwnOne.replace2187_945 := ⟨by decide +kernel, List.getElem_mem _⟩
theorem seeds_b729_409 : Row314RebookCompSix.seeds Row314FootRank.b729_409 ≠ Row314RebookCompSix.seeds Row314FootRank.b81_28 := by decide +kernel
theorem gate_b729_409_18 : (Row314FootRank.b729_409[18]'(by decide)).form = ⟨41958802, 26873856⟩ ∧ Row314FootRank.b729_409[18]'(by decide) ∈ Row314FootRank.b729_409 := ⟨by decide +kernel, List.getElem_mem _⟩
theorem ticket_replace243_54_19 : (Row314IndependentOwnOne.replace243_54[19]'(by decide)).gate.form = ⟨537994162, 127401984⟩ ∧ Row314IndependentOwnOne.replace243_54[19]'(by decide) ∈ Row314IndependentOwnOne.replace243_54 := ⟨by decide +kernel, List.getElem_mem _⟩
theorem ticket_replace243_127_0 : (Row314IndependentOwnOne.replace243_127[0]'(by decide)).gate.form = ⟨57499570, 37748736⟩ ∧ Row314IndependentOwnOne.replace243_127[0]'(by decide) ∈ Row314IndependentOwnOne.replace243_127 := ⟨by decide +kernel, List.getElem_mem _⟩
theorem ticket_replace243_124_5 : (Row314IndependentOwnOne.replace243_124[5]'(by decide)).gate.form = ⟨684404146, 452984832⟩ ∧ Row314IndependentOwnOne.replace243_124[5]'(by decide) ∈ Row314IndependentOwnOne.replace243_124 := ⟨by decide +kernel, List.getElem_mem _⟩
theorem ticket_replace729_70_6 : (Row314IndependentOwnOne.replace729_70[6]'(by decide)).gate.form = ⟨248284594, 226492416⟩ ∧ Row314IndependentOwnOne.replace729_70[6]'(by decide) ∈ Row314IndependentOwnOne.replace729_70 := ⟨by decide +kernel, List.getElem_mem _⟩
theorem seeds_b243_51 : Row314RebookCompSix.seeds Row314FootRank.b243_51 ≠ Row314RebookCompSix.seeds Row314FootRank.b81_28 := by decide +kernel
theorem gate_b243_51_0 : (Row314FootRank.b243_51[0]'(by decide)).form = ⟨731251090, 603979776⟩ ∧ Row314FootRank.b243_51[0]'(by decide) ∈ Row314FootRank.b243_51 := ⟨by decide +kernel, List.getElem_mem _⟩
theorem ticket_replace243_210_0 : (Row314IndependentOwnOne.replace243_210[0]'(by decide)).gate.form = ⟨281572786, 150994944⟩ ∧ Row314IndependentOwnOne.replace243_210[0]'(by decide) ∈ Row314IndependentOwnOne.replace243_210 := ⟨by decide +kernel, List.getElem_mem _⟩
theorem seeds_b243_212 : Row314RebookCompSix.seeds Row314FootRank.b243_212 ≠ Row314RebookCompSix.seeds Row314FootRank.b81_28 := by decide +kernel
theorem gate_b243_212_29 : (Row314FootRank.b243_212[29]'(by decide)).form = ⟨19888210, 10616832⟩ ∧ Row314FootRank.b243_212[29]'(by decide) ∈ Row314FootRank.b243_212 := ⟨by decide +kernel, List.getElem_mem _⟩
theorem ticket_replace729_65_0 : (Row314IndependentOwnOne.replace729_65[0]'(by decide)).gate.form = ⟨4337074, 3981312⟩ ∧ Row314IndependentOwnOne.replace729_65[0]'(by decide) ∈ Row314IndependentOwnOne.replace729_65 := ⟨by decide +kernel, List.getElem_mem _⟩
theorem ticket_replace2187_2181_0 : (Row314IndependentOwnOne.replace2187_2181[0]'(by decide)).gate.form = ⟨1357135282, 679477248⟩ ∧ Row314IndependentOwnOne.replace2187_2181[0]'(by decide) ∈ Row314IndependentOwnOne.replace2187_2181 := ⟨by decide +kernel, List.getElem_mem _⟩
theorem ticket_replace243_236_0 : (Row314IndependentOwnOne.replace243_236[0]'(by decide)).gate.form = ⟨18608050, 9437184⟩ ∧ Row314IndependentOwnOne.replace243_236[0]'(by decide) ∈ Row314IndependentOwnOne.replace243_236 := ⟨by decide +kernel, List.getElem_mem _⟩
theorem seeds_b729_297 : Row314RebookCompSix.seeds Row314FootRank.b729_297 ≠ Row314RebookCompSix.seeds Row314FootRank.b81_28 := by decide +kernel
theorem gate_b729_297_0 : (Row314FootRank.b729_297[0]'(by decide)).form = ⟨26569234, 18874368⟩ ∧ Row314FootRank.b729_297[0]'(by decide) ∈ Row314FootRank.b729_297 := ⟨by decide +kernel, List.getElem_mem _⟩
theorem ticket_tickets81_37_0 : (Row314JointOwnOne.tickets81_37[0]'(by decide)).gate.form = ⟨27529138, 18874368⟩ ∧ Row314JointOwnOne.tickets81_37[0]'(by decide) ∈ Row314JointOwnOne.tickets81_37 := ⟨by decide +kernel, List.getElem_mem _⟩
theorem seeds_b729_435 : Row314RebookCompSix.seeds Row314FootRank.b729_435 ≠ Row314RebookCompSix.seeds Row314FootRank.b81_28 := by decide +kernel
theorem gate_b729_435_0 : (Row314FootRank.b729_435[0]'(by decide)).form = ⟨30142162, 18874368⟩ ∧ Row314FootRank.b729_435[0]'(by decide) ∈ Row314FootRank.b729_435 := ⟨by decide +kernel, List.getElem_mem _⟩
theorem ticket_replace729_398_0 : (Row314IndependentOwnOne.replace729_398[0]'(by decide)).gate.form = ⟨233460658, 150994944⟩ ∧ Row314IndependentOwnOne.replace729_398[0]'(by decide) ∈ Row314IndependentOwnOne.replace729_398 := ⟨by decide +kernel, List.getElem_mem _⟩
theorem seeds_b243_240 : Row314RebookCompSix.seeds Row314FootRank.b243_240 ≠ Row314RebookCompSix.seeds Row314FootRank.b81_28 := by decide +kernel
theorem gate_b243_240_11 : (Row314FootRank.b243_240[11]'(by decide)).form = ⟨3603039634, 1811939328⟩ ∧ Row314FootRank.b243_240[11]'(by decide) ∈ Row314FootRank.b243_240 := ⟨by decide +kernel, List.getElem_mem _⟩
theorem ticket_replace729_721_5 : (Row314IndependentOwnOne.replace729_721[5]'(by decide)).gate.form = ⟨450543538, 226492416⟩ ∧ Row314IndependentOwnOne.replace729_721[5]'(by decide) ∈ Row314IndependentOwnOne.replace729_721 := ⟨by decide +kernel, List.getElem_mem _⟩
theorem ticket_replace243_145_0 : (Row314IndependentOwnOne.replace243_145[0]'(by decide)).gate.form = ⟨784356274, 301989888⟩ ∧ Row314IndependentOwnOne.replace243_145[0]'(by decide) ∈ Row314IndependentOwnOne.replace243_145 := ⟨by decide +kernel, List.getElem_mem _⟩
theorem seeds_b729_597 : Row314RebookCompSix.seeds Row314FootRank.b729_597 ≠ Row314RebookCompSix.seeds Row314FootRank.b81_28 := by decide +kernel
theorem gate_b729_597_0 : (Row314FootRank.b729_597[0]'(by decide)).form = ⟨2197533970, 1207959552⟩ ∧ Row314FootRank.b729_597[0]'(by decide) ∈ Row314FootRank.b729_597 := ⟨by decide +kernel, List.getElem_mem _⟩
theorem ticket_replace243_168_0 : (Row314IndependentOwnOne.replace243_168[0]'(by decide)).gate.form = ⟨31934386, 18874368⟩ ∧ Row314IndependentOwnOne.replace243_168[0]'(by decide) ∈ Row314IndependentOwnOne.replace243_168 := ⟨by decide +kernel, List.getElem_mem _⟩
theorem ticket_replace2187_76_0 : (Row314IndependentOwnOne.replace2187_76[0]'(by decide)).gate.form = ⟨39062962, 37748736⟩ ∧ Row314IndependentOwnOne.replace2187_76[0]'(by decide) ∈ Row314IndependentOwnOne.replace2187_76 := ⟨by decide +kernel, List.getElem_mem _⟩
theorem seeds_b729_358 : Row314RebookCompSix.seeds Row314FootRank.b729_358 ≠ Row314RebookCompSix.seeds Row314FootRank.b81_28 := by decide +kernel
theorem gate_b729_358_5 : (Row314FootRank.b729_358[5]'(by decide)).form = ⟨84445714, 56623104⟩ ∧ Row314FootRank.b729_358[5]'(by decide) ∈ Row314FootRank.b729_358 := ⟨by decide +kernel, List.getElem_mem _⟩
theorem ticket_tickets81_24_0 : (Row314JointOwnOne.tickets81_24[0]'(by decide)).gate.form = ⟨6124978, 4718592⟩ ∧ Row314JointOwnOne.tickets81_24[0]'(by decide) ∈ Row314JointOwnOne.tickets81_24 := ⟨by decide +kernel, List.getElem_mem _⟩
theorem seeds_b243_147 : Row314RebookCompSix.seeds Row314FootRank.b243_147 ≠ Row314RebookCompSix.seeds Row314FootRank.b81_28 := by decide +kernel
theorem gate_b243_147_0 : (Row314FootRank.b243_147[0]'(by decide)).form = ⟨15154066, 9437184⟩ ∧ Row314FootRank.b243_147[0]'(by decide) ∈ Row314FootRank.b243_147 := ⟨by decide +kernel, List.getElem_mem _⟩
theorem ticket_tickets243_161_0 : (Row314JointOwnOne.tickets243_161[0]'(by decide)).gate.form = ⟨31390642, 18874368⟩ ∧ Row314JointOwnOne.tickets243_161[0]'(by decide) ∈ Row314JointOwnOne.tickets243_161 := ⟨by decide +kernel, List.getElem_mem _⟩
theorem seeds_b729_257 : Row314RebookCompSix.seeds Row314FootRank.b729_257 ≠ Row314RebookCompSix.seeds Row314FootRank.b81_28 := by decide +kernel
theorem gate_b729_257_17 : (Row314FootRank.b729_257[17]'(by decide)).form = ⟨3191698, 2359296⟩ ∧ Row314FootRank.b729_257[17]'(by decide) ∈ Row314FootRank.b729_257 := ⟨by decide +kernel, List.getElem_mem _⟩
theorem seeds_b6561_1959 : Row314RebookCompSix.seeds Row314FootRank.b6561_1959 ≠ Row314RebookCompSix.seeds Row314FootRank.b81_28 := by decide +kernel
theorem gate_b6561_1959_1 : (Row314FootRank.b6561_1959[1]'(by decide)).form = ⟨784336402, 603979776⟩ ∧ Row314FootRank.b6561_1959[1]'(by decide) ∈ Row314FootRank.b6561_1959 := ⟨by decide +kernel, List.getElem_mem _⟩
-- per-record Shield packages (landed names; untested)
-- f_idx=0 tier=1 book=b243_217 gi=0 tb=tickets729_681 ti=0
theorem shield_f0 : ∀ k, Row314TwoFamilyIndependentFootprints.Shield (175104563126366178690706 + 242058175735216736305152 * k) ∧ (175104563126366178690706 + 242058175735216736305152 * k) % 576 = 82 :=
  shield_F_of_gate_ticket (α := 87963245847783934) (β := 121597189939003392) (γ := 2609261320924253) (δ := 3606947894919168)
    .of243_217 .b243_217 seeds_b243_217
    gate_b243_217_0.2 gate_b243_217_0.1
    .btickets729_681 ticket_tickets729_681_0.2 ticket_tickets729_681_0.1
    (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
-- f_idx=1 tier=1 book=b243_33 gi=0 tb=replace729_547 ti=30
theorem shield_f1 : ∀ k, Row314TwoFamilyIndependentFootprints.Shield (15741636006926649411687826 + 21760664753063325144711168 * k) ∧ (15741636006926649411687826 + 21760664753063325144711168 * k) % 576 = 82 :=
  shield_F_of_gate_ticket (α := 104252735819595716) (β := 144115188075855872) (γ := 65972434385837914) (δ := 91197892454252544)
    .of243_33 .b243_33 seeds_b243_33
    gate_b243_33_0.2 gate_b243_33_0.1
    .breplace729_547 ticket_replace729_547_30.2 ticket_replace729_547_30.1
    (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
-- f_idx=2 tier=3 book=b729_434 gi=0 tb=replace729_550 ti=10
theorem shield_f2 : ∀ k, Row314TwoFamilyIndependentFootprints.Shield (9455646408823768027274002 + 13071141489701703760478208 * k) ∧ (9455646408823768027274002 + 13071141489701703760478208 * k) % 576 = 82 :=
  shield_F_of_gate_ticket (α := 31311135851091039) (β := 43283374739030016) (γ := 244618248836646) (δ := 338151365148672)
    .of729_434 .b729_434 seeds_b729_434
    gate_b729_434_0.2 gate_b729_434_0.1
    .breplace729_550 ticket_replace729_550_10.2 ticket_replace729_550_10.1
    (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
-- f_idx=3 tier=1 book=b243_3 gi=16 tb=replace729_547 ti=30
theorem shield_f3 : ∀ k, Row314TwoFamilyIndependentFootprints.Shield (700418252505467429985682 + 968232702940866945220608 * k) ∧ (700418252505467429985682 + 968232702940866945220608 * k) % 576 = 82 :=
  shield_F_of_gate_ticket (α := 78189551864697134) (β := 108086391056891904) (γ := 49479325789378655) (δ := 68398419340689408)
    .of243_3 .b243_3 seeds_b243_3
    gate_b243_3_16.2 gate_b243_3_16.1
    .breplace729_547 ticket_replace729_547_30.2 ticket_replace729_547_30.1
    (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
-- f_idx=4 tier=1 book=b81_19 gi=0 tb=replace2187_1834 ti=13
theorem shield_f4 : ∀ k, Row314TwoFamilyIndependentFootprints.Shield (70837362031170228013385362 + 97922991388784963151200256 * k) ∧ (70837362031170228013385362 + 97922991388784963151200256 * k) % 576 = 82 :=
  shield_F_of_gate_ticket (α := 106754801479266474990) (β := 147573952589676412928) (γ := 131944868771676397) (δ := 182395784908505088)
    .of81_19 .b81_19 seeds_b81_19
    gate_b81_19_0.2 gate_b81_19_0.1
    .breplace2187_1834 ticket_replace2187_1834_13.2 ticket_replace2187_1834_13.1
    (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
-- f_idx=5 tier=1 book=b6561_3297 gi=22 tb=replace729_547 ti=30
theorem shield_f5 : ∀ k, Row314TwoFamilyIndependentFootprints.Shield (175104563126366405971090 + 242058175735216736305152 * k) ∧ (175104563126366405971090 + 242058175735216736305152 * k) % 576 = 82 :=
  shield_F_of_gate_ticket (α := 773114465459038) (β := 1068725302198272) (γ := 13209385437179057) (δ := 18260173718028288)
    .of6561_3297 .b6561_3297 seeds_b6561_3297
    gate_b6561_3297_22.2 gate_b6561_3297_22.1
    .breplace729_547 ticket_replace729_547_30.2 ticket_replace729_547_30.1
    (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
-- f_idx=6 tier=1 book=b729_434 gi=0 tb=replace729_550 ti=10
theorem shield_f6 : ∀ k, Row314TwoFamilyIndependentFootprints.Shield (358614145282797731633994514 + 495735143905723875952951296 * k) ∧ (358614145282797731633994514 + 495735143905723875952951296 * k) % 576 = 82 :=
  shield_F_of_gate_ticket (α := 1187503818945082463) (β := 1641562064176545792) (γ := 9277373585508454) (δ := 12824703626379264)
    .of729_434 .b729_434 seeds_b729_434
    gate_b729_434_0.2 gate_b729_434_0.1
    .breplace729_550 ticket_replace729_550_10.2 ticket_replace729_550_10.1
    (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
-- f_idx=7 tier=3 book=b729_269 gi=0 tb=replace2187_1880 ti=0
theorem shield_f7 : ∀ k, Row314TwoFamilyIndependentFootprints.Shield (3320501345211088688551570 + 4590140221349295147712512 * k) ∧ (3320501345211088688551570 + 4590140221349295147712512 * k) % 576 = 82 :=
  shield_F_of_gate_ticket (α := 703705966782270788) (β := 972777519512027136) (γ := 6184915723672300) (δ := 8549802417586176)
    .of729_269 .b729_269 seeds_b729_269
    gate_b729_269_0.2 gate_b729_269_0.1
    .breplace2187_1880 ticket_replace2187_1880_0.2 ticket_replace2187_1880_0.1
    (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
-- f_idx=8 tier=1 book=b81_19 gi=0 tb=replace729_588 ti=14
theorem shield_f8 : ∀ k, Row314TwoFamilyIndependentFootprints.Shield (239076096855198486702474898 + 330490095937149250635300864 * k) ∧ (239076096855198486702474898 + 330490095937149250635300864 * k) % 576 = 82 :=
  shield_F_of_gate_ticket (α := 360297454992522796558) (β := 498062089990157893632) (γ := 49479325789378434) (δ := 68398419340689408)
    .of81_19 .b81_19 seeds_b81_19
    gate_b81_19_0.2 gate_b81_19_0.1
    .breplace729_588 ticket_replace729_588_14.2 ticket_replace729_588_14.1
    (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
-- f_idx=9 tier=1 book=b81_37 gi=0 tb=replace243_129 ti=0
theorem shield_f9 : ∀ k, Row314TwoFamilyIndependentFootprints.Shield (98496316758580919535250 + 136157723851059414171648 * k) ∧ (98496316758580919535250 + 136157723851059414171648 * k) % 576 = 82 :=
  shield_F_of_gate_ticket (α := 148437977368135306) (β := 205195258022068224) (γ := 11741675944159139) (δ := 16231265527136256)
    .of81_37 .b81_37 seeds_b81_37
    gate_b81_37_0.2 gate_b81_37_0.1
    .breplace243_129 ticket_replace243_129_0.2 ticket_replace243_129_0.1
    (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
-- f_idx=10 tier=3 book=b81_69 gi=0 tb=replace243_126 ti=12
theorem shield_f10 : ∀ k, Row314TwoFamilyIndependentFootprints.Shield (1475778375649373441066002 + 2040062320599686732316672 * k) ∧ (1475778375649373441066002 + 2040062320599686732316672 * k) % 576 = 82 :=
  shield_F_of_gate_ticket (α := 312758207458787162) (β := 432345564227567616) (γ := 916283810914414) (δ := 1266637395197952)
    .of81_69 .b81_69 seeds_b81_69
    gate_b81_69_0.2 gate_b81_69_0.1
    .breplace243_126 ticket_replace243_126_12.2 ticket_replace243_126_12.1
    (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
-- f_idx=11 tier=1 book=b243_77 gi=14 tb=replace729_462 ti=0
theorem shield_f11 : ∀ k, Row314TwoFamilyIndependentFootprints.Shield (2490376008908317505845330 + 3442605166011971360784384 * k) ∧ (2490376008908317505845330 + 3442605166011971360784384 * k) % 576 = 82 :=
  shield_F_of_gate_ticket (α := 234568655594090355) (β := 324259173170675712) (γ := 12369831447344607) (δ := 17099604835172352)
    .of243_77 .b243_77 seeds_b243_77
    gate_b243_77_14.2 gate_b243_77_14.1
    .breplace729_462 ticket_replace729_462_0.2 ticket_replace729_462_0.1
    (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
-- f_idx=12 tier=1 book=b243_107 gi=0 tb=replace2187_1880 ti=0
theorem shield_f12 : ∀ k, Row314TwoFamilyIndependentFootprints.Shield (553416890868517407794578 + 765023370224882524618752 * k) ∧ (553416890868517407794578 + 765023370224882524618752 * k) % 576 = 82 :=
  shield_F_of_gate_ticket (α := 78189551864697124) (β := 108086391056891904) (γ := 229070952728603) (δ := 316659348799488)
    .of243_107 .b243_107 seeds_b243_107
    gate_b243_107_0.2 gate_b243_107_0.1
    .breplace2187_1880 ticket_replace2187_1880_0.2 ticket_replace2187_1880_0.1
    (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
-- f_idx=13 tier=3 book=b81_37 gi=0 tb=tickets729_378 ti=0
theorem shield_f13 : ∀ k, Row314TwoFamilyIndependentFootprints.Shield (53128021523377441567712914 + 73442243541588722363400192 * k) ∧ (53128021523377441567712914 + 73442243541588722363400192 * k) % 576 = 82 :=
  shield_F_of_gate_ticket (α := 80066101109449510463) (β := 110680464442257309696) (γ := 197917303157513742) (δ := 273593677362757632)
    .of81_37 .b81_37 seeds_b81_37
    gate_b81_37_0.2 gate_b81_37_0.1
    .btickets729_378 ticket_tickets729_378_0.2 ticket_tickets729_378_0.1
    (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
-- f_idx=14 tier=1 book=b243_107 gi=0 tb=replace729_227 ti=0
theorem shield_f14 : ∀ k, Row314TwoFamilyIndependentFootprints.Shield (886466850827228394530194 + 1225419514659534727544832 * k) ∧ (886466850827228394530194 + 1225419514659534727544832 * k) % 576 = 82 :=
  shield_F_of_gate_ticket (α := 125244543404364181) (β := 173133498956120064) (γ := 35225027832477424) (δ := 48693796581408768)
    .of243_107 .b243_107 seeds_b243_107
    gate_b243_107_0.2 gate_b243_107_0.1
    .breplace729_227 ticket_replace729_227_0.2 ticket_replace729_227_0.1
    (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
-- f_idx=15 tier=1 book=b729_654 gi=8 tb=replace243_119 ti=0
theorem shield_f15 : ∀ k, Row314TwoFamilyIndependentFootprints.Shield (415062668151385809946642 + 573767527668661893464064 * k) ∧ (415062668151385809946642 + 573767527668661893464064 * k) % 576 = 82 :=
  shield_F_of_gate_ticket (α := 4886846991543542) (β := 6755399441055744) (γ := 12369831447344594) (δ := 17099604835172352)
    .of729_654 .b729_654 seeds_b729_654
    gate_b729_654_8.2 gate_b729_654_8.1
    .breplace243_119 ticket_replace243_119_0.2 ticket_replace243_119_0.1
    (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
-- f_idx=16 tier=1 book=b81_73 gi=0 tb=replace729_445 ti=12
theorem shield_f16 : ∀ k, Row314TwoFamilyIndependentFootprints.Shield (700418252505464706254482 + 968232702940866945220608 * k) ∧ (700418252505464706254482 + 968232702940866945220608 * k) % 576 = 82 :=
  shield_F_of_gate_ticket (α := 1055558950173407216) (β := 1459166279268040704) (γ := 10437045283697018) (δ := 14427791579676672)
    .of81_73 .b81_73 seeds_b81_73
    gate_b81_73_0.2 gate_b81_73_0.1
    .breplace729_445 ticket_replace729_445_12.2 ticket_replace729_445_12.1
    (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
-- f_idx=17 tier=1 book=b243_55 gi=0 tb=replace2187_418 ti=0
theorem shield_f17 : ∀ k, Row314TwoFamilyIndependentFootprints.Shield (127651226519120869971769042 + 176460410110973000766455808 * k) ∧ (127651226519120869971769042 + 176460410110973000766455808 * k) % 576 = 82 :=
  shield_F_of_gate_ticket (α := 13526410687671329706) (β := 18698417887260966912) (γ := 89163351700958471) (δ := 123256172596690944)
    .of243_55 .b243_55 seeds_b243_55
    gate_b243_55_0.2 gate_b243_55_0.1
    .breplace2187_418 ticket_replace2187_418_0.2 ticket_replace2187_418_0.1
    (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
-- f_idx=18 tier=1 book=b81_64 gi=0 tb=replace243_211 ti=9
theorem shield_f18 : ∀ k, Row314TwoFamilyIndependentFootprints.Shield (141674724062339837513574034 + 195845982777569926302400512 * k) ∧ (141674724062339837513574034 + 195845982777569926302400512 * k) % 576 = 82 :=
  shield_F_of_gate_ticket (α := 213509602958532017856) (β := 295147905179352825856) (γ := 87963245847783880) (δ := 121597189939003392)
    .of81_64 .b81_64 seeds_b81_64
    gate_b81_64_0.2 gate_b81_64_0.1
    .breplace243_211 ticket_replace243_211_9.2 ticket_replace243_211_9.1
    (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
-- f_idx=19 tier=1 book=b81_19 gi=0 tb=replace729_653 ti=10
theorem shield_f19 : ∀ k, Row314TwoFamilyIndependentFootprints.Shield (6641002690422180220634770 + 9180280442698590295425024 * k) ∧ (6641002690422180220634770 + 9180280442698590295425024 * k) % 576 = 82 :=
  shield_F_of_gate_ticket (α := 10008262638681188844) (β := 13835058055282163712) (γ := 5497702865486491) (δ := 7599824371187712)
    .of81_19 .b81_19 seeds_b81_19
    gate_b81_19_0.2 gate_b81_19_0.1
    .breplace729_653 ticket_replace729_653_10.2 ticket_replace729_653_10.1
    (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
-- f_idx=20 tier=1 book=b243_217 gi=1 tb=replace729_92 ti=0
theorem shield_f20 : ∀ k, Row314TwoFamilyIndependentFootprints.Shield (1967704500865846313971090 + 2720083094132915643088896 * k) ∧ (1967704500865846313971090 + 2720083094132915643088896 * k) % 576 = 82 :=
  shield_F_of_gate_ticket (α := 13031591977449563) (β := 18014398509481984) (γ := 3665135243657689) (δ := 5066549580791808)
    .of243_217 .b243_217 seeds_b243_217
    gate_b243_217_1.2 gate_b243_217_1.1
    .breplace729_92 ticket_replace729_92_0.2 ticket_replace729_92_0.1
    (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
-- f_idx=21 tier=1 book=b729_663 gi=0 tb=replace243_126 ti=12
theorem shield_f21 : ∀ k, Row314TwoFamilyIndependentFootprints.Shield (503732352221652559529247634 + 696341272098026404630757376 * k) ∧ (503732352221652559529247634 + 696341272098026404630757376 * k) % 576 = 82 :=
  shield_F_of_gate_ticket (α := 13344350184908245920) (β := 18446744073709551616) (γ := 351852983391135389) (δ := 486388759756013568)
    .of729_663 .b729_663 seeds_b729_663
    gate_b729_663_0.2 gate_b729_663_0.1
    .breplace243_126 ticket_replace243_126_12.2 ticket_replace243_126_12.1
    (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
-- f_idx=22 tier=1 book=b81_19 gi=0 tb=replace243_117 ti=0
theorem shield_f22 : ∀ k, Row314TwoFamilyIndependentFootprints.Shield (69177111358564346840722 + 95627921278110315577344 * k) ∧ (69177111358564346840722 + 95627921278110315577344 * k) % 576 = 82 :=
  shield_F_of_gate_ticket (α := 104252735819595670) (β := 144115188075855872) (γ := 515409643639357) (δ := 712483534798848)
    .of81_19 .b81_19 seeds_b81_19
    gate_b81_19_0.2 gate_b81_19_0.1
    .breplace243_117 ticket_replace243_117_0.2 ticket_replace243_117_0.1
    (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
-- f_idx=23 tier=1 book=b729_618 gi=7 tb=replace243_119 ti=0
theorem shield_f23 : ∀ k, Row314TwoFamilyIndependentFootprints.Shield (79692032285066162275189138 + 110163365312383083545100288 * k) ∧ (79692032285066162275189138 + 110163365312383083545100288 * k) % 576 = 82 :=
  shield_F_of_gate_ticket (α := 175926491695567770) (β := 243194379878006784) (γ := 445313932104405921) (δ := 615585774066204672)
    .of729_618 .b729_618 seeds_b729_618
    gate_b729_618_7.2 gate_b729_618_7.1
    .breplace243_119 ticket_replace243_119_0.2 ticket_replace243_119_0.1
    (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
-- f_idx=24 tier=1 book=b27_13 gi=23 tb=replace243_129 ti=0
theorem shield_f24 : ∀ k, Row314TwoFamilyIndependentFootprints.Shield (17709340507792551980723602 + 24480747847196240787800064 * k) ∧ (17709340507792551980723602 + 24480747847196240787800064 * k) % 576 = 82 :=
  shield_F_of_gate_ticket (α := 1876549244752730472) (β := 2594073385365405696) (γ := 49479325789378634) (δ := 68398419340689408)
    .of27_13 .b27_13 seeds_b27_13
    gate_b27_13_23.2 gate_b27_13_23.1
    .breplace243_129 ticket_replace243_129_0.2 ticket_replace243_129_0.1
    (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
-- f_idx=25 tier=1 book=b81_73 gi=0 tb=replace243_124 ti=0
theorem shield_f25 : ∀ k, Row314TwoFamilyIndependentFootprints.Shield (22413384080174857412036242 + 30983446494107742247059456 * k) ∧ (22413384080174857412036242 + 30983446494107742247059456 * k) % 576 = 82 :=
  shield_F_of_gate_ticket (α := 33777886405549011096) (β := 46693320936577302528) (γ := 166992724539152214) (δ := 230844665274826752)
    .of81_73 .b81_73 seeds_b81_73
    gate_b81_73_0.2 gate_b81_73_0.1
    .breplace243_124 ticket_replace243_124_0.2 ticket_replace243_124_0.1
    (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
-- f_idx=26 tier=1 book=b81_19 gi=0 tb=replace729_335 ti=0
theorem shield_f26 : ∀ k, Row314TwoFamilyIndependentFootprints.Shield (79692032285066161604109970 + 110163365312383083545100288 * k) ∧ (79692032285066161604109970 + 110163365312383083545100288 * k) % 576 = 82 :=
  shield_F_of_gate_ticket (α := 120099151664174264569) (β := 166020696663385964544) (γ := 11259295468516337302) (δ := 15564440312192434176)
    .of81_19 .b81_19 seeds_b81_19
    gate_b81_19_0.2 gate_b81_19_0.1
    .breplace729_335 ticket_replace729_335_0.2 ticket_replace729_335_0.1
    (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
-- f_idx=27 tier=1 book=b2187_1403 gi=0 tb=replace2187_1880 ti=0
theorem shield_f27 : ∀ k, Row314TwoFamilyIndependentFootprints.Shield (12607528545098357596202386 + 17428188652935605013970944 * k) ∧ (12607528545098357596202386 + 17428188652935605013970944 * k) % 576 = 82 :=
  shield_F_of_gate_ticket (α := 197917303157513740) (β := 273593677362757632) (γ := 5218522641848505) (δ := 7213895789838336)
    .of2187_1403 .b2187_1403 seeds_b2187_1403
    gate_b2187_1403_0.2 gate_b2187_1403_0.1
    .breplace2187_1880 ticket_replace2187_1880_0.2 ticket_replace2187_1880_0.1
    (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
-- f_idx=28 tier=1 book=b81_37 gi=0 tb=replace729_661 ti=10
theorem shield_f28 : ∀ k, Row314TwoFamilyIndependentFootprints.Shield (9961504035633270013511314 + 13770420664047885443137536 * k) ∧ (9961504035633270013511314 + 13770420664047885443137536 * k) % 576 = 82 :=
  shield_F_of_gate_ticket (α := 15012393958021782788) (β := 20752587082923245568) (γ := 1832567621828829) (δ := 2533274790395904)
    .of81_37 .b81_37 seeds_b81_37
    gate_b81_37_0.2 gate_b81_37_0.1
    .breplace729_661 ticket_replace729_661_10.2 ticket_replace729_661_10.1
    (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
-- f_idx=29 tier=1 book=b243_27 gi=0 tb=replace729_547 ti=30
theorem shield_f29 : ∀ k, Row314TwoFamilyIndependentFootprints.Shield (46118074239043128790930 + 63751947518740210384896 * k) ∧ (46118074239043128790930 + 63751947518740210384896 * k) % 576 = 82 :=
  shield_F_of_gate_ticket (α := 9773693983087142) (β := 13510798882111488) (γ := 6184915723672332) (δ := 8549802417586176)
    .of243_27 .b243_27 seeds_b243_27
    gate_b243_27_0.2 gate_b243_27_0.1
    .breplace729_547 ticket_replace729_547_30.2 ticket_replace729_547_30.1
    (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
-- f_idx=30 tier=1 book=b2187_20 gi=12 tb=replace729_225 ti=15
theorem shield_f30 : ∀ k, Row314TwoFamilyIndependentFootprints.Shield (33620076120262289298603922 + 46475169741161613370589184 * k) ∧ (33620076120262289298603922 + 46475169741161613370589184 * k) % 576 = 82 :=
  shield_F_of_gate_ticket (α := 6333353701040440179) (β := 8754997675608244224) (γ := 166992724539152229) (δ := 230844665274826752)
    .of2187_20 .b2187_20 seeds_b2187_20
    gate_b2187_20_12.2 gate_b2187_20_12.1
    .breplace729_225 ticket_replace729_225_15.2 ticket_replace729_225_15.1
    (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
-- f_idx=31 tier=1 book=b243_23 gi=0 tb=tickets243_68 ti=0
theorem shield_f31 : ∀ k, Row314TwoFamilyIndependentFootprints.Shield (3935409001731662211149842 + 5440166188265831286177792 * k) ∧ (3935409001731662211149842 + 5440166188265831286177792 * k) % 576 = 82 :=
  shield_F_of_gate_ticket (α := 1668043773113531413) (β := 2305843009213693952) (γ := 49479325789378433) (δ := 68398419340689408)
    .of243_23 .b243_23 seeds_b243_23
    gate_b243_23_0.2 gate_b243_23_0.1
    .btickets243_68 ticket_tickets243_68_0.2 ticket_tickets243_68_0.1
    (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
-- f_idx=32 tier=1 book=b81_19 gi=0 tb=replace2187_945 ti=0
theorem shield_f32 : ∀ k, Row314TwoFamilyIndependentFootprints.Shield (59769024213799618121254546 + 82622523984287312658825216 * k) ∧ (59769024213799618121254546 + 82622523984287312658825216 * k) % 576 = 82 :=
  shield_F_of_gate_ticket (α := 90074363748130693782) (β := 124515522497539473408) (γ := 24739662894689215) (δ := 34199209670344704)
    .of81_19 .b81_19 seeds_b81_19
    gate_b81_19_0.2 gate_b81_19_0.1
    .breplace2187_945 ticket_replace2187_945_0.2 ticket_replace2187_945_0.1
    (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
-- f_idx=33 tier=1 book=b729_409 gi=18 tb=replace243_54 ti=19
theorem shield_f33 : ∀ k, Row314TwoFamilyIndependentFootprints.Shield (25215057090196714700742034 + 34856377305871210027941888 * k) ∧ (25215057090196714700742034 + 34856377305871210027941888 * k) % 576 = 82 :=
  shield_F_of_gate_ticket (α := 938274622376361422) (β := 1297036692682702848) (γ := 24739662894689213) (δ := 34199209670344704)
    .of729_409 .b729_409 seeds_b729_409
    gate_b729_409_18.2 gate_b729_409_18.1
    .breplace243_54 ticket_replace243_54_19.2 ticket_replace243_54_19.1
    (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
-- f_idx=34 tier=1 book=b729_269 gi=0 tb=replace243_127 ti=0
theorem shield_f34 : ∀ k, Row314TwoFamilyIndependentFootprints.Shield (503732352221652558972884626 + 696341272098026404630757376 * k) ∧ (503732352221652558972884626 + 696341272098026404630757376 * k) % 576 = 82 :=
  shield_F_of_gate_ticket (α := 106754801479265967256) (β := 147573952589676412928) (γ := 9500030551560655532) (δ := 13132496513412366336)
    .of729_269 .b729_269 seeds_b729_269
    gate_b729_269_0.2 gate_b729_269_0.1
    .breplace243_127 ticket_replace243_127_0.2 ticket_replace243_127_0.1
    (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
-- f_idx=35 tier=1 book=b81_64 gi=0 tb=replace243_124 ti=5
theorem shield_f35 : ∀ k, Row314TwoFamilyIndependentFootprints.Shield (70837362031169728416163474 + 97922991388784963151200256 * k) ∧ (70837362031169728416163474 + 97922991388784963151200256 * k) % 576 = 82 :=
  shield_F_of_gate_ticket (α := 106754801479265722076) (β := 147573952589676412928) (γ := 87963245847783644) (δ := 121597189939003392)
    .of81_64 .b81_64 seeds_b81_64
    gate_b81_64_0.2 gate_b81_64_0.1
    .breplace243_124 ticket_replace243_124_5.2 ticket_replace243_124_5.1
    (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
-- f_idx=36 tier=1 book=b81_37 gi=0 tb=replace729_70 ti=6
theorem shield_f36 : ∀ k, Row314TwoFamilyIndependentFootprints.Shield (70837362031169920914368146 + 97922991388784963151200256 * k) ∧ (70837362031169920914368146 + 97922991388784963151200256 * k) % 576 = 82 :=
  shield_F_of_gate_ticket (α := 106754801479266012179) (β := 147573952589676412928) (γ := 175926491695567768) (δ := 243194379878006784)
    .of81_37 .b81_37 seeds_b81_37
    gate_b81_37_0.2 gate_b81_37_0.1
    .breplace729_70 ticket_replace729_70_6.2 ticket_replace729_70_6.1
    (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
-- f_idx=37 tier=1 book=b243_51 gi=0 tb=replace243_119 ti=0
theorem shield_f37 : ∀ k, Row314TwoFamilyIndependentFootprints.Shield (1106833781737029581013394 + 1530046740449765049237504 * k) ∧ (1106833781737029581013394 + 1530046740449765049237504 * k) % 576 = 82 :=
  shield_F_of_gate_ticket (α := 1832567621828829) (β := 2533274790395904) (γ := 1546228930918074) (δ := 2137450604396544)
    .of243_51 .b243_51 seeds_b243_51
    gate_b243_51_0.2 gate_b243_51_0.1
    .breplace243_119 ticket_replace243_119_0.2 ticket_replace243_119_0.1
    (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
-- f_idx=38 tier=1 book=b81_64 gi=0 tb=replace243_210 ti=0
theorem shield_f38 : ∀ k, Row314TwoFamilyIndependentFootprints.Shield (70837362031169925000078994 + 97922991388784963151200256 * k) ∧ (70837362031169925000078994 + 97922991388784963151200256 * k) % 576 = 82 :=
  shield_F_of_gate_ticket (α := 106754801479266018336) (β := 147573952589676412928) (γ := 263889737543351667) (δ := 364791569817010176)
    .of81_64 .b81_64 seeds_b81_64
    gate_b81_64_0.2 gate_b81_64_0.1
    .breplace243_210 ticket_replace243_210_0.2 ticket_replace243_210_0.1
    (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
-- f_idx=39 tier=1 book=b243_212 gi=29 tb=replace729_65 ti=0
theorem shield_f39 : ∀ k, Row314TwoFamilyIndependentFootprints.Shield (2213667563474060345309266 + 3060093480899530098475008 * k) ∧ (2213667563474060345309266 + 3060093480899530098475008 * k) % 576 = 82 :=
  shield_F_of_gate_ticket (α := 208505471639191458) (β := 288230376151711744) (γ := 58642163898522597) (δ := 81064793292668928)
    .of243_212 .b243_212 seeds_b243_212
    gate_b243_212_29.2 gate_b243_212_29.1
    .breplace729_65 ticket_replace729_65_0.2 ticket_replace729_65_0.1
    (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
-- f_idx=40 tier=1 book=b81_19 gi=0 tb=replace2187_2181 ti=0
theorem shield_f40 : ∀ k, Row314TwoFamilyIndependentFootprints.Shield (11206692040087422158939794 + 15491723247053871123529728 * k) ∧ (11206692040087422158939794 + 15491723247053871123529728 * k) % 576 = 82 :=
  shield_F_of_gate_ticket (α := 16888943202774495681) (β := 23346660468288651264) (γ := 9277373585508449) (δ := 12824703626379264)
    .of81_19 .b81_19 seeds_b81_19
    gate_b81_19_0.2 gate_b81_19_0.1
    .breplace2187_2181 ticket_replace2187_2181_0.2 ticket_replace2187_2181_0.1
    (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
-- f_idx=41 tier=1 book=b81_37 gi=0 tb=replace243_236 ti=0
theorem shield_f41 : ∀ k, Row314TwoFamilyIndependentFootprints.Shield (8854670253896239572108946 + 12240373923598120393900032 * k) ∧ (8854670253896239572108946 + 12240373923598120393900032 * k) % 576 = 82 :=
  shield_F_of_gate_ticket (α := 13344350184908250704) (β := 18446744073709551616) (γ := 527779475086703273) (δ := 729583139634020352)
    .of81_37 .b81_37 seeds_b81_37
    gate_b81_37_0.2 gate_b81_37_0.1
    .breplace243_236 ticket_replace243_236_0.2 ticket_replace243_236_0.1
    (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
-- f_idx=42 tier=1 book=b729_297 gi=0 tb=replace729_547 ti=30
theorem shield_f42 : ∀ k, Row314TwoFamilyIndependentFootprints.Shield (9961504035633270206327314 + 13770420664047885443137536 * k) ∧ (9961504035633270206327314 + 13770420664047885443137536 * k) % 576 = 82 :=
  shield_F_of_gate_ticket (α := 527779475086703310) (β := 729583139634020352) (γ := 1001956347234913317) (δ := 1385067991648960512)
    .of729_297 .b729_297 seeds_b729_297
    gate_b729_297_0.2 gate_b729_297_0.1
    .breplace729_547 ticket_replace729_547_30.2 ticket_replace729_547_30.1
    (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
-- f_idx=43 tier=1 book=b81_19 gi=0 tb=tickets81_37 ti=0
theorem shield_f43 : ∀ k, Row314TwoFamilyIndependentFootprints.Shield (2213667563474060869027474 + 3060093480899530098475008 * k) ∧ (2213667563474060869027474 + 3060093480899530098475008 * k) % 576 = 82 :=
  shield_F_of_gate_ticket (α := 3336087546227064146) (β := 4611686018427387904) (γ := 65972434385837937) (δ := 91197892454252544)
    .of81_19 .b81_19 seeds_b81_19
    gate_b81_19_0.2 gate_b81_19_0.1
    .btickets81_37 ticket_tickets81_37_0.2 ticket_tickets81_37_0.1
    (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
-- f_idx=44 tier=1 book=b729_435 gi=0 tb=replace729_547 ti=30
theorem shield_f44 : ∀ k, Row314TwoFamilyIndependentFootprints.Shield (87552281563183062970066 + 121029087867608368152576 * k) ∧ (87552281563183062970066 + 121029087867608368152576 * k) % 576 = 82 :=
  shield_F_of_gate_ticket (α := 4638686792754228) (β := 6412351813189632) (γ := 8806256958119357) (δ := 12173449145352192)
    .of729_435 .b729_435 seeds_b729_435
    gate_b729_435_0.2 gate_b729_435_0.1
    .breplace729_547 ticket_replace729_547_30.2 ticket_replace729_547_30.1
    (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
-- f_idx=45 tier=1 book=b243_217 gi=1 tb=replace729_92 ti=0
theorem shield_f45 : ∀ k, Row314TwoFamilyIndependentFootprints.Shield (39846016142533079193054610 + 55081682656191541772550144 * k) ∧ (39846016142533079193054610 + 55081682656191541772550144 * k) % 576 = 82 :=
  shield_F_of_gate_ticket (α := 263889737543351643) (β := 364791569817010176) (γ := 74218988684067649) (δ := 102597629011034112)
    .of243_217 .b243_217 seeds_b243_217
    gate_b243_217_1.2 gate_b243_217_1.1
    .breplace729_92 ticket_replace729_92_0.2 ticket_replace729_92_0.1
    (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
-- f_idx=46 tier=1 book=b27_13 gi=23 tb=replace243_236 ti=0
theorem shield_f46 : ∀ k, Row314TwoFamilyIndependentFootprints.Shield (553416890868517100219794 + 765023370224882524618752 * k) ∧ (553416890868517100219794 + 765023370224882524618752 * k) % 576 = 82 :=
  shield_F_of_gate_ticket (α := 58642163898522810) (β := 81064793292668928) (γ := 773114465459039) (δ := 1068725302198272)
    .of27_13 .b27_13 seeds_b27_13
    gate_b27_13_23.2 gate_b27_13_23.1
    .breplace243_236 ticket_replace243_236_0.2 ticket_replace243_236_0.1
    (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
-- f_idx=47 tier=3 book=b81_37 gi=0 tb=replace729_398 ti=0
theorem shield_f47 : ∀ k, Row314TwoFamilyIndependentFootprints.Shield (67240152240524572579661458 + 92950339482323226741178368 * k) ∧ (67240152240524572579661458 + 92950339482323226741178368 * k) % 576 = 82 :=
  shield_F_of_gate_ticket (α := 101333659216647033810) (β := 140079962809731907584) (γ := 250489086808728323) (δ := 346266997912240128)
    .of81_37 .b81_37 seeds_b81_37
    gate_b81_37_0.2 gate_b81_37_0.1
    .breplace729_398 ticket_replace729_398_0.2 ticket_replace729_398_0.1
    (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
-- f_idx=48 tier=1 book=b243_240 gi=11 tb=replace243_119 ti=0
theorem shield_f48 : ∀ k, Row314TwoFamilyIndependentFootprints.Shield (159384064570132386273166738 + 220326730624766167090200576 * k) ∧ (159384064570132386273166738 + 220326730624766167090200576 * k) % 576 = 82 :=
  shield_F_of_gate_ticket (α := 87963245847783918) (β := 121597189939003392) (γ := 74218988684067681) (δ := 102597629011034112)
    .of243_240 .b243_240 seeds_b243_240
    gate_b243_240_11.2 gate_b243_240_11.1
    .breplace243_119 ticket_replace243_119_0.2 ticket_replace243_119_0.1
    (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
-- f_idx=49 tier=3 book=b81_37 gi=0 tb=tickets243_68 ti=0
theorem shield_f49 : ∀ k, Row314TwoFamilyIndependentFootprints.Shield (53128021523377411046975122 + 73442243541588722363400192 * k) ∧ (53128021523377411046975122 + 73442243541588722363400192 * k) % 576 = 82 :=
  shield_F_of_gate_ticket (α := 80066101109449464467) (β := 110680464442257309696) (γ := 791669212630054518) (δ := 1094374709451030528)
    .of81_37 .b81_37 seeds_b81_37
    gate_b81_37_0.2 gate_b81_37_0.1
    .btickets243_68 ticket_tickets243_68_0.2 ticket_tickets243_68_0.1
    (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
-- f_idx=50 tier=3 book=b81_64 gi=0 tb=replace729_721 ti=5
theorem shield_f50 : ∀ k, Row314TwoFamilyIndependentFootprints.Shield (53128021523377464509580946 + 73442243541588722363400192 * k) ∧ (53128021523377464509580946 + 73442243541588722363400192 * k) % 576 = 82 :=
  shield_F_of_gate_ticket (α := 80066101109449545037) (β := 110680464442257309696) (γ := 131944868771675884) (δ := 182395784908505088)
    .of81_64 .b81_64 seeds_b81_64
    gate_b81_64_0.2 gate_b81_64_0.1
    .breplace729_721 ticket_replace729_721_5.2 ticket_replace729_721_5.1
    (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
-- f_idx=51 tier=1 book=b81_73 gi=0 tb=replace243_145 ti=0
theorem shield_f51 : ∀ k, Row314TwoFamilyIndependentFootprints.Shield (70837362031169929383577234 + 97922991388784963151200256 * k) ∧ (70837362031169929383577234 + 97922991388784963151200256 * k) % 576 = 82 :=
  shield_F_of_gate_ticket (α := 106754801479266024942) (β := 147573952589676412928) (γ := 131944868771675840) (δ := 182395784908505088)
    .of81_73 .b81_73 seeds_b81_73
    gate_b81_73_0.2 gate_b81_73_0.1
    .breplace243_145 ticket_replace243_145_0.2 ticket_replace243_145_0.1
    (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
-- f_idx=52 tier=2 book=b729_597 gi=0 tb=replace729_547 ti=30
theorem shield_f52 : ∀ k, Row314TwoFamilyIndependentFootprints.Shield (23612454010390069372499218 + 32640997129594987717066752 * k) ∧ (23612454010390069372499218 + 32640997129594987717066752 * k) % 576 = 82 :=
  shield_F_of_gate_ticket (α := 19547387966174274) (β := 27021597764222976) (γ := 37109494342033976) (δ := 51298814505517056)
    .of729_597 .b729_597 seeds_b729_597
    gate_b729_597_0.2 gate_b729_597_0.1
    .breplace729_547 ticket_replace729_547_30.2 ticket_replace729_547_30.1
    (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
-- f_idx=53 tier=1 book=b81_69 gi=0 tb=replace243_168 ti=0
theorem shield_f53 : ∀ k, Row314TwoFamilyIndependentFootprints.Shield (491926125216457759753234 + 680020773533228910772224 * k) ∧ (491926125216457759753234 + 680020773533228910772224 * k) % 576 = 82 :=
  shield_F_of_gate_ticket (α := 104252735819595708) (β := 144115188075855872) (γ := 2061638574557433) (δ := 2849934139195392)
    .of81_69 .b81_69 seeds_b81_69
    gate_b81_69_0.2 gate_b81_69_0.1
    .breplace243_168 ticket_replace243_168_0.2 ticket_replace243_168_0.1
    (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
-- f_idx=54 tier=3 book=b243_27 gi=0 tb=replace2187_76 ti=0
theorem shield_f54 : ∀ k, Row314TwoFamilyIndependentFootprints.Shield (377799264166239581110800274 + 522255954073519803473068032 * k) ∧ (377799264166239581110800274 + 522255954073519803473068032 * k) % 576 = 82 :=
  shield_F_of_gate_ticket (α := 80066101109449509749) (β := 110680464442257309696) (γ := 2375007637890164900) (δ := 3283124128353091584)
    .of243_27 .b243_27 seeds_b243_27
    gate_b243_27_0.2 gate_b243_27_0.1
    .breplace2187_76 ticket_replace2187_76_0.2 ticket_replace2187_76_0.1
    (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
-- f_idx=55 tier=1 book=b729_358 gi=5 tb=replace243_129 ti=0
theorem shield_f55 : ∀ k, Row314TwoFamilyIndependentFootprints.Shield (141674724062339841942653458 + 195845982777569926302400512 * k) ∧ (141674724062339841942653458 + 195845982777569926302400512 * k) % 576 = 82 :=
  shield_F_of_gate_ticket (α := 2502065659670297161) (β := 3458764513820540928) (γ := 1781255728417623662) (δ := 2462343096264818688)
    .of729_358 .b729_358 seeds_b729_358
    gate_b729_358_5.2 gate_b729_358_5.1
    .breplace243_129 ticket_replace243_129_0.2 ticket_replace243_129_0.1
    (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
-- f_idx=56 tier=3 book=b81_64 gi=0 tb=replace243_129 ti=0
theorem shield_f56 : ∀ k, Row314TwoFamilyIndependentFootprints.Shield (3320501345211091284919954 + 4590140221349295147712512 * k) ∧ (3320501345211091284919954 + 4590140221349295147712512 * k) % 576 = 82 :=
  shield_F_of_gate_ticket (α := 5004131319340596191) (β := 6917529027641081856) (γ := 395834606315027627) (δ := 547187354725515264)
    .of81_64 .b81_64 seeds_b81_64
    gate_b81_64_0.2 gate_b81_64_0.1
    .breplace243_129 ticket_replace243_129_0.2 ticket_replace243_129_0.1
    (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
-- f_idx=57 tier=1 book=b81_64 gi=0 tb=tickets81_24 ti=0
theorem shield_f57 : ∀ k, Row314TwoFamilyIndependentFootprints.Shield (2801673010021857271096978 + 3872930811763467780882432 * k) ∧ (2801673010021857271096978 + 3872930811763467780882432 * k) % 576 = 82 :=
  shield_F_of_gate_ticket (α := 4222235800693626528) (β := 5836665117072162816) (γ := 333985449078304441) (δ := 461689330549653504)
    .of81_64 .b81_64 seeds_b81_64
    gate_b81_64_0.2 gate_b81_64_0.1
    .btickets81_24 ticket_tickets81_24_0.2 ticket_tickets81_24_0.1
    (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
-- f_idx=58 tier=1 book=b243_147 gi=0 tb=replace729_547 ti=30
theorem shield_f58 : ∀ k, Row314TwoFamilyIndependentFootprints.Shield (61490765652057255263122 + 85002596691653613846528 * k) ∧ (61490765652057255263122 + 85002596691653613846528 * k) % 576 = 82 :=
  shield_F_of_gate_ticket (α := 6515795988724734) (β := 9007199254740992) (γ := 4123277149114871) (δ := 5699868278390784)
    .of243_147 .b243_147 seeds_b243_147
    gate_b243_147_0.2 gate_b243_147_0.1
    .breplace729_547 ticket_replace729_547_30.2 ticket_replace729_547_30.1
    (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
-- f_idx=59 tier=1 book=b81_19 gi=0 tb=tickets243_161 ti=0
theorem shield_f59 : ∀ k, Row314TwoFamilyIndependentFootprints.Shield (4427335126948120051811986 + 6120186961799060196950016 * k) ∧ (4427335126948120051811986 + 6120186961799060196950016 * k) % 576 = 82 :=
  shield_F_of_gate_ticket (α := 6672175092454125752) (β := 9223372036854775808) (γ := 131944868771675825) (δ := 182395784908505088)
    .of81_19 .b81_19 seeds_b81_19
    gate_b81_19_0.2 gate_b81_19_0.1
    .btickets243_161 ticket_tickets243_161_0.2 ticket_tickets243_161_0.1
    (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
-- f_idx=60 tier=1 book=b243_217 gi=1 tb=replace729_92 ti=0
theorem shield_f60 : ∀ k, Row314TwoFamilyIndependentFootprints.Shield (15741636006926638503390610 + 21760664753063325144711168 * k) ∧ (15741636006926638503390610 + 21760664753063325144711168 * k) % 576 = 82 :=
  shield_F_of_gate_ticket (α := 104252735819595643) (β := 144115188075855872) (γ := 29321081949261274) (δ := 40532396646334464)
    .of243_217 .b243_217 seeds_b243_217
    gate_b243_217_1.2 gate_b243_217_1.1
    .breplace729_92 ticket_replace729_92_0.2 ticket_replace729_92_0.1
    (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
-- f_idx=61 tier=1 book=b243_217 gi=0 tb=replace2187_418 ti=0
theorem shield_f61 : ∀ k, Row314TwoFamilyIndependentFootprints.Shield (14942256053449904931014290 + 20655630996071828164706304 * k) ∧ (14942256053449904931014290 + 20655630996071828164706304 * k) % 576 = 82 :=
  shield_F_of_gate_ticket (α := 7506196979010891348) (β := 10376293541461622784) (γ := 49479325789378433) (δ := 68398419340689408)
    .of243_217 .b243_217 seeds_b243_217
    gate_b243_217_0.2 gate_b243_217_0.1
    .breplace2187_418 ticket_replace2187_418_0.2 ticket_replace2187_418_0.1
    (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
-- f_idx=62 tier=1 book=b729_257 gi=17 tb=tickets243_161 ti=0
theorem shield_f62 : ∀ k, Row314TwoFamilyIndependentFootprints.Shield (491926125216457815536530 + 680020773533228910772224 * k) ∧ (491926125216457815536530 + 680020773533228910772224 * k) % 576 = 82 :=
  shield_F_of_gate_ticket (α := 208505471639191442) (β := 288230376151711744) (γ := 37109494342033827) (δ := 51298814505517056)
    .of729_257 .b729_257 seeds_b729_257
    gate_b729_257_17.2 gate_b729_257_17.1
    .btickets243_161 ticket_tickets243_161_0.2 ticket_tickets243_161_0.1
    (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
-- f_idx=63 tier=3 book=b6561_1959 gi=1 tb=replace243_119 ti=0
theorem shield_f63 : ∀ k, Row314TwoFamilyIndependentFootprints.Shield (13282005380844410399360530 + 18360560885397180590850048 * k) ∧ (13282005380844410399360530 + 18360560885397180590850048 * k) % 576 = 82 :=
  shield_F_of_gate_ticket (α := 21990811461946053) (β := 30399297484750848) (γ := 500978173617458548) (δ := 692533995824480256)
    .of6561_1959 .b6561_1959 seeds_b6561_1959
    gate_b6561_1959_1.2 gate_b6561_1959_1.1
    .breplace243_119 ticket_replace243_119_0.2 ticket_replace243_119_0.1
    (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)

end CollatzConjecture.Row314FShardBulk64
