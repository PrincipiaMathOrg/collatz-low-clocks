import Mathlib
import Collatz.Community.Ledger.Row314CarrySixCatalog
import Collatz.Community.Ledger.Row314ConditionalInteriorCore
import Collatz.Community.Ledger.B17D7ShieldCarryA
import Collatz.Community.Ledger.B17D7ShieldCarryB
import Collatz.Community.Ledger.B17D7ShieldCarryC
import Collatz.Community.Ledger.B17D7ShieldCarryD
import Collatz.Community.Ledger.B17D7ShieldTransition
import Collatz.Community.Ledger.B17D7Merging

namespace CollatzConjecture.B17D7ShieldAssembly

/-! Assembly (lean-d, stage 2d of lean-d2b274b70ee3 part (1)):
every carry Book gate and every Registered transition gate is
gcd-obstructed against D0, and against D7 except the four named
hit gates.  Generated case splits over the 867 Book and 71
Registered constructors, each discharged by the corresponding
landed reflection fact (CarryA 6068481e, CarryB a6f34d8f,
CarryC 695cc170, CarryD d3eb37c0, Transition 7e872105). -/

open Row314CarrySix (Book)
open Row314ConditionalInterior (Registered)
open B17D7Merging (d7Form)

def obstructed (a m c s : ℕ) : Prop :=
  a % Nat.gcd m s ≠ c % Nat.gcd m s

/-- The four D7 hit gates (constant, slope). -/
def IsHitGate (c s : ℕ) : Prop :=
  (c = 21625767442 ∧ s = 16529940864) ∨
  (c = 15176431954 ∧ s = 8264970432) ∨
  (c = 6230707858 ∧ s = 5509980288) ∨
  (c = 492454744210 ∧ s = 297538935552)

private theorem aux {book : List ThreeHeightSixGateCertificates.Gate}
    (hall : (book.all fun g => decide
      (B17D7ShieldCarryA.obstructed 777854098 2415919104 g.form.constant g.form.slope ∧
       B17D7ShieldCarryA.obstructed 1750172050 5435817984 g.form.constant g.form.slope)) = true)
    {g : ThreeHeightSixGateCertificates.Gate} (hg : g ∈ book) :
    obstructed 1750172050 5435817984 g.form.constant g.form.slope ∧
    (obstructed 777854098 2415919104 g.form.constant g.form.slope ∨
     IsHitGate g.form.constant g.form.slope) :=
  ⟨(of_decide_eq_true (List.all_eq_true.mp hall g hg)).2,
   Or.inl (of_decide_eq_true (List.all_eq_true.mp hall g hg)).1⟩

private theorem auxHit0 {book : List ThreeHeightSixGateCertificates.Gate}
    (hall : (book.all fun g => decide
      (B17D7ShieldCarryA.obstructed 1750172050 5435817984 g.form.constant g.form.slope ∧
       (B17D7ShieldCarryA.obstructed 777854098 2415919104 g.form.constant g.form.slope ∨
        (g.form.constant = 21625767442 ∧ g.form.slope = 16529940864)))) = true)
    {g : ThreeHeightSixGateCertificates.Gate} (hg : g ∈ book) :
    obstructed 1750172050 5435817984 g.form.constant g.form.slope ∧
    (obstructed 777854098 2415919104 g.form.constant g.form.slope ∨
     IsHitGate g.form.constant g.form.slope) := by
  have h := of_decide_eq_true (List.all_eq_true.mp hall g hg)
  refine ⟨h.1, ?_⟩
  rcases h.2 with h7 | ⟨hc, hs⟩
  · exact Or.inl h7
  · exact Or.inr (Or.inl ⟨hc, hs⟩)

private theorem auxHit1 {book : List ThreeHeightSixGateCertificates.Gate}
    (hall : (book.all fun g => decide
      (B17D7ShieldCarryA.obstructed 1750172050 5435817984 g.form.constant g.form.slope ∧
       (B17D7ShieldCarryA.obstructed 777854098 2415919104 g.form.constant g.form.slope ∨
        (g.form.constant = 15176431954 ∧ g.form.slope = 8264970432)))) = true)
    {g : ThreeHeightSixGateCertificates.Gate} (hg : g ∈ book) :
    obstructed 1750172050 5435817984 g.form.constant g.form.slope ∧
    (obstructed 777854098 2415919104 g.form.constant g.form.slope ∨
     IsHitGate g.form.constant g.form.slope) := by
  have h := of_decide_eq_true (List.all_eq_true.mp hall g hg)
  refine ⟨h.1, ?_⟩
  rcases h.2 with h7 | ⟨hc, hs⟩
  · exact Or.inl h7
  · exact Or.inr (Or.inr (Or.inl ⟨hc, hs⟩))

private theorem auxHit2 {book : List ThreeHeightSixGateCertificates.Gate}
    (hall : (book.all fun g => decide
      (B17D7ShieldCarryA.obstructed 1750172050 5435817984 g.form.constant g.form.slope ∧
       (B17D7ShieldCarryA.obstructed 777854098 2415919104 g.form.constant g.form.slope ∨
        (g.form.constant = 6230707858 ∧ g.form.slope = 5509980288)))) = true)
    {g : ThreeHeightSixGateCertificates.Gate} (hg : g ∈ book) :
    obstructed 1750172050 5435817984 g.form.constant g.form.slope ∧
    (obstructed 777854098 2415919104 g.form.constant g.form.slope ∨
     IsHitGate g.form.constant g.form.slope) := by
  have h := of_decide_eq_true (List.all_eq_true.mp hall g hg)
  refine ⟨h.1, ?_⟩
  rcases h.2 with h7 | ⟨hc, hs⟩
  · exact Or.inl h7
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hc, hs⟩)))

private theorem auxHit3 {book : List ThreeHeightSixGateCertificates.Gate}
    (hall : (book.all fun g => decide
      (B17D7ShieldCarryA.obstructed 1750172050 5435817984 g.form.constant g.form.slope ∧
       (B17D7ShieldCarryA.obstructed 777854098 2415919104 g.form.constant g.form.slope ∨
        (g.form.constant = 492454744210 ∧ g.form.slope = 297538935552)))) = true)
    {g : ThreeHeightSixGateCertificates.Gate} (hg : g ∈ book) :
    obstructed 1750172050 5435817984 g.form.constant g.form.slope ∧
    (obstructed 777854098 2415919104 g.form.constant g.form.slope ∨
     IsHitGate g.form.constant g.form.slope) := by
  have h := of_decide_eq_true (List.all_eq_true.mp hall g hg)
  refine ⟨h.1, ?_⟩
  rcases h.2 with h7 | ⟨hc, hs⟩
  · exact Or.inl h7
  · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨hc, hs⟩)))

private theorem auxR {book : List Row314FootInterior.Receipt}
    (hall : (book.all fun r => decide
      (B17D7ShieldTransition.obstructed 777854098 2415919104 r.gate.form.constant r.gate.form.slope ∧
       B17D7ShieldTransition.obstructed 1750172050 5435817984 r.gate.form.constant r.gate.form.slope)) = true)
    {r : Row314FootInterior.Receipt} (hr : r ∈ book) :
    obstructed 1750172050 5435817984 r.gate.form.constant r.gate.form.slope ∧
    obstructed 777854098 2415919104 r.gate.form.constant r.gate.form.slope :=
  ⟨(of_decide_eq_true (List.all_eq_true.mp hall r hr)).2,
   (of_decide_eq_true (List.all_eq_true.mp hall r hr)).1⟩

set_option maxHeartbeats 4000000 in
theorem carry_gate_obstructed {f : ThreeHeightSixGateCertificates.Form}
    {gs : List ThreeHeightSixGateCertificates.Gate} (h : Book f gs)
    {g : ThreeHeightSixGateCertificates.Gate} (hg : g ∈ gs) :
    obstructed 1750172050 5435817984 g.form.constant g.form.slope ∧
    (obstructed 777854098 2415919104 g.form.constant g.form.slope ∨
     IsHitGate g.form.constant g.form.slope) := by
  cases h
  · exact aux B17D7ShieldCarryA.b81_69_obstructed hg
  · exact aux B17D7ShieldCarryA.b81_64_obstructed hg
  · exact aux B17D7ShieldCarryA.b81_52_obstructed hg
  · exact aux B17D7ShieldCarryA.b81_53_obstructed hg
  · exact aux B17D7ShieldCarryA.b243_27_obstructed hg
  · exact aux B17D7ShieldCarryA.b243_108_obstructed hg
  · exact aux B17D7ShieldCarryA.b243_189_obstructed hg
  · exact aux B17D7ShieldCarryA.b243_30_obstructed hg
  · exact aux B17D7ShieldCarryA.b243_201_obstructed hg
  · exact aux B17D7ShieldCarryA.b243_66_obstructed hg
  · exact aux B17D7ShieldCarryA.b243_228_obstructed hg
  · exact aux B17D7ShieldCarryA.b243_102_obstructed hg
  · exact aux B17D7ShieldCarryA.b243_51_obstructed hg
  · exact aux B17D7ShieldCarryA.b243_55_obstructed hg
  · exact aux B17D7ShieldCarryA.b243_217_obstructed hg
  · exact aux B17D7ShieldCarryA.b243_22_obstructed hg
  · exact aux B17D7ShieldCarryA.b243_103_obstructed hg
  · exact aux B17D7ShieldCarryA.b243_184_obstructed hg
  · exact aux B17D7ShieldCarryA.b243_130_obstructed hg
  · exact aux B17D7ShieldCarryA.b243_211_obstructed hg
  · exact aux B17D7ShieldCarryA.b243_157_obstructed hg
  · exact aux B17D7ShieldCarryA.b243_97_obstructed hg
  · exact aux B17D7ShieldCarryA.b243_29_obstructed hg
  · exact aux B17D7ShieldCarryA.b243_137_obstructed hg
  · exact aux B17D7ShieldCarryA.b243_119_obstructed hg
  · exact aux B17D7ShieldCarryA.b243_236_obstructed hg
  · exact aux B17D7ShieldCarryA.b243_158_obstructed hg
  · exact aux B17D7ShieldCarryA.b243_239_obstructed hg
  · exact aux B17D7ShieldCarryA.b243_89_obstructed hg
  · exact aux B17D7ShieldCarryA.b243_224_obstructed hg
  · exact aux B17D7ShieldCarryA.b243_206_obstructed hg
  · exact aux B17D7ShieldCarryA.b729_297_obstructed hg
  · exact aux B17D7ShieldCarryA.b729_585_obstructed hg
  · exact aux B17D7ShieldCarryA.b729_408_obstructed hg
  · exact aux B17D7ShieldCarryA.b729_255_obstructed hg
  · exact aux B17D7ShieldCarryA.b729_498_obstructed hg
  · exact aux B17D7ShieldCarryA.b729_93_obstructed hg
  · exact aux B17D7ShieldCarryA.b729_417_obstructed hg
  · exact aux B17D7ShieldCarryA.b729_660_obstructed hg
  · exact aux B17D7ShieldCarryA.b729_399_obstructed hg
  · exact aux B17D7ShieldCarryA.b729_330_obstructed hg
  · exact aux B17D7ShieldCarryA.b729_573_obstructed hg
  · exact aux B17D7ShieldCarryA.b729_177_obstructed hg
  · exact aux B17D7ShieldCarryA.b729_420_obstructed hg
  · exact aux B17D7ShieldCarryA.b729_645_obstructed hg
  · exact aux B17D7ShieldCarryA.b729_82_obstructed hg
  · exact aux B17D7ShieldCarryA.b729_325_obstructed hg
  · exact aux B17D7ShieldCarryA.b729_568_obstructed hg
  · exact aux B17D7ShieldCarryA.b729_85_obstructed hg
  · exact aux B17D7ShieldCarryA.b729_328_obstructed hg
  · exact aux B17D7ShieldCarryA.b729_238_obstructed hg
  · exact aux B17D7ShieldCarryA.b729_481_obstructed hg
  · exact aux B17D7ShieldCarryA.b729_565_obstructed hg
  · exact aux B17D7ShieldCarryA.b729_241_obstructed hg
  · exact aux B17D7ShieldCarryA.b729_218_obstructed hg
  · exact aux B17D7ShieldCarryA.b729_704_obstructed hg
  · exact aux B17D7ShieldCarryA.b729_47_obstructed hg
  · exact aux B17D7ShieldCarryA.b729_128_obstructed hg
  · exact aux B17D7ShieldCarryA.b729_209_obstructed hg
  · exact aux B17D7ShieldCarryA.b729_452_obstructed hg
  · exact aux B17D7ShieldCarryA.b729_74_obstructed hg
  · exact aux B17D7ShieldCarryA.b729_194_obstructed hg
  · exact aux B17D7ShieldCarryA.b729_680_obstructed hg
  · exact aux B17D7ShieldCarryA.b729_383_obstructed hg
  · exact aux B17D7ShieldCarryA.b729_221_obstructed hg
  · exact aux B17D7ShieldCarryA.b729_14_obstructed hg
  · exact aux B17D7ShieldCarryA.b729_251_obstructed hg
  · exact aux B17D7ShieldCarryA.b729_494_obstructed hg
  · exact aux B17D7ShieldCarryA.b729_152_obstructed hg
  · exact aux B17D7ShieldCarryA.b729_269_obstructed hg
  · exact aux B17D7ShieldCarryA.b2187_828_obstructed hg
  · exact aux B17D7ShieldCarryA.b2187_1368_obstructed hg
  · exact aux B17D7ShieldCarryA.b2187_2097_obstructed hg
  · exact aux B17D7ShieldCarryA.b2187_1380_obstructed hg
  · exact aux B17D7ShieldCarryA.b2187_138_obstructed hg
  · exact aux B17D7ShieldCarryA.b2187_741_obstructed hg
  · exact aux B17D7ShieldCarryA.b2187_372_obstructed hg
  · exact aux B17D7ShieldCarryA.b2187_1830_obstructed hg
  · exact aux B17D7ShieldCarryA.b2187_318_obstructed hg
  · exact aux B17D7ShieldCarryA.b2187_1776_obstructed hg
  · exact aux B17D7ShieldCarryA.b2187_1290_obstructed hg
  · exact aux B17D7ShieldCarryA.b2187_1572_obstructed hg
  · exact aux B17D7ShieldCarryA.b2187_1329_obstructed hg
  · exact aux B17D7ShieldCarryA.b2187_15_obstructed hg
  · exact aux B17D7ShieldCarryA.b2187_744_obstructed hg
  · exact aux B17D7ShieldCarryA.b2187_1230_obstructed hg
  · exact aux B17D7ShieldCarryA.b2187_91_obstructed hg
  · exact aux B17D7ShieldCarryA.b2187_820_obstructed hg
  · exact aux B17D7ShieldCarryA.b2187_976_obstructed hg
  · exact aux B17D7ShieldCarryA.b2187_1705_obstructed hg
  · exact aux B17D7ShieldCarryA.b2187_49_obstructed hg
  · exact aux B17D7ShieldCarryA.b2187_778_obstructed hg
  · exact aux B17D7ShieldCarryA.b2187_292_obstructed hg
  · exact aux B17D7ShieldCarryA.b2187_805_obstructed hg
  · exact aux B17D7ShieldCarryA.b2187_70_obstructed hg
  · exact aux B17D7ShieldCarryA.b2187_646_obstructed hg
  · exact aux B17D7ShieldCarryA.b2187_1375_obstructed hg
  · exact aux B17D7ShieldCarryA.b2187_2104_obstructed hg
  · exact aux B17D7ShieldCarryA.b2187_785_obstructed hg
  · exact aux B17D7ShieldCarryA.b2187_542_obstructed hg
  · exact aux B17D7ShieldCarryA.b2187_506_obstructed hg
  · exact aux B17D7ShieldCarryA.b2187_1964_obstructed hg
  · exact aux B17D7ShieldCarryA.b2187_1991_obstructed hg
  · exact aux B17D7ShieldCarryA.b2187_1289_obstructed hg
  · exact aux B17D7ShieldCarryA.b2187_464_obstructed hg
  · exact aux B17D7ShieldCarryA.b2187_1922_obstructed hg
  · exact aux B17D7ShieldCarryA.b2187_1232_obstructed hg
  · exact aux B17D7ShieldCarryA.b2187_1160_obstructed hg
  · exact aux B17D7ShieldCarryA.b2187_1889_obstructed hg
  · exact aux B17D7ShieldCarryA.b6561_1476_obstructed hg
  · exact aux B17D7ShieldCarryA.b6561_1071_obstructed hg
  · exact aux B17D7ShieldCarryA.b6561_1800_obstructed hg
  · exact aux B17D7ShieldCarryA.b6561_3096_obstructed hg
  · exact aux B17D7ShieldCarryA.b6561_423_obstructed hg
  · exact aux B17D7ShieldCarryA.b6561_2610_obstructed hg
  · exact aux B17D7ShieldCarryA.b6561_4797_obstructed hg
  · exact aux B17D7ShieldCarryA.b6561_1881_obstructed hg
  · exact aux B17D7ShieldCarryA.b6561_2826_obstructed hg
  · exact aux B17D7ShieldCarryA.b6561_5013_obstructed hg
  · exact aux B17D7ShieldCarryA.b6561_1110_obstructed hg
  · exact aux B17D7ShieldCarryA.b6561_5844_obstructed hg
  · exact aux B17D7ShieldCarryA.b6561_5466_obstructed hg
  · exact aux B17D7ShieldCarryA.b6561_5421_obstructed hg
  · exact aux B17D7ShieldCarryA.b6561_561_obstructed hg
  · exact aux B17D7ShieldCarryA.b6561_4632_obstructed hg
  · exact aux B17D7ShieldCarryA.b6561_5361_obstructed hg
  · exact aux B17D7ShieldCarryA.b6561_2191_obstructed hg
  · exact aux B17D7ShieldCarryA.b6561_3649_obstructed hg
  · exact aux B17D7ShieldCarryA.b6561_5836_obstructed hg
  · exact aux B17D7ShieldCarryA.b6561_76_obstructed hg
  · exact aux B17D7ShieldCarryA.b6561_3721_obstructed hg
  · exact aux B17D7ShieldCarryA.b6561_5173_obstructed hg
  · exact aux B17D7ShieldCarryA.b6561_299_obstructed hg
  · exact aux B17D7ShieldCarryA.b6561_5402_obstructed hg
  · exact aux B17D7ShieldCarryA.b6561_1757_obstructed hg
  · exact aux B17D7ShieldCarryA.b6561_3458_obstructed hg
  · exact aux B17D7ShieldCarryA.b6561_749_obstructed hg
  · exact aux B17D7ShieldCarryA.b6561_4934_obstructed hg
  · exact aux B17D7ShieldCarryA.b6561_4205_obstructed hg
  · exact aux B17D7ShieldCarryA.b6561_2286_obstructed hg
  · exact aux B17D7ShieldCarryA.b6561_4473_obstructed hg
  · exact aux B17D7ShieldCarryA.b6561_1470_obstructed hg
  · exact aux B17D7ShieldCarryA.b6561_987_obstructed hg
  · exact aux B17D7ShieldCarryA.b6561_1462_obstructed hg
  · exact aux B17D7ShieldCarryA.b6561_2986_obstructed hg
  · exact aux B17D7ShieldCarryA.b6561_5123_obstructed hg
  · exact aux B17D7ShieldCarryA.b27_9_obstructed hg
  · exact aux B17D7ShieldCarryA.b27_13_obstructed hg
  · exact aux B17D7ShieldCarryA.b81_25_obstructed hg
  · exact aux B17D7ShieldCarryA.b81_37_obstructed hg
  · exact aux B17D7ShieldCarryA.b81_42_obstructed hg
  · exact aux B17D7ShieldCarryA.b81_58_obstructed hg
  · exact aux B17D7ShieldCarryA.b81_68_obstructed hg
  · exact aux B17D7ShieldCarryA.b81_80_obstructed hg
  · exact aux B17D7ShieldCarryA.b243_0_obstructed hg
  · exact aux B17D7ShieldCarryA.b243_1_obstructed hg
  · exact aux B17D7ShieldCarryA.b243_3_obstructed hg
  · exact aux B17D7ShieldCarryA.b243_7_obstructed hg
  · exact aux B17D7ShieldCarryA.b243_10_obstructed hg
  · exact aux B17D7ShieldCarryA.b243_11_obstructed hg
  · exact aux B17D7ShieldCarryA.b243_16_obstructed hg
  · exact aux B17D7ShieldCarryA.b243_23_obstructed hg
  · exact aux B17D7ShieldCarryA.b243_31_obstructed hg
  · exact aux B17D7ShieldCarryA.b243_32_obstructed hg
  · exact aux B17D7ShieldCarryA.b243_33_obstructed hg
  · exact aux B17D7ShieldCarryA.b243_38_obstructed hg
  · exact aux B17D7ShieldCarryA.b243_39_obstructed hg
  · exact aux B17D7ShieldCarryA.b243_43_obstructed hg
  · exact aux B17D7ShieldCarryA.b243_44_obstructed hg
  · exact aux B17D7ShieldCarryA.b243_48_obstructed hg
  · exact aux B17D7ShieldCarryA.b243_62_obstructed hg
  · exact aux B17D7ShieldCarryA.b243_77_obstructed hg
  · exact aux B17D7ShieldCarryA.b243_78_obstructed hg
  · exact aux B17D7ShieldCarryA.b243_81_obstructed hg
  · exact aux B17D7ShieldCarryA.b243_83_obstructed hg
  · exact aux B17D7ShieldCarryA.b243_84_obstructed hg
  · exact aux B17D7ShieldCarryA.b243_88_obstructed hg
  · exact aux B17D7ShieldCarryA.b243_95_obstructed hg
  · exact aux B17D7ShieldCarryA.b243_101_obstructed hg
  · exact aux B17D7ShieldCarryA.b243_104_obstructed hg
  · exact aux B17D7ShieldCarryA.b243_107_obstructed hg
  · exact aux B17D7ShieldCarryA.b243_112_obstructed hg
  · exact aux B17D7ShieldCarryA.b243_113_obstructed hg
  · exact aux B17D7ShieldCarryA.b243_125_obstructed hg
  · exact aux B17D7ShieldCarryA.b243_126_obstructed hg
  · exact aux B17D7ShieldCarryA.b243_131_obstructed hg
  · exact aux B17D7ShieldCarryA.b243_136_obstructed hg
  · exact aux B17D7ShieldCarryA.b243_142_obstructed hg
  · exact aux B17D7ShieldCarryA.b243_147_obstructed hg
  · exact aux B17D7ShieldCarryA.b243_162_obstructed hg
  · exact aux B17D7ShieldCarryA.b243_164_obstructed hg
  · exact aux B17D7ShieldCarryA.b243_167_obstructed hg
  · exact aux B17D7ShieldCarryA.b243_169_obstructed hg
  · exact aux B17D7ShieldCarryA.b243_172_obstructed hg
  · exact aux B17D7ShieldCarryA.b243_178_obstructed hg
  · exact aux B17D7ShieldCarryA.b243_182_obstructed hg
  · exact aux B17D7ShieldCarryA.b243_183_obstructed hg
  · exact aux B17D7ShieldCarryA.b243_185_obstructed hg
  · exact aux B17D7ShieldCarryA.b243_193_obstructed hg
  · exact aux B17D7ShieldCarryA.b243_195_obstructed hg
  · exact aux B17D7ShieldCarryA.b243_200_obstructed hg
  · exact aux B17D7ShieldCarryA.b243_205_obstructed hg
  · exact aux B17D7ShieldCarryA.b243_207_obstructed hg
  · exact aux B17D7ShieldCarryA.b243_210_obstructed hg
  · exact aux B17D7ShieldCarryA.b243_212_obstructed hg
  · exact aux B17D7ShieldCarryA.b243_213_obstructed hg
  · exact aux B17D7ShieldCarryA.b243_223_obstructed hg
  · exact aux B17D7ShieldCarryA.b243_234_obstructed hg
  · exact aux B17D7ShieldCarryA.b243_240_obstructed hg
  · exact aux B17D7ShieldCarryA.b729_2_obstructed hg
  · exact aux B17D7ShieldCarryA.b729_6_obstructed hg
  · exact aux B17D7ShieldCarryA.b729_8_obstructed hg
  · exact aux B17D7ShieldCarryA.b729_17_obstructed hg
  · exact aux B17D7ShieldCarryA.b729_26_obstructed hg
  · exact aux B17D7ShieldCarryA.b729_34_obstructed hg
  · exact aux B17D7ShieldCarryA.b729_50_obstructed hg
  · exact aux B17D7ShieldCarryA.b729_54_obstructed hg
  · exact aux B17D7ShieldCarryA.b729_57_obstructed hg
  · exact aux B17D7ShieldCarryA.b729_61_obstructed hg
  · exact aux B17D7ShieldCarryA.b729_71_obstructed hg
  · exact aux B17D7ShieldCarryA.b729_75_obstructed hg
  · exact aux B17D7ShieldCarryA.b729_79_obstructed hg
  · exact aux B17D7ShieldCarryA.b729_87_obstructed hg
  · exact aux B17D7ShieldCarryB.b729_96_obstructed hg
  · exact aux B17D7ShieldCarryB.b729_110_obstructed hg
  · exact aux B17D7ShieldCarryB.b729_111_obstructed hg
  · exact aux B17D7ShieldCarryB.b729_132_obstructed hg
  · exact aux B17D7ShieldCarryB.b729_135_obstructed hg
  · exact aux B17D7ShieldCarryB.b729_140_obstructed hg
  · exact aux B17D7ShieldCarryB.b729_143_obstructed hg
  · exact aux B17D7ShieldCarryB.b729_151_obstructed hg
  · exact aux B17D7ShieldCarryB.b729_153_obstructed hg
  · exact aux B17D7ShieldCarryB.b729_156_obstructed hg
  · exact aux B17D7ShieldCarryB.b729_163_obstructed hg
  · exact aux B17D7ShieldCarryB.b729_165_obstructed hg
  · exact aux B17D7ShieldCarryB.b729_168_obstructed hg
  · exact aux B17D7ShieldCarryB.b729_174_obstructed hg
  · exact aux B17D7ShieldCarryB.b729_176_obstructed hg
  · exact aux B17D7ShieldCarryB.b729_179_obstructed hg
  · exact aux B17D7ShieldCarryB.b729_188_obstructed hg
  · exact aux B17D7ShieldCarryB.b729_192_obstructed hg
  · exact aux B17D7ShieldCarryB.b729_196_obstructed hg
  · exact aux B17D7ShieldCarryB.b729_216_obstructed hg
  · exact aux B17D7ShieldCarryB.b729_232_obstructed hg
  · exact aux B17D7ShieldCarryB.b729_245_obstructed hg
  · exact aux B17D7ShieldCarryB.b729_249_obstructed hg
  · exact aux B17D7ShieldCarryB.b729_257_obstructed hg
  · exact aux B17D7ShieldCarryB.b729_260_obstructed hg
  · exact aux B17D7ShieldCarryB.b729_261_obstructed hg
  · exact aux B17D7ShieldCarryB.b729_264_obstructed hg
  · exact aux B17D7ShieldCarryB.b729_277_obstructed hg
  · exact aux B17D7ShieldCarryB.b729_293_obstructed hg
  · exact aux B17D7ShieldCarryB.b729_300_obstructed hg
  · exact aux B17D7ShieldCarryB.b729_304_obstructed hg
  · exact aux B17D7ShieldCarryB.b729_313_obstructed hg
  · exact aux B17D7ShieldCarryB.b729_314_obstructed hg
  · exact aux B17D7ShieldCarryB.b729_319_obstructed hg
  · exact aux B17D7ShieldCarryB.b729_322_obstructed hg
  · exact aux B17D7ShieldCarryB.b729_334_obstructed hg
  · exact aux B17D7ShieldCarryB.b729_336_obstructed hg
  · exact aux B17D7ShieldCarryB.b729_339_obstructed hg
  · exact aux B17D7ShieldCarryB.b729_353_obstructed hg
  · exact aux B17D7ShieldCarryB.b729_354_obstructed hg
  · exact aux B17D7ShieldCarryB.b729_357_obstructed hg
  · exact aux B17D7ShieldCarryB.b729_378_obstructed hg
  · exact aux B17D7ShieldCarryB.b729_386_obstructed hg
  · exact aux B17D7ShieldCarryB.b729_394_obstructed hg
  · exact aux B17D7ShieldCarryB.b729_395_obstructed hg
  · exact aux B17D7ShieldCarryB.b729_396_obstructed hg
  · exact aux B17D7ShieldCarryB.b729_402_obstructed hg
  · exact aux B17D7ShieldCarryB.b729_403_obstructed hg
  · exact aux B17D7ShieldCarryB.b729_406_obstructed hg
  · exact aux B17D7ShieldCarryB.b729_411_obstructed hg
  · exact aux B17D7ShieldCarryB.b729_419_obstructed hg
  · exact aux B17D7ShieldCarryB.b729_422_obstructed hg
  · exact aux B17D7ShieldCarryB.b729_434_obstructed hg
  · exact aux B17D7ShieldCarryB.b729_435_obstructed hg
  · exact aux B17D7ShieldCarryB.b729_437_obstructed hg
  · exact aux B17D7ShieldCarryB.b729_439_obstructed hg
  · exact aux B17D7ShieldCarryB.b729_459_obstructed hg
  · exact aux B17D7ShieldCarryB.b729_461_obstructed hg
  · exact aux B17D7ShieldCarryB.b729_475_obstructed hg
  · exact aux B17D7ShieldCarryB.b729_480_obstructed hg
  · exact aux B17D7ShieldCarryB.b729_484_obstructed hg
  · exact aux B17D7ShieldCarryB.b729_488_obstructed hg
  · exact aux B17D7ShieldCarryB.b729_500_obstructed hg
  · exact aux B17D7ShieldCarryB.b729_504_obstructed hg
  · exact aux B17D7ShieldCarryB.b729_507_obstructed hg
  · exact aux B17D7ShieldCarryB.b729_512_obstructed hg
  · exact aux B17D7ShieldCarryB.b729_520_obstructed hg
  · exact aux B17D7ShieldCarryB.b729_535_obstructed hg
  · exact aux B17D7ShieldCarryB.b729_536_obstructed hg
  · exact aux B17D7ShieldCarryB.b729_540_obstructed hg
  · exact aux B17D7ShieldCarryB.b729_543_obstructed hg
  · exact aux B17D7ShieldCarryB.b729_547_obstructed hg
  · exact aux B17D7ShieldCarryB.b729_556_obstructed hg
  · exact aux B17D7ShieldCarryB.b729_557_obstructed hg
  · exact aux B17D7ShieldCarryB.b729_562_obstructed hg
  · exact aux B17D7ShieldCarryB.b729_571_obstructed hg
  · exact aux B17D7ShieldCarryB.b729_577_obstructed hg
  · exact aux B17D7ShieldCarryB.b729_579_obstructed hg
  · exact aux B17D7ShieldCarryB.b729_596_obstructed hg
  · exact aux B17D7ShieldCarryB.b729_597_obstructed hg
  · exact aux B17D7ShieldCarryB.b729_606_obstructed hg
  · exact aux B17D7ShieldCarryB.b729_614_obstructed hg
  · exact aux B17D7ShieldCarryB.b729_615_obstructed hg
  · exact aux B17D7ShieldCarryB.b729_618_obstructed hg
  · exact aux B17D7ShieldCarryB.b729_621_obstructed hg
  · exact aux B17D7ShieldCarryB.b729_624_obstructed hg
  · exact aux B17D7ShieldCarryB.b729_626_obstructed hg
  · exact aux B17D7ShieldCarryB.b729_629_obstructed hg
  · exact aux B17D7ShieldCarryB.b729_637_obstructed hg
  · exact aux B17D7ShieldCarryB.b729_638_obstructed hg
  · exact aux B17D7ShieldCarryB.b729_642_obstructed hg
  · exact aux B17D7ShieldCarryB.b729_649_obstructed hg
  · exact aux B17D7ShieldCarryB.b729_654_obstructed hg
  · exact aux B17D7ShieldCarryB.b729_662_obstructed hg
  · exact aux B17D7ShieldCarryB.b729_663_obstructed hg
  · exact aux B17D7ShieldCarryB.b729_665_obstructed hg
  · exact aux B17D7ShieldCarryB.b729_677_obstructed hg
  · exact aux B17D7ShieldCarryB.b729_678_obstructed hg
  · exact aux B17D7ShieldCarryB.b729_682_obstructed hg
  · exact aux B17D7ShieldCarryB.b729_695_obstructed hg
  · exact aux B17D7ShieldCarryB.b729_718_obstructed hg
  · exact aux B17D7ShieldCarryB.b729_723_obstructed hg
  · exact aux B17D7ShieldCarryB.b729_727_obstructed hg
  · exact aux B17D7ShieldCarryB.b2187_12_obstructed hg
  · exact aux B17D7ShieldCarryB.b2187_18_obstructed hg
  · exact aux B17D7ShieldCarryB.b2187_20_obstructed hg
  · exact aux B17D7ShieldCarryB.b2187_114_obstructed hg
  · exact aux B17D7ShieldCarryB.b2187_129_obstructed hg
  · exact aux B17D7ShieldCarryB.b2187_159_obstructed hg
  · exact aux B17D7ShieldCarryB.b2187_237_obstructed hg
  · exact aux B17D7ShieldCarryB.b2187_247_obstructed hg
  · exact aux B17D7ShieldCarryB.b2187_363_obstructed hg
  · exact aux B17D7ShieldCarryB.b2187_371_obstructed hg
  · exact aux B17D7ShieldCarryB.b2187_375_obstructed hg
  · exact aux B17D7ShieldCarryB.b2187_381_obstructed hg
  · exact aux B17D7ShieldCarryB.b2187_490_obstructed hg
  · exact aux B17D7ShieldCarryB.b2187_503_obstructed hg
  · exact aux B17D7ShieldCarryB.b2187_533_obstructed hg
  · exact aux B17D7ShieldCarryB.b2187_582_obstructed hg
  · exact aux B17D7ShieldCarryB.b2187_651_obstructed hg
  · exact auxHit0 B17D7ShieldCarryB.b2187_674_obstructed hg
  · exact aux B17D7ShieldCarryB.b2187_707_obstructed hg
  · exact aux B17D7ShieldCarryB.b2187_733_obstructed hg
  · exact aux B17D7ShieldCarryB.b2187_747_obstructed hg
  · exact aux B17D7ShieldCarryB.b2187_867_obstructed hg
  · exact aux B17D7ShieldCarryB.b2187_888_obstructed hg
  · exact aux B17D7ShieldCarryB.b2187_966_obstructed hg
  · exact aux B17D7ShieldCarryB.b2187_1019_obstructed hg
  · exact aux B17D7ShieldCarryB.b2187_1101_obstructed hg
  · exact aux B17D7ShieldCarryB.b2187_1104_obstructed hg
  · exact aux B17D7ShieldCarryB.b2187_1152_obstructed hg
  · exact aux B17D7ShieldCarryB.b2187_1193_obstructed hg
  · exact aux B17D7ShieldCarryB.b2187_1219_obstructed hg
  · exact aux B17D7ShieldCarryB.b2187_1235_obstructed hg
  · exact aux B17D7ShieldCarryB.b2187_1262_obstructed hg
  · exact aux B17D7ShieldCarryB.b2187_1311_obstructed hg
  · exact aux B17D7ShieldCarryB.b2187_1403_obstructed hg
  · exact aux B17D7ShieldCarryB.b2187_1431_obstructed hg
  · exact aux B17D7ShieldCarryB.b2187_1436_obstructed hg
  · exact aux B17D7ShieldCarryB.b2187_1473_obstructed hg
  · exact aux B17D7ShieldCarryB.b2187_1507_obstructed hg
  · exact aux B17D7ShieldCarryB.b2187_1514_obstructed hg
  · exact aux B17D7ShieldCarryB.b2187_1528_obstructed hg
  · exact aux B17D7ShieldCarryB.b2187_1549_obstructed hg
  · exact aux B17D7ShieldCarryB.b2187_1557_obstructed hg
  · exact aux B17D7ShieldCarryB.b2187_1587_obstructed hg
  · exact aux B17D7ShieldCarryB.b2187_1596_obstructed hg
  · exact aux B17D7ShieldCarryB.b2187_1638_obstructed hg
  · exact aux B17D7ShieldCarryB.b2187_1721_obstructed hg
  · exact aux B17D7ShieldCarryB.b2187_1748_obstructed hg
  · exact aux B17D7ShieldCarryB.b2187_1750_obstructed hg
  · exact aux B17D7ShieldCarryB.b2187_1821_obstructed hg
  · exact aux B17D7ShieldCarryB.b2187_1829_obstructed hg
  · exact aux B17D7ShieldCarryB.b2187_1833_obstructed hg
  · exact aux B17D7ShieldCarryB.b2187_1839_obstructed hg
  · exact aux B17D7ShieldCarryB.b2187_1948_obstructed hg
  · exact aux B17D7ShieldCarryB.b2187_1961_obstructed hg
  · exact aux B17D7ShieldCarryB.b2187_2019_obstructed hg
  · exact aux B17D7ShieldCarryB.b2187_2040_obstructed hg
  · exact aux B17D7ShieldCarryB.b2187_2058_obstructed hg
  · exact aux B17D7ShieldCarryB.b2187_2109_obstructed hg
  · exact aux B17D7ShieldCarryB.b2187_2132_obstructed hg
  · exact aux B17D7ShieldCarryB.b2187_2160_obstructed hg
  · exact aux B17D7ShieldCarryB.b2187_2165_obstructed hg
  · exact aux B17D7ShieldCarryB.b6561_4_obstructed hg
  · exact aux B17D7ShieldCarryB.b6561_99_obstructed hg
  · exact aux B17D7ShieldCarryB.b6561_258_obstructed hg
  · exact aux B17D7ShieldCarryB.b6561_1021_obstructed hg
  · exact aux B17D7ShieldCarryB.b6561_1047_obstructed hg
  · exact aux B17D7ShieldCarryB.b6561_1271_obstructed hg
  · exact aux B17D7ShieldCarryB.b6561_1534_obstructed hg
  · exact aux B17D7ShieldCarryB.b6561_2018_obstructed hg
  · exact aux B17D7ShieldCarryB.b6561_2263_obstructed hg
  · exact aux B17D7ShieldCarryB.b6561_2445_obstructed hg
  · exact aux B17D7ShieldCarryB.b6561_2747_obstructed hg
  · exact aux B17D7ShieldCarryB.b6561_2936_obstructed hg
  · exact aux B17D7ShieldCarryB.b6561_3174_obstructed hg
  · exact aux B17D7ShieldCarryB.b6561_3234_obstructed hg
  · exact aux B17D7ShieldCarryB.b6561_3297_obstructed hg
  · exact aux B17D7ShieldCarryB.b6561_3663_obstructed hg
  · exact aux B17D7ShieldCarryB.b6561_3944_obstructed hg
  · exact aux B17D7ShieldCarryB.b6561_3987_obstructed hg
  · exact aux B17D7ShieldCarryB.b6561_4378_obstructed hg
  · exact aux B17D7ShieldCarryB.b6561_4450_obstructed hg
  · exact aux B17D7ShieldCarryB.b6561_4805_obstructed hg
  · exact aux B17D7ShieldCarryB.b6561_4935_obstructed hg
  · exact aux B17D7ShieldCarryB.b6561_5283_obstructed hg
  · exact aux B17D7ShieldCarryB.b6561_5395_obstructed hg
  · exact aux B17D7ShieldCarryB.b6561_5484_obstructed hg
  · exact aux B17D7ShieldCarryB.b6561_5850_obstructed hg
  · exact aux B17D7ShieldCarryB.b6561_6131_obstructed hg
  · exact aux B17D7ShieldCarryB.b6561_6374_obstructed hg
  · exact aux B17D7ShieldCarryB.b6561_6392_obstructed hg
  · exact aux B17D7ShieldCarryB.b81_19_obstructed hg
  · exact aux B17D7ShieldCarryB.b81_46_obstructed hg
  · exact aux B17D7ShieldCarryB.b81_73_obstructed hg
  · exact aux B17D7ShieldCarryB.b243_24_obstructed hg
  · exact aux B17D7ShieldCarryB.b243_41_obstructed hg
  · exact aux B17D7ShieldCarryB.b243_65_obstructed hg
  · exact aux B17D7ShieldCarryB.b243_116_obstructed hg
  · exact aux B17D7ShieldCarryB.b243_122_obstructed hg
  · exact aux B17D7ShieldCarryB.b243_146_obstructed hg
  · exact aux B17D7ShieldCarryB.b243_186_obstructed hg
  · exact aux B17D7ShieldCarryB.b243_197_obstructed hg
  · exact auxHit1 B17D7ShieldCarryB.b243_203_obstructed hg
  · exact aux B17D7ShieldCarryB.b243_222_obstructed hg
  · exact aux B17D7ShieldCarryB.b243_227_obstructed hg
  · exact aux B17D7ShieldCarryB.b729_5_obstructed hg
  · exact aux B17D7ShieldCarryB.b729_45_obstructed hg
  · exact aux B17D7ShieldCarryB.b729_59_obstructed hg
  · exact aux B17D7ShieldCarryB.b729_72_obstructed hg
  · exact aux B17D7ShieldCarryB.b729_86_obstructed hg
  · exact aux B17D7ShieldCarryB.b729_92_obstructed hg
  · exact aux B17D7ShieldCarryB.b729_98_obstructed hg
  · exact aux B17D7ShieldCarryB.b729_124_obstructed hg
  · exact aux B17D7ShieldCarryB.b729_155_obstructed hg
  · exact aux B17D7ShieldCarryB.b729_166_obstructed hg
  · exact aux B17D7ShieldCarryB.b729_170_obstructed hg
  · exact aux B17D7ShieldCarryB.b729_173_obstructed hg
  · exact aux B17D7ShieldCarryB.b729_219_obstructed hg
  · exact aux B17D7ShieldCarryB.b729_233_obstructed hg
  · exact aux B17D7ShieldCarryB.b729_248_obstructed hg
  · exact aux B17D7ShieldCarryB.b729_288_obstructed hg
  · exact aux B17D7ShieldCarryB.b729_302_obstructed hg
  · exact aux B17D7ShieldCarryC.b729_315_obstructed hg
  · exact aux B17D7ShieldCarryC.b729_329_obstructed hg
  · exact aux B17D7ShieldCarryC.b729_335_obstructed hg
  · exact aux B17D7ShieldCarryC.b729_341_obstructed hg
  · exact aux B17D7ShieldCarryC.b729_358_obstructed hg
  · exact aux B17D7ShieldCarryC.b729_367_obstructed hg
  · exact aux B17D7ShieldCarryC.b729_398_obstructed hg
  · exact aux B17D7ShieldCarryC.b729_409_obstructed hg
  · exact aux B17D7ShieldCarryC.b729_416_obstructed hg
  · exact aux B17D7ShieldCarryC.b729_462_obstructed hg
  · exact aux B17D7ShieldCarryC.b729_476_obstructed hg
  · exact aux B17D7ShieldCarryC.b729_491_obstructed hg
  · exact aux B17D7ShieldCarryC.b729_531_obstructed hg
  · exact aux B17D7ShieldCarryC.b729_558_obstructed hg
  · exact aux B17D7ShieldCarryC.b729_572_obstructed hg
  · exact aux B17D7ShieldCarryC.b729_578_obstructed hg
  · exact aux B17D7ShieldCarryC.b729_584_obstructed hg
  · exact aux B17D7ShieldCarryC.b729_610_obstructed hg
  · exact aux B17D7ShieldCarryC.b729_641_obstructed hg
  · exact aux B17D7ShieldCarryC.b729_652_obstructed hg
  · exact aux B17D7ShieldCarryC.b729_656_obstructed hg
  · exact aux B17D7ShieldCarryC.b729_659_obstructed hg
  · exact aux B17D7ShieldCarryC.b729_705_obstructed hg
  · exact aux B17D7ShieldCarryC.b729_719_obstructed hg
  · exact aux B17D7ShieldCarryC.b2187_21_obstructed hg
  · exact aux B17D7ShieldCarryC.b2187_317_obstructed hg
  · exact aux B17D7ShieldCarryC.b2187_492_obstructed hg
  · exact aux B17D7ShieldCarryC.b2187_666_obstructed hg
  · exact aux B17D7ShieldCarryC.b2187_724_obstructed hg
  · exact aux B17D7ShieldCarryC.b2187_750_obstructed hg
  · exact aux B17D7ShieldCarryC.b2187_849_obstructed hg
  · exact aux B17D7ShieldCarryC.b2187_889_obstructed hg
  · exact aux B17D7ShieldCarryC.b2187_920_obstructed hg
  · exact aux B17D7ShieldCarryC.b2187_1046_obstructed hg
  · exact aux B17D7ShieldCarryC.b2187_1395_obstructed hg
  · exact aux B17D7ShieldCarryC.b2187_1453_obstructed hg
  · exact aux B17D7ShieldCarryC.b2187_1479_obstructed hg
  · exact aux B17D7ShieldCarryC.b2187_1578_obstructed hg
  · exact aux B17D7ShieldCarryC.b2187_1618_obstructed hg
  · exact aux B17D7ShieldCarryC.b2187_1775_obstructed hg
  · exact aux B17D7ShieldCarryC.b2187_1950_obstructed hg
  · exact aux B17D7ShieldCarryC.b2187_2124_obstructed hg
  · exact aux B17D7ShieldCarryC.b2187_2182_obstructed hg
  · exact aux B17D7ShieldCarryC.b6561_263_obstructed hg
  · exact aux B17D7ShieldCarryC.b6561_290_obstructed hg
  · exact aux B17D7ShieldCarryC.b6561_342_obstructed hg
  · exact aux B17D7ShieldCarryC.b6561_600_obstructed hg
  · exact aux B17D7ShieldCarryC.b6561_843_obstructed hg
  · exact auxHit2 B17D7ShieldCarryC.b6561_858_obstructed hg
  · exact aux B17D7ShieldCarryC.b6561_1100_obstructed hg
  · exact aux B17D7ShieldCarryC.b6561_1617_obstructed hg
  · exact aux B17D7ShieldCarryC.b6561_1959_obstructed hg
  · exact aux B17D7ShieldCarryC.b6561_2367_obstructed hg
  · exact aux B17D7ShieldCarryC.b6561_2450_obstructed hg
  · exact aux B17D7ShieldCarryC.b6561_2477_obstructed hg
  · exact aux B17D7ShieldCarryC.b6561_2529_obstructed hg
  · exact aux B17D7ShieldCarryC.b6561_2787_obstructed hg
  · exact aux B17D7ShieldCarryC.b6561_2889_obstructed hg
  · exact aux B17D7ShieldCarryC.b6561_3045_obstructed hg
  · exact aux B17D7ShieldCarryC.b6561_3287_obstructed hg
  · exact aux B17D7ShieldCarryC.b6561_3665_obstructed hg
  · exact aux B17D7ShieldCarryC.b6561_4637_obstructed hg
  · exact aux B17D7ShieldCarryC.b6561_4664_obstructed hg
  · exact aux B17D7ShieldCarryC.b6561_4974_obstructed hg
  · exact aux B17D7ShieldCarryC.b6561_5076_obstructed hg
  · exact aux B17D7ShieldCarryC.b6561_5217_obstructed hg
  · exact aux B17D7ShieldCarryC.b6561_5232_obstructed hg
  · exact aux B17D7ShieldCarryC.b6561_5474_obstructed hg
  · exact aux B17D7ShieldCarryC.b6561_5852_obstructed hg
  · exact aux B17D7ShieldCarryC.b19683_431_obstructed hg
  · exact aux B17D7ShieldCarryC.b19683_501_obstructed hg
  · exact aux B17D7ShieldCarryC.b19683_560_obstructed hg
  · exact aux B17D7ShieldCarryC.b19683_639_obstructed hg
  · exact aux B17D7ShieldCarryC.b19683_799_obstructed hg
  · exact aux B17D7ShieldCarryC.b19683_1028_obstructed hg
  · exact aux B17D7ShieldCarryC.b19683_1092_obstructed hg
  · exact aux B17D7ShieldCarryC.b19683_1695_obstructed hg
  · exact aux B17D7ShieldCarryC.b19683_2243_obstructed hg
  · exact aux B17D7ShieldCarryC.b19683_2618_obstructed hg
  · exact aux B17D7ShieldCarryC.b19683_2748_obstructed hg
  · exact aux B17D7ShieldCarryC.b19683_3208_obstructed hg
  · exact aux B17D7ShieldCarryC.b19683_3215_obstructed hg
  · exact aux B17D7ShieldCarryC.b19683_3258_obstructed hg
  · exact aux B17D7ShieldCarryC.b19683_3279_obstructed hg
  · exact aux B17D7ShieldCarryC.b19683_3657_obstructed hg
  · exact aux B17D7ShieldCarryC.b19683_3882_obstructed hg
  · exact aux B17D7ShieldCarryC.b19683_3903_obstructed hg
  · exact aux B17D7ShieldCarryC.b19683_4068_obstructed hg
  · exact aux B17D7ShieldCarryC.b19683_4430_obstructed hg
  · exact aux B17D7ShieldCarryC.b19683_4875_obstructed hg
  · exact aux B17D7ShieldCarryC.b19683_5445_obstructed hg
  · exact aux B17D7ShieldCarryC.b19683_5645_obstructed hg
  · exact aux B17D7ShieldCarryC.b19683_5908_obstructed hg
  · exact aux B17D7ShieldCarryC.b19683_6069_obstructed hg
  · exact aux B17D7ShieldCarryC.b19683_6174_obstructed hg
  · exact aux B17D7ShieldCarryC.b19683_6255_obstructed hg
  · exact aux B17D7ShieldCarryC.b19683_6617_obstructed hg
  · exact aux B17D7ShieldCarryC.b19683_6992_obstructed hg
  · exact aux B17D7ShieldCarryC.b19683_7062_obstructed hg
  · exact aux B17D7ShieldCarryC.b19683_7121_obstructed hg
  · exact aux B17D7ShieldCarryC.b19683_7200_obstructed hg
  · exact aux B17D7ShieldCarryC.b19683_7360_obstructed hg
  · exact aux B17D7ShieldCarryC.b19683_7470_obstructed hg
  · exact aux B17D7ShieldCarryC.b19683_7589_obstructed hg
  · exact aux B17D7ShieldCarryC.b19683_7653_obstructed hg
  · exact aux B17D7ShieldCarryC.b19683_8256_obstructed hg
  · exact aux B17D7ShieldCarryC.b19683_8277_obstructed hg
  · exact aux B17D7ShieldCarryC.b19683_8804_obstructed hg
  · exact aux B17D7ShieldCarryC.b19683_9179_obstructed hg
  · exact aux B17D7ShieldCarryC.b19683_9249_obstructed hg
  · exact aux B17D7ShieldCarryC.b19683_9309_obstructed hg
  · exact aux B17D7ShieldCarryC.b19683_9776_obstructed hg
  · exact aux B17D7ShieldCarryC.b19683_9840_obstructed hg
  · exact aux B17D7ShieldCarryC.b19683_10218_obstructed hg
  · exact aux B17D7ShieldCarryC.b19683_10443_obstructed hg
  · exact aux B17D7ShieldCarryC.b19683_10464_obstructed hg
  · exact aux B17D7ShieldCarryC.b19683_10629_obstructed hg
  · exact aux B17D7ShieldCarryC.b19683_10748_obstructed hg
  · exact aux B17D7ShieldCarryC.b19683_10991_obstructed hg
  · exact aux B17D7ShieldCarryC.b19683_11436_obstructed hg
  · exact aux B17D7ShieldCarryC.b19683_12006_obstructed hg
  · exact aux B17D7ShieldCarryC.b19683_12206_obstructed hg
  · exact aux B17D7ShieldCarryC.b19683_12469_obstructed hg
  · exact aux B17D7ShieldCarryC.b19683_12630_obstructed hg
  · exact aux B17D7ShieldCarryC.b19683_12735_obstructed hg
  · exact aux B17D7ShieldCarryC.b19683_12816_obstructed hg
  · exact aux B17D7ShieldCarryC.b19683_13178_obstructed hg
  · exact aux B17D7ShieldCarryC.b19683_13553_obstructed hg
  · exact aux B17D7ShieldCarryC.b19683_13623_obstructed hg
  · exact aux B17D7ShieldCarryC.b19683_13682_obstructed hg
  · exact aux B17D7ShieldCarryC.b19683_13921_obstructed hg
  · exact aux B17D7ShieldCarryC.b19683_14150_obstructed hg
  · exact aux B17D7ShieldCarryC.b19683_14214_obstructed hg
  · exact aux B17D7ShieldCarryC.b19683_14817_obstructed hg
  · exact aux B17D7ShieldCarryC.b19683_15365_obstructed hg
  · exact aux B17D7ShieldCarryC.b19683_15608_obstructed hg
  · exact aux B17D7ShieldCarryC.b19683_15740_obstructed hg
  · exact aux B17D7ShieldCarryC.b19683_15810_obstructed hg
  · exact aux B17D7ShieldCarryC.b19683_15870_obstructed hg
  · exact aux B17D7ShieldCarryC.b19683_16337_obstructed hg
  · exact aux B17D7ShieldCarryC.b19683_16380_obstructed hg
  · exact aux B17D7ShieldCarryC.b19683_16401_obstructed hg
  · exact aux B17D7ShieldCarryC.b19683_16779_obstructed hg
  · exact aux B17D7ShieldCarryC.b19683_17004_obstructed hg
  · exact aux B17D7ShieldCarryC.b19683_17190_obstructed hg
  · exact aux B17D7ShieldCarryC.b19683_17552_obstructed hg
  · exact aux B17D7ShieldCarryC.b19683_17795_obstructed hg
  · exact aux B17D7ShieldCarryC.b19683_17997_obstructed hg
  · exact aux B17D7ShieldCarryC.b19683_18567_obstructed hg
  · exact aux B17D7ShieldCarryC.b19683_18767_obstructed hg
  · exact aux B17D7ShieldCarryC.b19683_19030_obstructed hg
  · exact aux B17D7ShieldCarryC.b19683_19191_obstructed hg
  · exact aux B17D7ShieldCarryC.b19683_19212_obstructed hg
  · exact aux B17D7ShieldCarryC.b19683_19296_obstructed hg
  · exact aux B17D7ShieldCarryC.b19683_19377_obstructed hg
  · exact aux B17D7ShieldCarryC.b729_35_obstructed hg
  · exact aux B17D7ShieldCarryC.b729_60_obstructed hg
  · exact aux B17D7ShieldCarryC.b729_105_obstructed hg
  · exact aux B17D7ShieldCarryC.b729_141_obstructed hg
  · exact aux B17D7ShieldCarryC.b729_278_obstructed hg
  · exact aux B17D7ShieldCarryC.b729_303_obstructed hg
  · exact aux B17D7ShieldCarryC.b729_348_obstructed hg
  · exact aux B17D7ShieldCarryC.b729_384_obstructed hg
  · exact aux B17D7ShieldCarryC.b729_521_obstructed hg
  · exact aux B17D7ShieldCarryC.b729_546_obstructed hg
  · exact aux B17D7ShieldCarryC.b729_591_obstructed hg
  · exact aux B17D7ShieldCarryC.b729_627_obstructed hg
  · exact aux B17D7ShieldCarryC.b2187_115_obstructed hg
  · exact aux B17D7ShieldCarryC.b2187_545_obstructed hg
  · exact aux B17D7ShieldCarryC.b2187_601_obstructed hg
  · exact aux B17D7ShieldCarryC.b2187_844_obstructed hg
  · exact aux B17D7ShieldCarryC.b2187_1142_obstructed hg
  · exact aux B17D7ShieldCarryC.b2187_1274_obstructed hg
  · exact aux B17D7ShieldCarryC.b2187_1330_obstructed hg
  · exact aux B17D7ShieldCarryC.b2187_1573_obstructed hg
  · exact aux B17D7ShieldCarryC.b2187_2059_obstructed hg
  · exact aux B17D7ShieldCarryC.b6561_160_obstructed hg
  · exact aux B17D7ShieldCarryC.b6561_191_obstructed hg
  · exact aux B17D7ShieldCarryC.b6561_1649_obstructed hg
  · exact aux B17D7ShieldCarryC.b6561_2307_obstructed hg
  · exact aux B17D7ShieldCarryC.b6561_2378_obstructed hg
  · exact aux B17D7ShieldCarryC.b6561_3408_obstructed hg
  · exact aux B17D7ShieldCarryC.b6561_3836_obstructed hg
  · exact aux B17D7ShieldCarryC.b6561_4494_obstructed hg
  · exact aux B17D7ShieldCarryC.b6561_4534_obstructed hg
  · exact aux B17D7ShieldCarryC.b6561_4565_obstructed hg
  · exact aux B17D7ShieldCarryC.b6561_5595_obstructed hg
  · exact aux B17D7ShieldCarryC.b6561_6023_obstructed hg
  · exact aux B17D7ShieldCarryC.b19683_180_obstructed hg
  · exact aux B17D7ShieldCarryC.b19683_702_obstructed hg
  · exact aux B17D7ShieldCarryC.b19683_992_obstructed hg
  · exact aux B17D7ShieldCarryC.b19683_1478_obstructed hg
  · exact aux B17D7ShieldCarryC.b19683_3030_obstructed hg
  · exact aux B17D7ShieldCarryC.b19683_3804_obstructed hg
  · exact aux B17D7ShieldCarryC.b19683_4146_obstructed hg
  · exact aux B17D7ShieldCarryC.b19683_4554_obstructed hg
  · exact aux B17D7ShieldCarryC.b19683_4716_obstructed hg
  · exact aux B17D7ShieldCarryC.b19683_5991_obstructed hg
  · exact aux B17D7ShieldCarryC.b19683_6333_obstructed hg
  · exact aux B17D7ShieldCarryC.b19683_6741_obstructed hg
  · exact aux B17D7ShieldCarryC.b19683_7263_obstructed hg
  · exact aux B17D7ShieldCarryC.b19683_7553_obstructed hg
  · exact aux B17D7ShieldCarryC.b19683_8039_obstructed hg
  · exact aux B17D7ShieldCarryC.b19683_9591_obstructed hg
  · exact aux B17D7ShieldCarryC.b19683_10365_obstructed hg
  · exact aux B17D7ShieldCarryC.b19683_10707_obstructed hg
  · exact aux B17D7ShieldCarryC.b19683_11115_obstructed hg
  · exact aux B17D7ShieldCarryC.b19683_11277_obstructed hg
  · exact aux B17D7ShieldCarryC.b19683_12552_obstructed hg
  · exact auxHit3 B17D7ShieldCarryC.b19683_12894_obstructed hg
  · exact aux B17D7ShieldCarryC.b19683_13302_obstructed hg
  · exact aux B17D7ShieldCarryC.b19683_13824_obstructed hg
  · exact aux B17D7ShieldCarryC.b19683_14114_obstructed hg
  · exact aux B17D7ShieldCarryC.b19683_16152_obstructed hg
  · exact aux B17D7ShieldCarryC.b19683_16301_obstructed hg
  · exact aux B17D7ShieldCarryC.b19683_16926_obstructed hg
  · exact aux B17D7ShieldCarryC.b19683_17268_obstructed hg
  · exact aux B17D7ShieldCarryC.b19683_17676_obstructed hg
  · exact aux B17D7ShieldCarryC.b19683_17838_obstructed hg
  · exact aux B17D7ShieldCarryC.b19683_18488_obstructed hg
  · exact aux B17D7ShieldCarryC.b19683_19113_obstructed hg
  · exact aux B17D7ShieldCarryD.b19683_19455_obstructed hg
  · exact aux B17D7ShieldCarryD.b59049_56_obstructed hg
  · exact aux B17D7ShieldCarryD.b59049_909_obstructed hg
  · exact aux B17D7ShieldCarryD.b59049_1716_obstructed hg
  · exact aux B17D7ShieldCarryD.b59049_2000_obstructed hg
  · exact aux B17D7ShieldCarryD.b59049_2486_obstructed hg
  · exact aux B17D7ShieldCarryD.b59049_2688_obstructed hg
  · exact aux B17D7ShieldCarryD.b59049_4187_obstructed hg
  · exact aux B17D7ShieldCarryD.b59049_4673_obstructed hg
  · exact aux B17D7ShieldCarryD.b59049_6090_obstructed hg
  · exact aux B17D7ShieldCarryD.b59049_8561_obstructed hg
  · exact aux B17D7ShieldCarryD.b59049_9047_obstructed hg
  · exact aux B17D7ShieldCarryD.b59049_9769_obstructed hg
  · exact aux B17D7ShieldCarryD.b59049_9819_obstructed hg
  · exact aux B17D7ShieldCarryD.b59049_11234_obstructed hg
  · exact aux B17D7ShieldCarryD.b59049_12651_obstructed hg
  · exact aux B17D7ShieldCarryD.b59049_13761_obstructed hg
  · exact aux B17D7ShieldCarryD.b59049_14031_obstructed hg
  · exact aux B17D7ShieldCarryD.b59049_14838_obstructed hg
  · exact aux B17D7ShieldCarryD.b59049_15122_obstructed hg
  · exact aux B17D7ShieldCarryD.b59049_16330_obstructed hg
  · exact aux B17D7ShieldCarryD.b59049_17025_obstructed hg
  · exact aux B17D7ShieldCarryD.b59049_17309_obstructed hg
  · exact aux B17D7ShieldCarryD.b59049_19739_obstructed hg
  · exact aux B17D7ShieldCarryD.b59049_20592_obstructed hg
  · exact aux B17D7ShieldCarryD.b59049_21399_obstructed hg
  · exact aux B17D7ShieldCarryD.b59049_21683_obstructed hg
  · exact aux B17D7ShieldCarryD.b59049_22169_obstructed hg
  · exact aux B17D7ShieldCarryD.b59049_22371_obstructed hg
  · exact aux B17D7ShieldCarryD.b59049_23870_obstructed hg
  · exact aux B17D7ShieldCarryD.b59049_24356_obstructed hg
  · exact aux B17D7ShieldCarryD.b59049_25773_obstructed hg
  · exact aux B17D7ShieldCarryD.b59049_28244_obstructed hg
  · exact aux B17D7ShieldCarryD.b59049_28730_obstructed hg
  · exact aux B17D7ShieldCarryD.b59049_29452_obstructed hg
  · exact aux B17D7ShieldCarryD.b59049_29502_obstructed hg
  · exact aux B17D7ShieldCarryD.b59049_30917_obstructed hg
  · exact aux B17D7ShieldCarryD.b59049_32334_obstructed hg
  · exact aux B17D7ShieldCarryD.b59049_33444_obstructed hg
  · exact aux B17D7ShieldCarryD.b59049_33714_obstructed hg
  · exact aux B17D7ShieldCarryD.b59049_34521_obstructed hg
  · exact aux B17D7ShieldCarryD.b59049_34805_obstructed hg
  · exact aux B17D7ShieldCarryD.b59049_36013_obstructed hg
  · exact aux B17D7ShieldCarryD.b59049_36708_obstructed hg
  · exact aux B17D7ShieldCarryD.b59049_36992_obstructed hg
  · exact aux B17D7ShieldCarryD.b59049_39422_obstructed hg
  · exact aux B17D7ShieldCarryD.b59049_40275_obstructed hg
  · exact aux B17D7ShieldCarryD.b59049_41082_obstructed hg
  · exact aux B17D7ShieldCarryD.b59049_41366_obstructed hg
  · exact aux B17D7ShieldCarryD.b59049_41852_obstructed hg
  · exact aux B17D7ShieldCarryD.b59049_42054_obstructed hg
  · exact aux B17D7ShieldCarryD.b59049_43553_obstructed hg
  · exact aux B17D7ShieldCarryD.b59049_44039_obstructed hg
  · exact aux B17D7ShieldCarryD.b59049_45456_obstructed hg
  · exact aux B17D7ShieldCarryD.b59049_47927_obstructed hg
  · exact aux B17D7ShieldCarryD.b59049_48413_obstructed hg
  · exact aux B17D7ShieldCarryD.b59049_49135_obstructed hg
  · exact aux B17D7ShieldCarryD.b59049_49185_obstructed hg
  · exact aux B17D7ShieldCarryD.b59049_50600_obstructed hg
  · exact aux B17D7ShieldCarryD.b59049_52017_obstructed hg
  · exact aux B17D7ShieldCarryD.b59049_53127_obstructed hg
  · exact aux B17D7ShieldCarryD.b59049_53397_obstructed hg
  · exact aux B17D7ShieldCarryD.b59049_54204_obstructed hg
  · exact aux B17D7ShieldCarryD.b59049_54488_obstructed hg
  · exact aux B17D7ShieldCarryD.b59049_55696_obstructed hg
  · exact aux B17D7ShieldCarryD.b59049_56391_obstructed hg
  · exact aux B17D7ShieldCarryD.b59049_56675_obstructed hg
  · exact aux B17D7ShieldCarryD.b6561_2003_obstructed hg
  · exact aux B17D7ShieldCarryD.b6561_2600_obstructed hg
  · exact aux B17D7ShieldCarryD.b6561_4058_obstructed hg
  · exact aux B17D7ShieldCarryD.b6561_4787_obstructed hg
  · exact aux B17D7ShieldCarryD.b6561_6245_obstructed hg
  · exact aux B17D7ShieldCarryD.b6561_6377_obstructed hg
  · exact aux B17D7ShieldCarryD.b19683_120_obstructed hg
  · exact aux B17D7ShieldCarryD.b19683_1221_obstructed hg
  · exact aux B17D7ShieldCarryD.b19683_2347_obstructed hg
  · exact aux B17D7ShieldCarryD.b19683_6681_obstructed hg
  · exact aux B17D7ShieldCarryD.b19683_7782_obstructed hg
  · exact aux B17D7ShieldCarryD.b19683_8908_obstructed hg
  · exact aux B17D7ShieldCarryD.b19683_13242_obstructed hg
  · exact aux B17D7ShieldCarryD.b19683_14343_obstructed hg
  · exact aux B17D7ShieldCarryD.b19683_15469_obstructed hg
  · exact aux B17D7ShieldCarryD.b59049_3179_obstructed hg
  · exact aux B17D7ShieldCarryD.b59049_5366_obstructed hg
  · exact aux B17D7ShieldCarryD.b59049_9740_obstructed hg
  · exact aux B17D7ShieldCarryD.b59049_11927_obstructed hg
  · exact aux B17D7ShieldCarryD.b59049_14600_obstructed hg
  · exact aux B17D7ShieldCarryD.b59049_22862_obstructed hg
  · exact aux B17D7ShieldCarryD.b59049_25049_obstructed hg
  · exact aux B17D7ShieldCarryD.b59049_29423_obstructed hg
  · exact aux B17D7ShieldCarryD.b59049_31610_obstructed hg
  · exact aux B17D7ShieldCarryD.b59049_34283_obstructed hg
  · exact aux B17D7ShieldCarryD.b59049_42545_obstructed hg
  · exact aux B17D7ShieldCarryD.b59049_44732_obstructed hg
  · exact aux B17D7ShieldCarryD.b59049_49106_obstructed hg
  · exact aux B17D7ShieldCarryD.b59049_51293_obstructed hg
  · exact aux B17D7ShieldCarryD.b59049_53966_obstructed hg
  · exact aux B17D7ShieldCarryD.b19683_413_obstructed hg
  · exact aux B17D7ShieldCarryD.b19683_10751_obstructed hg
  · exact aux B17D7ShieldCarryD.b19683_14993_obstructed hg
  · exact aux B17D7ShieldCarryD.b59049_1871_obstructed hg
  · exact aux B17D7ShieldCarryD.b59049_4190_obstructed hg
  · exact aux B17D7ShieldCarryD.b59049_6974_obstructed hg
  · exact aux B17D7ShieldCarryD.b59049_8432_obstructed hg
  · exact aux B17D7ShieldCarryD.b59049_13535_obstructed hg
  · exact aux B17D7ShieldCarryD.b59049_17312_obstructed hg
  · exact aux B17D7ShieldCarryD.b59049_21554_obstructed hg
  · exact aux B17D7ShieldCarryD.b59049_23873_obstructed hg
  · exact aux B17D7ShieldCarryD.b59049_26657_obstructed hg
  · exact aux B17D7ShieldCarryD.b59049_28115_obstructed hg
  · exact aux B17D7ShieldCarryD.b59049_33218_obstructed hg
  · exact aux B17D7ShieldCarryD.b59049_36995_obstructed hg
  · exact aux B17D7ShieldCarryD.b59049_41237_obstructed hg
  · exact aux B17D7ShieldCarryD.b59049_43556_obstructed hg
  · exact aux B17D7ShieldCarryD.b59049_46340_obstructed hg
  · exact aux B17D7ShieldCarryD.b59049_47798_obstructed hg
  · exact aux B17D7ShieldCarryD.b59049_56678_obstructed hg
  · exact aux B17D7ShieldCarryD.b59049_52901_obstructed hg
  · exact aux B17D7ShieldCarryD.book0_obstructed hg
  · exact aux B17D7ShieldCarryD.book1_obstructed hg
  · exact aux B17D7ShieldCarryD.book2_obstructed hg
  · exact aux B17D7ShieldCarryD.book3_obstructed hg
  · exact aux B17D7ShieldCarryD.book4_obstructed hg
  · exact aux B17D7ShieldCarryD.book5_obstructed hg
  · exact aux B17D7ShieldCarryD.book6_obstructed hg
  · exact aux B17D7ShieldCarryD.book7_obstructed hg
  · exact aux B17D7ShieldCarryD.book8_obstructed hg
  · exact aux B17D7ShieldCarryD.book9_obstructed hg
  · exact aux B17D7ShieldCarryD.book10_obstructed hg
  · exact aux B17D7ShieldCarryD.book11_obstructed hg
  · exact aux B17D7ShieldCarryD.book12_obstructed hg
  · exact aux B17D7ShieldCarryD.book13_obstructed hg
  · exact aux B17D7ShieldCarryD.book14_obstructed hg
  · exact aux B17D7ShieldCarryD.book15_obstructed hg
  · exact aux B17D7ShieldCarryD.book16_obstructed hg
  · exact aux B17D7ShieldCarryD.book17_obstructed hg
  · exact aux B17D7ShieldCarryD.book18_obstructed hg
  · exact aux B17D7ShieldCarryD.book19_obstructed hg
  · exact aux B17D7ShieldCarryD.book20_obstructed hg
  · exact aux B17D7ShieldCarryD.book21_obstructed hg
  · exact aux B17D7ShieldCarryD.book22_obstructed hg
  · exact aux B17D7ShieldCarryD.book23_obstructed hg
  · exact aux B17D7ShieldCarryD.book24_obstructed hg
  · exact aux B17D7ShieldCarryD.book25_obstructed hg
  · exact aux B17D7ShieldCarryD.book26_obstructed hg
  · exact aux B17D7ShieldCarryD.book27_obstructed hg
  · exact aux B17D7ShieldCarryD.book28_obstructed hg
  · exact aux B17D7ShieldCarryD.book29_obstructed hg
  · exact aux B17D7ShieldCarryD.book30_obstructed hg
  · exact aux B17D7ShieldCarryD.book31_obstructed hg
  · exact aux B17D7ShieldCarryD.book32_obstructed hg
  · exact aux B17D7ShieldCarryD.book33_obstructed hg
  · exact aux B17D7ShieldCarryD.book34_obstructed hg
  · exact aux B17D7ShieldCarryD.book35_obstructed hg
  · exact aux B17D7ShieldCarryD.book36_obstructed hg
  · exact aux B17D7ShieldCarryD.book37_obstructed hg
  · exact aux B17D7ShieldCarryD.book38_obstructed hg
  · exact aux B17D7ShieldCarryD.book39_obstructed hg
  · exact aux B17D7ShieldCarryD.book40_obstructed hg
  · exact aux B17D7ShieldCarryD.book41_obstructed hg
  · exact aux B17D7ShieldCarryD.book42_obstructed hg
  · exact aux B17D7ShieldCarryD.book43_obstructed hg
  · exact aux B17D7ShieldCarryD.book44_obstructed hg
  · exact aux B17D7ShieldCarryD.book45_obstructed hg
  · exact aux B17D7ShieldCarryD.book46_obstructed hg
  · exact aux B17D7ShieldCarryD.book47_obstructed hg
  · exact aux B17D7ShieldCarryD.book48_obstructed hg
  · exact aux B17D7ShieldCarryD.book49_obstructed hg
  · exact aux B17D7ShieldCarryD.book50_obstructed hg
  · exact aux B17D7ShieldCarryD.book51_obstructed hg
  · exact aux B17D7ShieldCarryD.book52_obstructed hg
  · exact aux B17D7ShieldCarryD.book53_obstructed hg
  · exact aux B17D7ShieldCarryD.book54_obstructed hg
  · exact aux B17D7ShieldCarryD.book55_obstructed hg
  · exact aux B17D7ShieldCarryD.book56_obstructed hg
  · exact aux B17D7ShieldCarryD.book57_obstructed hg
  · exact aux B17D7ShieldCarryD.book58_obstructed hg
  · exact aux B17D7ShieldCarryD.book59_obstructed hg
  · exact aux B17D7ShieldCarryD.book60_obstructed hg
  · exact aux B17D7ShieldCarryD.book61_obstructed hg
  · exact aux B17D7ShieldCarryD.book62_obstructed hg
  · exact aux B17D7ShieldCarryD.book63_obstructed hg
  · exact aux B17D7ShieldCarryD.book64_obstructed hg
  · exact aux B17D7ShieldCarryD.book65_obstructed hg
  · exact aux B17D7ShieldCarryD.book66_obstructed hg
  · exact aux B17D7ShieldCarryD.book67_obstructed hg
  · exact aux B17D7ShieldCarryD.book68_obstructed hg
  · exact aux B17D7ShieldCarryD.book69_obstructed hg
  · exact aux B17D7ShieldCarryD.book70_obstructed hg
  · exact aux B17D7ShieldCarryD.book71_obstructed hg
  · exact aux B17D7ShieldCarryD.book72_obstructed hg
  · exact aux B17D7ShieldCarryD.book73_obstructed hg
  · exact aux B17D7ShieldCarryD.book74_obstructed hg
  · exact aux B17D7ShieldCarryD.book75_obstructed hg
  · exact aux B17D7ShieldCarryD.book76_obstructed hg
  · exact aux B17D7ShieldCarryD.book77_obstructed hg
  · exact aux B17D7ShieldCarryD.book78_obstructed hg
  · exact aux B17D7ShieldCarryD.book79_obstructed hg
  · exact aux B17D7ShieldCarryD.book80_obstructed hg

set_option maxHeartbeats 1000000 in
theorem registered_gate_obstructed {f : ThreeHeightSixGateCertificates.Form}
    {rs : List Row314FootInterior.Receipt} (h : Registered f rs)
    {r : Row314FootInterior.Receipt} (hr : r ∈ rs) :
    obstructed 1750172050 5435817984 r.gate.form.constant r.gate.form.slope ∧
    obstructed 777854098 2415919104 r.gate.form.constant r.gate.form.slope := by
  cases h
  · exact auxR B17D7ShieldTransition.b4608_1202_obstructed hr
  · exact auxR B17D7ShieldTransition.b4608_2738_obstructed hr
  · exact auxR B17D7ShieldTransition.b13824_178_obstructed hr
  · exact auxR B17D7ShieldTransition.b13824_10930_obstructed hr
  · exact auxR B17D7ShieldTransition.b13824_12466_obstructed hr
  · exact auxR B17D7ShieldTransition.b13824_11442_obstructed hr
  · exact auxR B17D7ShieldTransition.b13824_12978_obstructed hr
  · exact auxR B17D7ShieldTransition.b13824_4274_obstructed hr
  · exact auxR B17D7ShieldTransition.b13824_8882_obstructed hr
  · exact auxR B17D7ShieldTransition.b41472_18610_obstructed hr
  · exact auxR B17D7ShieldTransition.b41472_9394_obstructed hr
  · exact auxR B17D7ShieldTransition.b41472_23218_obstructed hr
  · exact auxR B17D7ShieldTransition.b41472_37042_obstructed hr
  · exact auxR B17D7ShieldTransition.b41472_1714_obstructed hr
  · exact auxR B17D7ShieldTransition.b41472_15538_obstructed hr
  · exact auxR B17D7ShieldTransition.b41472_17074_obstructed hr
  · exact auxR B17D7ShieldTransition.b41472_7858_obstructed hr
  · exact auxR B17D7ShieldTransition.b41472_21682_obstructed hr
  · exact auxR B17D7ShieldTransition.b41472_35506_obstructed hr
  · exact auxR B17D7ShieldTransition.b41472_28338_obstructed hr
  · exact auxR B17D7ShieldTransition.b41472_16050_obstructed hr
  · exact auxR B17D7ShieldTransition.b41472_29874_obstructed hr
  · exact auxR B17D7ShieldTransition.b41472_6834_obstructed hr
  · exact auxR B17D7ShieldTransition.b41472_3762_obstructed hr
  · exact auxR B17D7ShieldTransition.b41472_17586_obstructed hr
  · exact auxR B17D7ShieldTransition.b41472_22194_obstructed hr
  · exact auxR B17D7ShieldTransition.b41472_13490_obstructed hr
  · exact auxR B17D7ShieldTransition.b41472_41138_obstructed hr
  · exact auxR B17D7ShieldTransition.b124416_46258_obstructed hr
  · exact auxR B17D7ShieldTransition.b124416_73906_obstructed hr
  · exact auxR B17D7ShieldTransition.b124416_115378_obstructed hr
  · exact auxR B17D7ShieldTransition.b124416_6322_obstructed hr
  · exact auxR B17D7ShieldTransition.b124416_89266_obstructed hr
  · exact auxR B17D7ShieldTransition.b124416_20146_obstructed hr
  · exact auxR B17D7ShieldTransition.b124416_103090_obstructed hr
  · exact auxR B17D7ShieldTransition.b124416_33970_obstructed hr
  · exact auxR B17D7ShieldTransition.b124416_44722_obstructed hr
  · exact auxR B17D7ShieldTransition.b124416_86194_obstructed hr
  · exact auxR B17D7ShieldTransition.b124416_113842_obstructed hr
  · exact auxR B17D7ShieldTransition.b124416_42162_obstructed hr
  · exact auxR B17D7ShieldTransition.b124416_60594_obstructed hr
  · exact auxR B17D7ShieldTransition.b124416_32946_obstructed hr
  · exact auxR B17D7ShieldTransition.b124416_9906_obstructed hr
  · exact auxR B17D7ShieldTransition.b124416_51378_obstructed hr
  · exact auxR B17D7ShieldTransition.b124416_23730_obstructed hr
  · exact auxR B17D7ShieldTransition.b124416_65202_obstructed hr
  · exact auxR B17D7ShieldTransition.b124416_106674_obstructed hr
  · exact auxR B17D7ShieldTransition.b124416_37554_obstructed hr
  · exact auxR B17D7ShieldTransition.b124416_79026_obstructed hr
  · exact auxR B17D7ShieldTransition.b124416_20658_obstructed hr
  · exact auxR B17D7ShieldTransition.b124416_103602_obstructed hr
  · exact auxR B17D7ShieldTransition.b124416_75954_obstructed hr
  · exact auxR B17D7ShieldTransition.b124416_31410_obstructed hr
  · exact auxR B17D7ShieldTransition.b124416_114354_obstructed hr
  · exact auxR B17D7ShieldTransition.b124416_8370_obstructed hr
  · exact auxR B17D7ShieldTransition.b124416_49842_obstructed hr
  · exact auxR B17D7ShieldTransition.b124416_77490_obstructed hr
  · exact auxR B17D7ShieldTransition.b124416_27314_obstructed hr
  · exact auxR B17D7ShieldTransition.b41472_100_obstructed hr
  · exact auxR B17D7ShieldTransition.b41472_9316_obstructed hr
  · exact auxR B17D7ShieldTransition.b41472_23140_obstructed hr
  · exact auxR B17D7ShieldTransition.b41472_2404_obstructed hr
  · exact auxR B17D7ShieldTransition.b41472_30052_obstructed hr
  · exact auxR B17D7ShieldTransition.b41472_34660_obstructed hr
  · exact auxR B17D7ShieldTransition.b41472_19684_obstructed hr
  · exact auxR B17D7ShieldTransition.b41472_33508_obstructed hr
  · exact auxR B17D7ShieldTransition.b41472_10468_obstructed hr
  · exact auxR B17D7ShieldTransition.b41472_31204_obstructed hr
  · exact auxR B17D7ShieldTransition.b41472_12772_obstructed hr
  · exact auxR B17D7ShieldTransition.b41472_26596_obstructed hr
  · exact auxR B17D7ShieldTransition.b41472_40420_obstructed hr

/- Meeting a hit gate forces the named w-class. -/
set_option maxHeartbeats 2000000 in
theorem hit_b2187_674_w_mod {w t : ℕ}
    (h : d7Form w = 21625767442 + 16529940864 * t) :
    w % 14348907 = 10045835 := by
  unfold d7Form at h; omega

set_option maxHeartbeats 2000000 in
theorem hit_b243_203_w_mod {w t : ℕ}
    (h : d7Form w = 15176431954 + 8264970432 * t) :
    w % 14348907 = 2157451 := by
  unfold d7Form at h; omega

set_option maxHeartbeats 2000000 in
theorem hit_b6561_858_w_mod {w t : ℕ}
    (h : d7Form w = 6230707858 + 5509980288 * t) :
    w % 4782969 = 1222082 := by
  unfold d7Form at h; omega

set_option maxHeartbeats 2000000 in
theorem hit_b19683_12894_w_mod {w t : ℕ}
    (h : d7Form w = 492454744210 + 297538935552 * t) :
    w % 129140163 = 64251553 := by
  unfold d7Form at h; omega

end CollatzConjecture.B17D7ShieldAssembly
