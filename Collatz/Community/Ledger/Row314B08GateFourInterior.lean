import Collatz.Community.Ledger.Axis36ReturnPrice
import Collatz.Community.Ledger.Row314CriticalOriginal
import Collatz.Community.Ledger.Row314BatchFloorDoubling

namespace CollatzConjecture.Row314B08GateFourInterior
open Axis36OddGate (Agree B N Helpers)
open Axis36ReturnPrice (buyer Matching)
open Axis36ShortReturn (Unmarked)
open Row314CommonRank (Below)
open Row314CriticalOriginal (old L)
open Row314CostedPointed (K)
open Row314TwoFamilyIndependentFootprints (CheapSix Shield)
open ThreeHeightSixGateCertificates (Gate value)
open Row314BatchRetainedShield (stock)
open private stock_floor from Collatz.Community.Ledger.Row314BatchFloorDoubling
open private Discounted from Collatz.Community.Ledger.Row314CrossedFloorBatchCriterion
set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 3000000
set_option exponentiation.threshold 2048

/-- The entire primitive-graph obligation is supplied by the original graph producer. -/
def BuyerExclusion : Prop := ∀ w : ℕ, Unmarked (B w)

def caller (w : ℕ) : ℕ := 5760946 + 3359232*w

private theorem in_book (i : Fin 7) : i.val < Row314FootRank.b729_521.length :=
  i.isLt.trans_le (by decide +kernel)

private def gateAt (i : Fin 7) : Gate := Row314FootRank.b729_521[i.val]'(in_book i)
private def line (i : Fin 7) (w : ℕ) : ℕ := value (gateAt i).form w

/-- Every original helper with the indicated unit phase gets its own Shield from the
    same original caller at the same index. The caller may use any authentic CheapSix. -/
private theorem gate_shield (i : Fin 7) (w : ℕ) (phase : line i w % 576 = 82)
    (live : CheapSix (caller w)) : Shield (line i w) := by
  have mem : gateAt i ∈ Row314FootRank.b729_521 := List.getElem_mem (in_book i)
  apply Row314CarrySixShield.Shield.seed
  · apply Row314RebookedFootprints.Shield.seed
    apply Or.inl
    refine ⟨phase, Row314FootRank.b729_521, .of729_521, by decide +kernel, gateAt i, mem, ?_⟩
    simp [line, value, Nat.add_mod]
  · refine Or.inr ⟨caller w, live, ?_⟩
    exact ⟨⟨5760946,3359232⟩, Row314FootRank.b729_521, .b729_521, gateAt i, mem, w, rfl, rfl⟩

theorem live32 (j : ℕ) : CheapSix (caller (3+32*j)) := by
  apply Or.inl
  refine ⟨by unfold caller; omega, Row314IndependentOwnOne.replace729_713,
    .breplace729_713, Row314IndependentOwnOne.replace729_713[0]'(by decide +kernel),
    List.getElem_mem (by decide +kernel), 2+27*j, ?_⟩
  change 5760946+3359232*(3+32*j) = 7876018+3981312*(2+27*j)
  omega

theorem live35 (v : ℕ) : CheapSix (caller (35+64*v)) := by
  rw [show 35+64*v = 3+32*(1+2*v) by omega]
  exact live32 _

theorem buyer_price (w : ℕ) (live : CheapSix (caller w)) (unmarked : Unmarked (B w)) :
    old (B w) = L * B w := by
  have phase : B w % 576 = 82 := by unfold B; omega
  exact Row314CriticalOriginal.at_shield phase (gate_shield 4 w phase live) unmarked

theorem exact_price32 (excluded : BuyerExclusion) (j : ℕ) :
    Row314CrossedFloorBatchCriterion.weight (B (3+32*j)) = K * 2^30 * B (3+32*j) :=
  buyer_price _ (live32 j) (excluded _)

theorem helpers_of_caller {P : ℕ → Prop} {w : ℕ} (live : CheapSix (caller w))
    (unmarked : Unmarked (B w)) (below : Below old P (B w)) : Helpers P w := by
  have buy (i : Fin 7) (phase : line i w % 576 = 82) (small : line i w < B w) :
      Agree P (line i w) := by
    apply below (line i w) (by omega) (by omega)
    exact Axis36ShortReturn.cheaper phase (by unfold B; omega) (gate_shield i w phase live) unmarked small
  constructor
  · exact buy 3 (by change (8848812754+5159780352*w)%576=82; omega)
      (by change 8848812754+5159780352*w < 223732944658+130459631616*w; omega)
  · exact buy 5 (by change (6991654546+4076863488*w)%576=82; omega)
      (by change 6991654546+4076863488*w < 223732944658+130459631616*w; omega)
  · exact buy 6 (by change (55933236370+32614907904*w)%576=82; omega)
      (by change 55933236370+32614907904*w < 223732944658+130459631616*w; omega)

theorem helpers32 (excluded : BuyerExclusion) {P : ℕ → Prop} (j : ℕ)
    (below : Below old P (B (3+32*j))) : Helpers P (3+32*j) :=
  helpers_of_caller (live32 j) (excluded _) below

theorem helpers35 (excluded : BuyerExclusion) {P : ℕ → Prop} (v : ℕ)
    (below : Below old P (buyer v)) : Helpers P (35+64*v) :=
  helpers_of_caller (live35 v) (excluded _) below

/-- The original nine published subfamilies now require only the original Below and invariance. -/
theorem nine (excluded : BuyerExclusion) {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    {t : ℕ} (lane : Axis36ShortReturn.Lane t) (below : Below old P (B (Axis36ShortReturn.gate t))) :
    Agree P (B (Axis36ShortReturn.gate t)) :=
  Axis36ShortReturn.pay_nine inv lane (helpers35 excluded (Axis36ShortReturn.index t) below)
    (excluded _) below

/-- Covers each original DirectImages registration once its physical matching and size are provided. -/
theorem direct (excluded : BuyerExclusion) {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    {v c : ℕ} (matchAt : Matching v c) (phase : c % 576 = 82) (small : c < buyer v)
    (reg : Row314RepriceLower.DirectImages c) (below : Below old P (buyer v)) : Agree P (buyer v) :=
  Axis36ReturnPrice.buy inv (helpers35 excluded v below) (excluded _) below matchAt phase small
    (Or.inl (Row314CarrySixShield.direct reg))

def row (k : ℕ) := 2033897 + 33554432*k
def donor (k : ℕ) := 886470291638578 + 14624633760251904*k

theorem interior_stock (k : ℕ) : stock (donor k) = donor k := by
  unfold donor
  apply stock_floor (by omega) (by unfold Row314OwnThreeFourFive.Raised; omega)
  apply Or.inl
  apply Or.inr
  apply Or.inl
  refine ⟨Row314JointInterior.b41472_18610, .b41472_18610Path,
    Row314JointInterior.b41472_18610[0]'(by decide +kernel), List.getElem_mem (by decide +kernel), ?_⟩
  change (886470291638578 + 14624633760251904*k) % 339738624 = 831932722 % 339738624
  omega

theorem interior_match (k : ℕ) : Matching (row k) (donor k) := by
  let a := 295490097212859+4874877920083968*k
  have lo : N (row k) = 8*a+2 := by unfold N row a; omega
  have hi : donor k = 3*a+1 := by unfold donor a; omega
  have both := Axis36ShortReturn.arms3 a
  left
  constructor
  · refine ⟨3,0,?_⟩
    rw [lo,hi]
    exact both.1
  · refine ⟨3,0,?_⟩
    rw [lo,hi]
    exact both.2

private theorem cap_interior (k : ℕ) : old (donor k) ≤ K * donor k := by
  classical
  by_cases h : Discounted (donor k)
  · have paid : old (donor k) = donor k := Row314CostlyTerminalLift.at_discount h
    rw [paid]
    exact Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
  · have retained : old (donor k) = K * stock (donor k) := Row314CostlyTerminalLift.at_retained h
    rw [retained,interior_stock]

theorem interior_earlier (excluded : BuyerExclusion) (k : ℕ) : old (donor k) < old (buyer (row k)) := by
  rw [show old (buyer (row k)) = L*buyer (row k) from buyer_price _ (live35 _) (excluded _)]
  have small : donor k < buyer (row k) := by unfold donor buyer B row; omega
  have scale : K ≤ L := Nat.le_mul_of_pos_right K (by decide : 0 < (2:ℕ)^30)
  exact (cap_interior k).trans_lt
    ((Nat.mul_le_mul_right _ scale).trans_lt (Nat.mul_lt_mul_of_pos_left small Row314CriticalOriginal.lp))

/-- The two rails meet after three genuine shortcut steps; the one donor is charged at original old. -/
theorem interior_original (excluded : BuyerExclusion) (k : ℕ) {P : ℕ → Prop}
    (inv : ∀ n, P n ↔ P (shortcutStep n)) (below : Below old P (buyer (row k))) :
    Agree P (buyer (row k)) := by
  apply ((interior_match k).transport inv (helpers35 excluded _ below)).mpr
  exact below (donor k) (by unfold donor; omega) (by unfold donor; omega) (interior_earlier excluded k)

#print axioms exact_price32
#print axioms helpers32
#print axioms helpers_of_caller
#print axioms helpers35
#print axioms nine
#print axioms direct
#print axioms interior_stock
#print axioms interior_earlier
#print axioms interior_original
end CollatzConjecture.Row314B08GateFourInterior
