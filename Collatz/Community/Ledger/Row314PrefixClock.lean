import Collatz.Community.Ledger.OriginalSparseEvenCriterion
import Collatz.Community.Ledger.OriginalFixedWalletCensus
import Collatz.Community.Ledger.Thin43Transport

/- Independent forward clocks on both physical arms. The gate criterion
   uses only the even-cover induction. The separate fixed-wallet result
   is at the actual old cutoff, using the price in Ray40IntervalPrice. -/
namespace CollatzConjecture.Row314PrefixClock
open Function
open OriginalSparseEvenCriterion (gate)
open OriginalFixedWalletCensus (price Keep)
open OriginalEveryH1Clock (buyer)
open ThreeHeightSixGateCertificates (value)
open Row314FundedBasin (Path of_meets)
open Row314PrepaidFrontier (old)
open Row314CostedPointed (K)
open Ray40IntervalPrice (A)
open Ray40IntervalPayment (Fits)
open Row314ResidualBuyerRank (Source Live)
open Row314CommonRank (parent)
open Thin43Transport (Mark source_price)
open private walk positive from Collatz.Community.Ledger.OriginalSparseEvenCriterion
open private Extra from Collatz.Community.Ledger.Row314CrossedFloorBatchCriterion

set_option exponentiation.threshold 10000
set_option maxHeartbeats 12000000
set_option maxRecDepth 60000

def Arm (M b H x : ℕ) : Prop := ∀ j < H+1, b < M*shortcutStep^[j] x
instance (M b H x : ℕ) : Decidable (Arm M b H x) := by
  unfold Arm
  infer_instance

def Pass (M b H : ℕ) : Prop := Arm M b H b ∨ Arm M b H (9*b-1)
instance (M b H : ℕ) : Decidable (Pass M b H) := by
  unfold Pass
  infer_instance

def EvenTest (k : ℕ) : Prop := Pass 196609 (gate k) (k.log2+5)
instance (k : ℕ) : Decidable (EvenTest k) := by unfold EvenTest; infer_instance

private theorem gate_step {P : ℕ → Prop} (inv : ∀ n,P n ↔ P (shortcutStep n))
    {k : ℕ} (skip : ¬EvenTest k)
    (below : ∀ j,j<k → (P (gate j) ↔ P (9*gate j-1))) :
    P (gate k) ↔ P (9*gate k-1) := by
  have close {x : ℕ} (pos : 0<x) (fail : ¬Arm 196609 (gate k) (k.log2+5) x) :
      P x ↔ P 1 := by
    unfold Arm at fail
    push Not at fail
    obtain ⟨i,_,lim⟩ := fail
    let y := shortcutStep^[i] x
    have sub := EvenCoverCert.invariant_below_of_low0 inv y
      (fun j less => below j (by unfold gate at lim; unfold y at less; omega))
      y (positive pos _) le_rfl
    exact (walk inv x i).trans sub
  have pos : 0 < gate k := by unfold gate; omega
  exact (close pos (fun h => skip (.inl h))).trans
    (close (show 0<9*gate k-1 by omega) (fun h => skip (.inr h))).symm

theorem even_iff : (NoNontrivialCycle ∧ NoDivergentOrbit) ↔
    ∀ k, EvenTest k → (ReachesOne (gate k) ↔ ReachesOne (9*gate k-1)) := by
  have inv (n : ℕ) : ReachesOne n ↔ ReachesOne (shortcutStep n) := by
    rw [reachesOne_iff_shortcut n,reachesOne_iff_shortcut (shortcutStep n)]
    exact (shortcutReachesOne_step_iff n).symm
  constructor
  · intro done k _
    have pos : 0 < gate k := by unfold gate; omega
    have all := collatz_of_open_steps done.1 done.2
    exact (iff_of_true (all _ pos) (all _ (by omega)))
  · intro paid
    apply OriginalSparseEvenCriterion.open_steps_iff.mpr
    suffices all : ∀ k, ReachesOne (gate k) ↔ ReachesOne (9*gate k-1) from fun k _ => all k
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      by_cases yes : EvenTest k
      · exact paid k yes
      exact gate_step inv yes ih

theorem even_subset {k : ℕ} (ok : EvenTest k) : OriginalSparseEvenCriterion.Keep k := by
  have clk : OriginalSparseEvenCriterion.clock k < k.log2+5+1 := by
    unfold OriginalSparseEvenCriterion.clock OriginalSparseEvenCriterion.grade
    omega
  rcases ok with lo|hi
  · left; have h := lo _ clk; omega
  · right; have h := hi _ clk; omega

/-- The entire chosen component, including paths using cheaper comparisons. -/
def Above (b x : ℕ) : Prop :=
  ∀ y, 0 < y → Path old (old b) x y → old b < K*A*(196609*y)

theorem one_side {b : ℕ} (miss : ¬Fits b) : Above b b ∨ Above b (9*b-1) := by
  by_cases h : Above b b
  · exact .inl h
  right
  unfold Above at h
  push Not at h
  obtain ⟨a,ap,lo,small⟩ := h
  intro d dp hi
  by_contra! other
  apply miss
  refine ⟨a,d,lo,hi,ap,dp,?_⟩
  rcases le_total a d with l|r
  · rwa [max_eq_right l]
  · rwa [max_eq_left r]

private theorem forever {b x : ℕ} (xp : 0 < x) (h : Above b x) (i : ℕ) :
    old b < K*A*(196609*shortcutStep^[i] x) :=
  h _ (positive xp i) (of_meets ⟨i,0,rfl⟩)

private theorem cap {b x : ℕ} (row : b%576=82) (xp : 0 < x) (h : Above b x) (H : ℕ) :
    Arm (2^2131) b H x := by
  intro i _
  have low : b ≤ old b := Row314BatchMixedPrice.physical Extra row
  refine lt_of_le_of_lt low ((forever xp h i).trans_le ?_)
  rw [← Nat.mul_assoc]
  exact Nat.mul_le_mul_right _ (by decide +kernel : K*A*196609 ≤ 2^2131)

theorem retained {h : ℕ} (src : Source h) (off : ¬Mark (parent h)) (miss : ¬Fits (parent h))
    (H : ℕ) : Pass (2^1773) (parent h) H := by
  have arm {x : ℕ} (xp : 0 < x) (a : Above (parent h) x) : Arm (2^1773) (parent h) H x := by
    intro i _
    have f := forever xp a i
    rw [(source_price src off).2.2,Nat.mul_assoc K A,← Nat.mul_assoc A] at f
    have cut := Nat.lt_of_mul_lt_mul_left f
    have cost := Nat.mul_le_mul_right (shortcutStep^[i] x)
      (by decide +kernel : A*196609 ≤ 2^30*2^1773)
    rw [Nat.mul_assoc (2^30)] at cost
    exact Nat.lt_of_mul_lt_mul_left (cut.trans_le cost)
  rcases one_side miss with lo|hi
  · exact .inl (arm (by unfold parent; omega) lo)
  · exact .inr (arm (by unfold parent; omega) hi)

abbrev B (q : ℕ) := 82+576*q
def Fast (q : ℕ) := Pass (2^2131) (B q) (q.log2+6)
instance (q : ℕ) : Decidable (Fast q) := by unfold Fast; infer_instance

theorem fast {q : ℕ} (miss : ¬Fits (B q)) : Fast q := by
  have phase : B q % 576 = 82 := by unfold B; omega
  rcases one_side miss with lo|hi
  · exact .inl (cap phase (by unfold B; omega) lo _)
  · exact .inr (cap phase (by unfold B; omega) hi _)

theorem fixed {q : ℕ} (pass : Fast q) : Keep q := by
  by_contra fail
  let m := 2^(20*OriginalFixedWalletCensus.grade q)
  have inside : q%m < 2^(20*OriginalFixedWalletCensus.grade q) := Nat.mod_lt _ (Nat.two_pow_pos _)
  have low := OriginalFixedFractionWindow.prices (p := price) (lo := q-q%m) inside fail
  rw [Nat.sub_add_cancel (Nat.mod_le q m)] at low
  change price^2*shortcutStep^[20*OriginalFixedWalletCensus.grade q+6] (B q) < B q ∧
    price^2*shortcutStep^[20*OriginalFixedWalletCensus.grade q+6] (9*B q-1) < B q at low
  have clk : 20*OriginalFixedWalletCensus.grade q+6 < q.log2+6+1 := by unfold OriginalFixedWalletCensus.grade; omega
  have rate : 2^2131 ≤ price^2 := by decide +kernel
  rcases pass with lo|hi
  · exact (lo _ clk).not_ge ((Nat.mul_le_mul_right _ rate).trans low.1.le)
  · exact (hi _ clk).not_ge ((Nat.mul_le_mul_right _ rate).trans low.2.le)

open Row314ResidualBuyerRank (Purchased rank)
open Row314Ray40ThreeGates (Remaining Funded)
open Row314Ray40Expanded (caller)
open Row314CommonRank (Below)
open ThreeLowPairRank (Q)
open private invariant from Collatz.Community.Ledger.ThreeRow303Closed

/-- A reduction using only the existing interval payment, without
    assuming that a live price is irreducible. -/
def Restricted (P : ℕ → Prop) : Prop :=
  ∀ q, Fast q → Keep q → Source (2*q) → ¬Purchased (B q) →
    (∀ t, B q = value caller t → ¬Funded t) → Below rank P (B q) → Q P (B q)

theorem remaining_iff {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) :
    Remaining P ↔ Restricted P := by
  constructor
  · intro rest q _ _ src
    have eq : parent (2*q) = B q := by unfold parent B; omega
    have r := rest _ src
    rwa [eq] at r
  · intro rest h src
    have phase := (Row314ResidualBuyerRank.live_facts (show Live (parent h) from ⟨h,rfl,src⟩)).1
    let q := h/2
    have he : 2*q = h := by unfold parent at phase; dsimp [q]; omega
    have hs : Source (2*q) := by rwa [he]
    have eq : parent h = B q := by unfold parent B; omega
    rw [eq]
    by_cases fit : Fits (B q)
    · exact fun _ _ => Ray40IntervalPayment.pay inv fit
    exact rest q (fast fit) (fixed (fast fit)) hs

theorem open_steps_iff : (NoNontrivialCycle ∧ NoDivergentOrbit) ↔ Restricted ReachesOne :=
  Row314Ray40ThreeGates.open_steps_iff.trans (remaining_iff invariant)

#print axioms open_steps_iff
#print axioms even_iff
#print axioms even_subset
#print axioms one_side
#print axioms retained
#print axioms fixed
end CollatzConjecture.Row314PrefixClock
