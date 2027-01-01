import Collatz.Community.Ledger.DeepMixedStrict
import Collatz.Community.Ledger.ThirdMixedStrict

namespace CollatzConjecture.HeightThreeTypedCount

open Finset EvenCoverActualParent EvenCoverParentDensity TriplingNineStackedThree
open private prior phase from Collatz.Community.Ledger.DeepMixedStrict
open private low224 from Collatz.Community.Ledger.ThreeExtendedSkipRank
open private scaled224 from Collatz.Community.Ledger.ThreeLow224RankWindow

set_option maxRecDepth 24000
set_option maxHeartbeats 1800000

def caller (i : ℕ) : ℕ := 244 + 576*i

def witness (t : ℕ) : ℕ := MixedEvenExponentHelpers.c (3*t)

def K : ℕ := 2^58

theorem caller_height (i : ℕ) :
    caller i % 288 = 244 ∧ 56 + 72*(caller i/288) = 8*(7+18*i) ∧
      (7+18*i)%2 = 1 := by
  unfold caller
  omega

private theorem bottom (i : ℕ) : Bottom (caller i) :=
  Or.inl (caller_height i).1

private theorem caller_price (i : ℕ) : W (caller i) = 81000*caller i := by
  have no19 : ¬2^19 ∣ 56+72*(2*i) := by
    rintro ⟨j,h⟩
    norm_num at h
    omega
  have no39 : ¬2^39 ∣ 56+72*(2*i) := by
    rintro ⟨j,h⟩
    norm_num at h
    omega
  change ThreeLow224RankWindow.W 1 (caller i) = _
  rw [show caller i = 244+288*(2*i) by unfold caller; omega, scaled224 1 _ no39,
    low224 _ no19, residueRank_224]
  split <;> omega

private theorem witness_price (t : ℕ) : W (witness t) = ExactEvenGatePrice.rate*witness t := by
  unfold witness
  rw [MixedEvenExponentHelpers.named, ExactEvenGatePrice.price]

private theorem witness_large (t : ℕ) : 2^12 ≤ witness t := by
  have power := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ))
    (show 12 ≤ MixedEvenExponentHelpers.a (3*t) by unfold MixedEvenExponentHelpers.a; omega)
  unfold witness MixedEvenExponentHelpers.c
  omega

/-- The advertised individual witness lies in the actual old finset and is
absent from the actual new finset throughout the whole index interval. -/
theorem witness_interval {t i : ℕ} (lo : K*witness t ≤ i) (hi : i ≤ 2*K*witness t) :
    witness t ∈ EightGateOuterPurchase.frontier (caller i) ∧
    witness t ∉ DeepTypedPurchase.frontier (caller i) ∧
    128*W (caller i) < W (witness t) ∧ W (witness t) ≤ 576*W (caller i) := by
  have large := witness_large t
  have price_lo : 128*W (caller i) < W (witness t) := by
    rw [caller_price, witness_price]
    unfold caller K at *
    norm_num [ExactEvenGatePrice.rate, weight] at *
    omega
  have price_hi : W (witness t) ≤ 576*W (caller i) := by
    rw [caller_price, witness_price]
    unfold caller K at *
    norm_num [ExactEvenGatePrice.rate, weight] at *
    omega
  have small : witness t < caller i := by unfold caller K at *; omega
  have top := (ScaledOuterTrajectories.compact (bottom i)).2.1
  have row : witness t % 288 = 10 := by
    unfold witness
    rw [MixedEvenExponentHelpers.named]
    omega
  have initial : witness t ∈ ScaledResidualRecursion.frontier (caller i) := mem_filter.mpr
    ⟨mem_filter.mpr ⟨mem_range.mpr (by omega),row,by omega,(prior (3*t)).1⟩,(prior (3*t)).2⟩
  refine ⟨mem_filter.mpr ⟨initial,fun h => Nat.not_le_of_gt price_lo h.2⟩,?_,price_lo,price_hi⟩
  intro survives
  have least : 576 ≤ DeepTypedWords.gain (witness t/3456) := by
    unfold DeepTypedWords.gain
    split <;> decide
  exact (mem_filter.mp survives).2 ⟨phase (3*t),price_hi.trans (Nat.mul_le_mul_right _ least)⟩

private theorem witness_growth (t : ℕ) : witness (t+1) ≤ 65*witness t := by
  have p := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ))
    (show 12 ≤ MixedEvenExponentHelpers.a (3*t) by unfold MixedEvenExponentHelpers.a; omega)
  unfold witness MixedEvenExponentHelpers.c
  rw [show MixedEvenExponentHelpers.a (3*(t+1)) = MixedEvenExponentHelpers.a (3*t)+6 by
    unfold MixedEvenExponentHelpers.a; omega, pow_add]
  norm_num
  omega

private theorem witness_unbounded (x : ℕ) : x < witness x := by
  have p := Nat.lt_two_pow_self (n := MixedEvenExponentHelpers.a (3*x))
  unfold witness MixedEvenExponentHelpers.c
  unfold MixedEvenExponentHelpers.a at *
  omega

/-- The original sparse family supplies at least an `X/130` count in
the inclusive cutoff population, using a single witness for all counted indices. -/
theorem sparse_count (X : ℕ) (large : 2*K*witness 0 ≤ X) :
    ∃ t, 2*K*witness t ≤ X ∧ X < 130*K*witness t ∧
      ∀ i ∈ Icc (K*witness t) (2*K*witness t),
        witness t ∈ EightGateOuterPurchase.frontier (caller i) ∧
        witness t ∉ DeepTypedPurchase.frontier (caller i) ∧
        128*W (caller i) < W (witness t) ∧ W (witness t) ≤ 576*W (caller i) := by
  classical
  have any : ∃ n, X < 2*K*witness n := by
    refine ⟨X,?_⟩
    have h := witness_unbounded X
    unfold K
    omega
  let n := Nat.find any
  have hn : X < 2*K*witness n := Nat.find_spec any
  have pos : 0 < n := by
    by_contra! h
    have e : n = 0 := by omega
    rw [e] at hn
    omega
  have prev : 2*K*witness (n-1) ≤ X :=
    Nat.le_of_not_gt (Nat.find_min any (show n-1 < n by omega))
  have growth := witness_growth (n-1)
  rw [Nat.sub_add_cancel pos] at growth
  refine ⟨n-1, prev, ?_, ?_⟩
  · unfold K at *
    omega
  · intro i hi
    exact witness_interval (mem_Icc.mp hi).1 (mem_Icc.mp hi).2

def ImprovedSecond (i : ℕ) : Prop :=
  ∃ d, d ∈ EightGateOuterPurchase.frontier (caller i) ∧
    d ∉ DeepTypedPurchase.frontier (caller i)

/-- A lower bound on the number of strictly improved callers among all
the height-three row-224 indices from zero through the cutoff. -/
theorem second_card (X : ℕ) (large : 2*K*witness 0 ≤ X) :
    X/130 ≤ ((range (X+1)).filter (fun i => @decide (ImprovedSecond i) (Classical.propDecidable _))).card := by
  classical
  obtain ⟨t, top, size, good⟩ := sparse_count X large
  have set_le : Icc (K*witness t) (2*K*witness t) ⊆
      (range (X+1)).filter (fun i => @decide (ImprovedSecond i) (Classical.propDecidable _)) := by
    intro i hi
    have hp := good i hi
    have upper := (mem_Icc.mp hi).2
    exact mem_filter.mpr ⟨mem_range.mpr (by omega),decide_eq_true ⟨witness t,hp.1,hp.2.1⟩⟩
  have count := card_le_card set_le
  rw [Nat.card_Icc] at count
  unfold K at *
  omega

/-- The newer cofactored purchase gives a removal on every height-three
caller at or above this explicit symbolic threshold. -/
noncomputable def threshold : ℕ := W (CofactoredPhaseFive.gate 0)

theorem every_large (i : ℕ) (hi : threshold ≤ i) :
    ∃ d, d ∈ DeepTypedPurchase.frontier (caller i) ∧
      d ∉ ThirdTypedPurchase.frontier (caller i) ∧
      576*W (caller i) < W d ∧ W d ≤ 4608*W (caller i) := by
  have size : W (CofactoredPhaseFive.gate 0) ≤ 576*W (caller i) := by
    rw [caller_price]
    unfold threshold at hi
    unfold caller
    omega
  obtain ⟨t,ht⟩ := ThirdMixedStrict.strip (bottom i) size
  exact ⟨_,ht⟩

#print axioms witness_interval
#print axioms sparse_count
#print axioms second_card
#print axioms every_large

end CollatzConjecture.HeightThreeTypedCount
