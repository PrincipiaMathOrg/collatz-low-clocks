import Collatz.Community.Ledger.ThirdTypedPurchase
import Collatz.Community.Ledger.CofactoredPhaseFive

namespace CollatzConjecture.ThirdMixedStrict
open Function Finset EvenCoverActualParent EvenCoverParentDensity TriplingNineStackedThree
open CofactoredPhaseFive (gate mult)
open private cap_rank from Collatz.Community.Ledger.ThreeLow224RankWindow
set_option maxRecDepth 24000
set_option maxHeartbeats 1800000

private theorem prior (t : ℕ) : Accepted (gate t)≠true ∧ ScaledResidualRecursion.smaller (gate t)=false := by
  have res (j : ℕ) (lim : j ≤ max 768 (gate t).log2) :
      2<shortcutStep^[j] (gate t) ∧ gate t+288<196609*shortcutStep^[j] (gate t) ∧
      shortcutStep^[j] (gate t)≠shortcutStep^[j] (9*gate t-1) :=
    CofactoredEvenHelpers.inside t (mult t) j (by have :=(CofactoredPhaseFive.limits t).1;omega)
      (CofactoredPhaseFive.limits t).2 lim
  constructor
  · intro yes
    rcases Bool.or_eq_true_iff.mp yes with ready|meet
    · obtain ⟨j,mem,ok⟩:=List.any_eq_true.mp ready
      have lim:=List.mem_range.mp mem
      change j < max 768 (gate t).log2+1 at lim
      have wall:=(res j (by omega)).2.1
      obtain ⟨_,_,cash,_⟩:=of_decide_eq_true ok
      have coef:=Nat.mul_le_mul_right (shortcutStep^[j] (gate t)) (by decide +kernel : 196609≤ CommonRankParentTail.budget)
      omega
    obtain ⟨j,mem,ok⟩:=List.any_eq_true.mp meet
    have lim:=List.mem_range.mp mem
    change j < max 768 (gate t).log2+1 at lim
    obtain ⟨big,_,off⟩:=res j (by omega)
    rcases of_decide_eq_true ok with eq|⟨l,_⟩|⟨l,_⟩
    · exact off eq
    · omega
    · omega
  apply Bool.eq_false_iff.mpr
  intro paid
  obtain ⟨j,mem,ok⟩:=List.any_eq_true.mp (Bool.and_eq_true_iff.mp paid).1
  have lim:=List.mem_range.mp mem
  change j < max 768 (gate t).log2+1 at lim
  have h:=(res j (by omega)).2.1
  obtain ⟨_,cost⟩:=of_decide_eq_true ok
  unfold ExactEvenGatePrice.last at cost;omega

private theorem price (t : ℕ) : W (gate t)=ExactEvenGatePrice.rate*gate t := by
  obtain ⟨k,e⟩:=CofactoredPhaseFive.address t
  rw [e,show 298+3456*(5+27*k)=10+288*(1+12*(5+27*k)) by omega,ExactEvenGatePrice.price]

private theorem pace (t : ℕ) : W (gate (t+1))≤8*W (gate t) := by
  rw [price,price,Nat.mul_left_comm]
  exact Nat.mul_le_mul_left _ (CofactoredPhaseFive.growth t)

/-- At each sufficiently large common-rank caller the extra positive
word genuinely removes a gate in the previous phase-five frontier. -/
theorem strip {B : ℕ} (bot : Bottom B) (large : W (gate 0)≤576*W B) :
    ∃ t, gate t∈DeepTypedPurchase.frontier B ∧ gate t∉ThirdTypedPurchase.frontier B ∧
      576*W B<W (gate t) ∧ W (gate t)≤4608*W B := by
  let fee:=fun t => W (gate t)
  let target:=576*W B
  have any : ∃ t,target<fee t := by
    refine ⟨target,?_⟩
    have lt:=CofactoredPhaseFive.unbounded target
    have hi:=Nat.mul_le_mul_right (gate target) (by decide +kernel : 1≤ ExactEvenGatePrice.rate)
    dsimp only [fee];rw [price];omega
  let n:=Nat.find any
  have lower : target<fee n := Nat.find_spec any
  have pn : 0<n := by
    by_contra! zero
    have e : n=0 := by omega
    rw [e] at lower;change 576*W B<W (gate 0) at lower;omega
  have prev : fee (n-1)≤ target := Nat.le_of_not_gt (Nat.find_min any (show n-1<n by omega))
  have bound:=pace (n-1)
  rw [Nat.sub_add_cancel pn] at bound
  change fee n≤8*fee (n-1) at bound
  have lo : 576*W B<W (gate n) := lower
  have hi : W (gate n)≤4608*W B := by change fee n≤_;dsimp only [target] at prev;omega
  have outer:=cap_rank 1 B (by decide)
  rw [ThreeOriginalPrices.rank_bottom B bot] at outer
  change W B≤2097152000*B at outer
  have small : gate n<B := by
    have r : 4608*2097152000<ExactEvenGatePrice.rate := by decide +kernel
    have high:=Nat.mul_lt_mul_of_pos_right r (ScaledOuterTrajectories.compact bot).1
    have ub:=Nat.mul_le_mul_left 4608 outer
    rw [←Nat.mul_assoc] at ub
    rw [price] at hi
    exact Nat.lt_of_mul_lt_mul_left ((hi.trans ub).trans_lt high)
  obtain ⟨k,form⟩:=CofactoredPhaseFive.address n
  have phase : gate n%3456=298 := by omega
  have prevgain : DeepTypedWords.gain (gate n/3456)=576 := by unfold DeepTypedWords.gain;split <;> omega
  have nextgain : ThirdTypedWords.gain (gate n/3456)=5120 := by unfold ThirdTypedWords.gain;split <;> omega
  have top:=(ScaledOuterTrajectories.compact bot).2.1
  have cash : W B≤ W (gate n) := by omega
  have initial : gate n∈ScaledResidualRecursion.frontier B := mem_filter.mpr ⟨mem_filter.mpr
    ⟨mem_range.mpr (by omega),by omega,cash,(prior n).1⟩,(prior n).2⟩
  have past : gate n∈EightGateOuterPurchase.frontier B := mem_filter.mpr ⟨initial,by rintro ⟨_,bad⟩;omega⟩
  have old : gate n∈DeepTypedPurchase.frontier B := mem_filter.mpr ⟨past,by
    rintro ⟨_,bad⟩;rw [prevgain] at bad;omega⟩
  refine ⟨n,old,?_,lo,hi⟩
  intro remains
  exact (mem_filter.mp remains).2 ⟨phase,by rw [nextgain];omega⟩

#print axioms strip
end CollatzConjecture.ThirdMixedStrict
