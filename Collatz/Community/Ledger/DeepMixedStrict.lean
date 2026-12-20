import Collatz.Community.Ledger.DeepTypedPurchase
import Collatz.Community.Ledger.MixedEvenExponentHelpers

namespace CollatzConjecture.DeepMixedStrict
open Function Finset EvenCoverActualParent EvenCoverParentDensity TriplingNineStackedThree
open MixedEvenExponentHelpers (a c)
open private cap_rank from Collatz.Community.Ledger.ThreeLow224RankWindow
set_option maxRecDepth 24000
set_option maxHeartbeats 1800000

private theorem prior (t : ℕ) : Accepted (c t)≠true ∧ ScaledResidualRecursion.smaller (c t)=false := by
  constructor
  · intro yes
    rcases Bool.or_eq_true_iff.mp yes with ready|meet
    · obtain ⟨j,mem,ok⟩:=List.any_eq_true.mp ready
      have lim:=List.mem_range.mp mem
      change j < max 768 (c t).log2+1 at lim
      have wall:=(MixedEvenExponentHelpers.residual t j (by omega)).2.1
      obtain ⟨_,_,cash,_⟩:=of_decide_eq_true ok
      have coef:=Nat.mul_le_mul_right (shortcutStep^[j] (c t)) (by decide +kernel : 196609≤ CommonRankParentTail.budget)
      omega
    obtain ⟨j,mem,ok⟩:=List.any_eq_true.mp meet
    have lim:=List.mem_range.mp mem
    change j < max 768 (c t).log2+1 at lim
    obtain ⟨big,_,off⟩:=MixedEvenExponentHelpers.residual t j (by omega)
    rcases of_decide_eq_true ok with eq|⟨l,_⟩|⟨l,_⟩
    · exact off eq
    · omega
    · omega
  apply Bool.eq_false_iff.mpr
  intro paid
  obtain ⟨j,mem,ok⟩:=List.any_eq_true.mp (Bool.and_eq_true_iff.mp paid).1
  have lim:=List.mem_range.mp mem
  change j < max 768 (c t).log2+1 at lim
  have h:=(MixedEvenExponentHelpers.residual t j (by omega)).2.1
  obtain ⟨_,cost⟩:=of_decide_eq_true ok
  unfold ExactEvenGatePrice.last at cost;omega

private theorem phase (t : ℕ) : c t%3456=298 := by
  have p : (2:ℕ)^(a t)%48=16 := by
    induction t with
    | zero => decide +kernel
    | succ u ih =>
      rw [show a (u+1)=a u+2 by unfold a;omega,pow_add,Nat.mul_mod,ih];decide
  have big:=Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) (show 12≤a t by unfold a;omega)
  unfold c;omega

private theorem price (t : ℕ) : W (c t)=ExactEvenGatePrice.rate*c t := by
  rw [MixedEvenExponentHelpers.named,ExactEvenGatePrice.price]

private theorem pace (t : ℕ) : 2*W (c (t+1))≤9*W (c t) := by
  rw [price,price,Nat.mul_left_comm 2,Nat.mul_left_comm 9]
  apply Nat.mul_le_mul_left
  have p:=Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) (show 12≤a t by unfold a;omega)
  unfold c
  rw [show a (t+1)=a t+2 by unfold a;omega,pow_add]
  omega

/-- There is a physically unpaid helper in the new price strip for every
sufficiently large bottom parent, including callers whose two original
orbits have no known shared ordinary state. -/
theorem strip {B : ℕ} (bot : Bottom B) (large : W (c 0)≤128*W B) :
    ∃ t, c t∈EightGateOuterPurchase.frontier B ∧ c t∉DeepTypedPurchase.frontier B ∧
      128*W B<W (c t) ∧ W (c t)≤576*W B := by
  let fee:=fun t => W (c t)
  let target:=128*W B
  have any : ∃ t, target<fee t := by
    refine ⟨target,?_⟩
    have high : target+10≤a target := by unfold a;omega
    have exp:=Nat.lt_two_pow_self (n:=a target)
    have base:=Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) (show 13≤a target by unfold a;omega)
    have m:=Nat.mul_le_mul_right (c target) (by decide +kernel : 1≤ ExactEvenGatePrice.rate)
    dsimp only [fee];rw [price];unfold c at m ⊢;omega
  let n:=Nat.find any
  have lower : target<fee n := Nat.find_spec any
  have pn : 0<n := by
    by_contra! zero
    have e : n=0 := by omega
    rw [e] at lower;change 128*W B<W (c 0) at lower;omega
  have prev : fee (n-1)≤target := Nat.le_of_not_gt (Nat.find_min any (show n-1<n by omega))
  have bound:=pace (n-1)
  rw [Nat.sub_add_cancel pn] at bound
  change 2*fee n≤9*fee (n-1) at bound
  have lo : 128*W B<W (c n) := lower
  have hi : W (c n)≤576*W B := by change fee n≤_;dsimp only [target] at prev;omega
  have outer:=cap_rank 1 B (by decide)
  rw [ThreeOriginalPrices.rank_bottom B bot] at outer
  change W B≤2097152000*B at outer
  have small : c n<B := by
    have r : 576*2097152000<ExactEvenGatePrice.rate := by decide +kernel
    have bp:=(ScaledOuterTrajectories.compact bot).1
    have high:=Nat.mul_lt_mul_of_pos_right r bp
    have ub:=Nat.mul_le_mul_left 576 outer
    rw [←Nat.mul_assoc] at ub
    rw [price] at hi
    exact Nat.lt_of_mul_lt_mul_left ((hi.trans ub).trans_lt high)
  have top:=(ScaledOuterTrajectories.compact bot).2.1
  have row : c n%288=10 := by rw [MixedEvenExponentHelpers.named];omega
  have cash : W B≤W (c n) := by omega
  have initial : c n∈ScaledResidualRecursion.frontier B := mem_filter.mpr ⟨mem_filter.mpr
    ⟨mem_range.mpr (by omega),row,cash,(prior n).1⟩,(prior n).2⟩
  have revised : c n∈EightGateOuterPurchase.frontier B :=
    mem_filter.mpr ⟨initial,fun h=>Nat.not_le_of_gt lo h.2⟩
  refine ⟨n,revised,?_,lo,hi⟩
  intro survives
  have min : 576≤ DeepTypedWords.gain (c n/3456) := by unfold DeepTypedWords.gain;split <;> decide
  exact (mem_filter.mp survives).2 ⟨phase n,hi.trans (Nat.mul_le_mul_right _ min)⟩

#print axioms strip
end CollatzConjecture.DeepMixedStrict
