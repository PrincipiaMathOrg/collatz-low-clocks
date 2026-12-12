import Collatz.Community.Ledger.OriginalRowZeroNativeFork
import Collatz.Community.Ledger.OriginalWideSourceRankHorizon

/-! # An explicit partner on a family excluding every bounded list of return words

The partner supplied by the tower meets the source inside its actual bit
horizon. On the same inputs, every fixed bound for the incoming odd count
can be defeated even when the target is followed a fixed number of extra
steps past that horizon.
-/
namespace CollatzConjecture.OriginalAdaptiveSourcePartners

open Function WidePaidProgression
open WidePaidEnumeration (term count member_iff)
open WidePaidInfinitude (paidMisses Qualifies)
open OriginalWideSourceRankHorizon (rank Bound)
open TriplingFullHorizonResidual (Residual4)
open TriplingMersenneSupport (S)
open private population_index from Collatz.Community.Ledger.OriginalWideSourceRankHorizon
local notation "T" => shortcutStep
set_option Elab.async false
set_option maxRecDepth 12000

private theorem size_from_linear {z k : ℕ} (large : z*1024 ≤ 77+2187*k) :
    z*256 ≤ 4*(10+288*k)-1 := by omega

private theorem in_time {B m : ℕ} (hm : 13 ≤ m) (mem : B∈paidMisses m) (own : rank B=4*B-1) :
    1000*m+9≤(rank B).size := by
  classical
  obtain ⟨t,inside,eqn⟩:=population_index mem
  let w:=term m t
  obtain ⟨lo,_,phase⟩:=(member_iff (by omega : 4 ≤ m)).mpr ⟨t,inside,rfl⟩
  have size : 1024≤w := (Nat.pow_le_pow_right (by decide : 0<(2:ℕ))
    (by omega : 10≤250*m)).trans lo
  have large := Nat.mul_le_mul_left (2^(1000*m)) size
  have row:=(WidePaidProgression.address (by omega : 1 ≤ m) phase).1
  change 2^(1000*m)*w=77+2187*index m w at row
  rw [row] at large
  rw [own,←eqn]
  change 1000*m+8<(4*(10+288*index m w)-1).size
  apply Nat.lt_size.mpr
  rw [pow_add]
  exact size_from_linear large

structure Adaptive (B m : ℕ) : Prop where
  owner : rank B=4*B-1
  inside : 1000*m+9≤(rank B).size
  partner : ∃ w p : ℕ, parent m w=B ∧ p=2^(1000*m-1)*w-1 ∧ B<p ∧ p<rank B ∧
    T^[1000*m+1] p=T^[1000*m+9] (rank B) ∧ 10*m ≤ shortcutOddCount (1000*m+1) p

theorem every_miss {B m : ℕ} (hm : 13 ≤ m) (mem : B∈paidMisses m) : Adaptive B m := by
  classical
  obtain ⟨_,_,_,hard⟩:=OriginalWideSourceRankHorizon.every_miss hm mem
  obtain ⟨w,_,eqn,larger,smaller,hit⟩:=OriginalRowZeroNativeFork.of_miss (qualifies:=Qualifies)
    (by omega : 1 ≤ m) mem
  let p:=2^(1000*m-1)*w-1
  have early:=in_time hm mem hard.rank_eq
  have price : p<rank B := by rw [hard.rank_eq];exact smaller
  have encounter : T^[1000*m+1] p=T^[1000*m+9] (rank B) := by rw [hard.rank_eq];exact hit
  exact ⟨hard.rank_eq,early,w,p,eqn,rfl,larger,price,encounter,
    (hard.inside ((Nat.zero_le B).trans_lt larger) price early encounter).1⟩

/-- All the bounds may be chosen before the parent. The excluded words
may have arbitrarily many even steps and arbitrarily large peaks. -/
theorem cofinal (J H L : ℕ) : ∃ m B, L < B ∧ S B ∧ Residual4 B ∧ Adaptive B m ∧
    (∀ {p i j : ℕ}, 0 < p → p < rank B → T^[j] p = T^[i] (rank B) →
      shortcutOddCount j p ≤ J → (rank B).size + H < i) := by
  obtain ⟨m,scale,B,big,mem,sparse,physical,_,hard⟩:=OriginalWideSourceRankHorizon.cofinal (J+H+13) L
  have large := (le_max_right 13 (J+H+13)).trans scale
  refine ⟨m,B,big,sparse,physical,every_miss (by omega) mem,?_⟩
  intro p i j pos small hit cheap
  have later:=hard.low_cost pos small hit (by omega)
  omega

#print axioms every_miss
#print axioms cofinal
end CollatzConjecture.OriginalAdaptiveSourcePartners
