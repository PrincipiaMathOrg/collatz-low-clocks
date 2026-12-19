import Collatz.Community.Ledger.OriginalRowZeroSmallCenterClock
import Collatz.Community.Ledger.WidePaidPopulation
import Collatz.Community.Ledger.WidePaidSeparation

/-! # Unbounded incoming clocks on the published wide fourth residual

The complete wide blocks have a live row-zero source and first advance
congruent to 32 at an increasing ternary precision. A smaller positive
integer that visits either of the first two advances spends a number of
odd steps proportional to the parent's binary length. This applies to
every historical fourth-residual member of each sufficiently large
block. The existence and abundance of those members are the published
theorems of WidePaidSeparation.
-/
namespace CollatzConjecture.OriginalWideRowZeroIncoming

open Function WidePaidProgression WidePaidEnumeration WidePaidInfinitude
open TriplingOneFamilySparseRequests (drops drops_mono)
open TriplingMersenneSupport (S)
open TriplingFullHorizonResidual (Residual4)
open private row_survival from Collatz.Community.Ledger.WidePaidPopulation
local notation "T" => shortcutStep

/-- Data available on every source in the published block. -/
structure Source (B m : ℕ) : Prop where
  profile : B%288=10
  large : 6≤B
  live : drops (4*B-1) (4*B-1).size (4*B-1)=false
  address : 6*B-1 ≡ 32 [MOD 3^(10*m)]
  horizon : B.log2+1≤1250*m+1

theorem block {m t : ℕ} (hm : 4≤ m) (ht : t<count m) : Source (parent m (term m t)) m := by
  let w:=term m t
  let k:=index m w
  obtain ⟨low,cap,ph⟩ := (member_iff hm).mpr ⟨t,ht,rfl⟩
  change firstBound m≤w at low
  change w<2^(250*m+1) at cap
  change Phase m w at ph
  have wp : 0<w := (show 0<firstBound m by unfold firstBound;positivity).trans_le low
  obtain ⟨row,phase⟩ := WidePaidProgression.address (by omega : 1≤ m) ph
  change 2^(1000*m)*w=77+2187*k at row
  have reserve := row_survival (F:=250*m+1) wp row (by omega)
  have upperBound := Nat.mul_lt_mul_of_pos_left cap (by positivity : 0<(2:ℕ)^(1000*m))
  rw [←pow_add,row] at upperBound
  have size : (39+1152*k).size≤(250*m+1)+(1000*m)+7 :=
    Nat.size_le.mpr ((show 39+1152*k<2^(1000*m+(250*m+1)) by omega).trans_le
      (Nat.pow_le_pow_right (by decide) (by omega)))
  have base : parent m (term m t)=10+288*k := rfl
  refine ⟨by rw [base];omega,by rw [base];omega,?_,phase,clock_bound hm ht⟩
  rw [base,show 4*(10+288*k)-1=39+1152*k by omega,Bool.eq_false_iff]
  intro bad
  have conflict:=drops_mono _ _ _ _ size bad
  simp [reserve] at conflict

/-- This predicate has no peak restriction, payment condition, or congruence
requirement on the incoming source. -/
def Incoming (B H : ℕ) : Prop :=
  ∀ {p i j : ℕ}, 0<p → p<4*B-1 → i≤2 → T^[j] p=T^[i] (4*B-1) →
    H<shortcutOddCount j p ∧ B.log2+1<126*shortcutOddCount j p

theorem Source.incoming {B m : ℕ} (data : Source B m) (hm : 13≤ m) :
    Incoming B (10*m-2) := by
  intro p i j positive smaller early hit
  by_cases zero : i=0
  · subst i
    change T^[j] p=4*B-1 at hit
    have profile:=data.profile
    have div : 3∣4*B-1 := by omega
    have eqn:=OriginalRowZeroSmallCenterClock.multiple_three div j hit
    have bound:=Nat.le_mul_of_pos_left (4*B-1) (by positivity : 0<(2:ℕ)^j)
    omega
  have phase : 6*B-1 ≡ 32 [MOD 3^((10*m-2)+2)] := by
    rw [Nat.sub_add_cancel (by omega : 2≤10*m)]
    exact data.address
  have odd:=OriginalRowZeroSmallCenterClock.first_two data.large phase positive smaller (by omega) hit
  have limit:=data.horizon
  exact ⟨odd,by omega⟩

/-- Every member counted by the published separation theorem satisfies the
same incoming lower bound. -/
theorem every_miss {m B : ℕ} (hm : 13≤ m) (member : B∈paidMisses m) :
    S B ∧ Residual4 B ∧ Source B m ∧ Incoming B (10*m-2) := by
  classical
  have pop : B∈population m := (Finset.mem_filter.mp member).1
  have qual : Qualifies B := (Finset.mem_filter.mp member).2
  obtain ⟨t,ht,eqn⟩ := Finset.mem_image.mp pop
  have facts := block (by omega : 4≤ m) (Finset.mem_range.mp ht)
  rw [eqn] at facts
  exact ⟨qual.1,qual.2.2,facts,facts.incoming hm⟩

/-- The source and its increasing congruence are exhibited together so
further fixed-clock results can use the same genuine fourth residual. -/
theorem cofinal (H L : ℕ) : ∃ m≥max 13 H, ∃ B>L, S B ∧ Residual4 B ∧ Source B m ∧ Incoming B H := by
  classical
  obtain ⟨m₀,counted⟩ := WidePaidSeparation.full_clock_separation.2.2.1
  let m:=max (max 13 H) (max m₀ L)
  have hleft : max 13 H≤ m := le_max_left ..
  have hright : max m₀ L≤ m := le_max_right ..
  have large := (le_max_left 13 H).trans hleft
  have controls := (counted m ((le_max_left m₀ L).trans hright)).2.2
  have pos : 0<(paidMisses m).card := by omega
  obtain ⟨B,mem⟩:=Finset.card_pos.mp pos
  obtain ⟨sparse,residual,facts,price⟩:=every_miss large mem
  have pop : B∈population m := (Finset.mem_filter.mp mem).1
  obtain ⟨t,_,eqn⟩ := Finset.mem_image.mp pop
  have gt := parent_gt_parameter (m:=m) (by omega) t
  rw [eqn] at gt
  have hh := (le_max_right 13 H).trans hleft
  refine ⟨m,hleft,B,((le_max_right m₀ L).trans hright).trans_lt gt,sparse,residual,facts,?_⟩
  intro p i j pp small early hit
  obtain ⟨odd,length⟩:=price pp small early hit
  exact ⟨by omega,length⟩

#print axioms block
#print axioms every_miss
#print axioms cofinal
end CollatzConjecture.OriginalWideRowZeroIncoming
