import Collatz.Community.Ledger.OriginalOddEvenDonorTree
import Collatz.Community.Ledger.OriginalIntrinsicTwoDonorDepth

/-! # A genuine three-block numerical threshold in the complete decreasing tree

The first two witnesses are the only strictly smaller block sources at
their respective targets. Their two identical clock pairs are recovered
from the complete all-clock checker. A third block funds the lower arm
and a fixed independent ordinary ancestor funds the upper arm.
-/
namespace CollatzConjecture.OriginalIntrinsicThreeDonorDepth

open Function
open OriginalOddEvenDonorTree (Edge children Walk allAbove)
open OriginalPositiveCenterTwoBlock (word)
open OriginalPositiveCenterTwoBlockBarrier (block_iff)
open OriginalSinglePairReduction (upper)
open OriginalSignedWallExitIteration (grade)
open TriplingPhysicalBitHorizonWords (Route)
open private grade_centers from Collatz.Community.Ledger.OriginalGradeTwoInverseBarrier
open private grade_of_class from Collatz.Community.Ledger.OriginalSignedWallExitTerminalClass
open private lift_block affine_lt affine_paid affine_admitted from Collatz.Community.Ledger.OriginalIntrinsicTwoDonorDepth
local notation "T" => shortcutStep

def b : ℕ := 2143821796147102029335841965531422123013196734612280621221469177595562969599
def A₁ : ℕ := 1854666730614134933194577182215014440074566969795708886289433175433284681727
def A₂ : ℕ := 1604512412285828408980724375256811331981907324864025001404433410289347592191
def A₃ : ℕ := 8815338656483243914137377344681656473785996685813691925580366527594495
def U : ℕ := 3711213394236429045294097136655430201720824775908886864498636164694015

theorem positive : 0<b := by decide +kernel
theorem unit : ¬3∣b := by decide +kernel
theorem location : b%27=19 ∧ b%2^30=328092159 := by decide +kernel
theorem grade_two : grade b=2 :=
  grade_of_class (s:=3) le_rfl (grade_centers (.inr rfl)) (by decide +kernel : b ≡ 19 [MOD 3^3])

/-- These lists exhaust all positive sources and all pairs of clocks. -/
theorem first_edges : children b=[⟨26,15,A₁⟩] := by decide +kernel
theorem second_edges : children A₁=[⟨26,15,A₂⟩] := by decide +kernel

theorem lower_paths : Route (word 26 15) A₁ b ∧ Route (word 26 15) A₂ A₁ ∧ Route (word 35 3) A₃ A₂ :=
  ⟨block_iff.mpr ⟨27636687913747652369656818840131378770985707190568877552292245260377,
    by decide +kernel,by decide +kernel,by decide +kernel⟩,
   block_iff.mpr ⟨23909098093000477686237161982906033575265218688011541983551284824153,
    by decide +kernel,by decide +kernel,by decide +kernel⟩,
   block_iff.mpr ⟨256560121676979001906507687663009171193290871038732931645947,
    by decide +kernel,by decide +kernel,by decide +kernel⟩⟩

theorem upper_center : T^[198] U=upper b ∧ shortcutSlope 198 U=3^139 := by decide +kernel

theorem center_floor : allAbove 2 (b/2) b=true := by
  simp only [allAbove,first_edges,second_edges,List.all_cons,List.all_nil,Bool.and_true]
  decide +kernel

theorem center_short {w Z} (path : Walk b w Z) (short : w.length≤2) : b<2*Z := by
  have floor:=(OriginalOddEvenDonorTree.allAbove_iff 2 (b/2) b positive).mp center_floor path short
  omega

private theorem singleton_head {X A n m C : ℕ} (xp : 0<X) (table : children X=[⟨26,15,A⟩])
    (pos : 0<C) (small : C<X) (path : Route (word n m) C X) : n=26 ∧ m=15 ∧ C=A := by
  have edge:=(OriginalOddEvenDonorTree.mem_children xp).mpr ⟨pos,small,path⟩
  rw [table,List.mem_singleton] at edge
  cases edge
  exact ⟨rfl,rfl,rfl⟩

/-- Exactly the same clock pair is forced at each of the first two
levels, even for intermediate sources outside the admitted residue. -/
theorem short_labels {w Z} (path : Walk b w Z) (short : w.length≤2) :
    w=[] ∨ w=[(26,15)] ∨ w=[(26,15),(26,15)] := by
  cases path with
  | nil => exact .inl rfl
  | cons pos small head tail =>
    obtain ⟨rfl,rfl,rfl⟩:=singleton_head positive first_edges pos small head
    cases tail with
    | nil => exact .inr (.inl rfl)
    | cons pos small head rest =>
      obtain ⟨rfl,rfl,rfl⟩:=singleton_head (by decide +kernel : 0<A₁) second_edges pos small head
      cases rest with
      | nil => exact .inr (.inr rfl)
      | cons => simp at short

private def s₁ : ℕ := 2^41*3^113
private def s₂ : ℕ := 2^82*3^87
private def s₃ : ℕ := 2^120*3^52
private def su : ℕ := 9*2^198

structure Payment (Y A C D U : ℕ) : Prop where
  positive : 0<A ∧ 0<C ∧ 0<D ∧ 0<U
  admitted : A%9=1 ∧ C%9=1 ∧ D%9=1 ∧ U%9=1
  decreases : A<Y ∧ C<A ∧ D<C
  first_block : Route (word 26 15) A Y
  second_block : Route (word 26 15) C A
  third_block : Route (word 35 3) D C
  upper_path : T^[198] U=upper Y
  paid : 196609*D≤Y ∧ 196609*U≤Y
  floor : Y<2*C

theorem progression (t : ℕ) : Payment (b+3^139*t) (A₁+s₁*t) (A₂+s₂*t) (A₃+s₃*t) (U+su*t) := by
  obtain ⟨l,m,r⟩:=lower_paths
  refine ⟨⟨Nat.add_pos_left ?_ _,Nat.add_pos_left ?_ _,Nat.add_pos_left ?_ _,Nat.add_pos_left ?_ _⟩,
    ⟨affine_admitted ?_ ?_ t,affine_admitted ?_ ?_ t,affine_admitted ?_ ?_ t,affine_admitted ?_ ?_ t⟩,
    ⟨affine_lt ?_ ?_ t,affine_lt ?_ ?_ t,affine_lt ?_ ?_ t⟩,?_,?_,?_,?_,
    ⟨affine_paid ?_ ?_ t,affine_paid ?_ ?_ t⟩,?_⟩
  all_goals try decide +kernel
  · convert lift_block l (3^113*t) using 1 <;> (try unfold s₁) <;> ring
  · convert lift_block m (2^41*3^87*t) using 1 <;> (try unfold s₁) <;> (try unfold s₂) <;> ring
  · convert lift_block r (2^82*3^52*t) using 1 <;> (try unfold s₂) <;> (try unfold s₃) <;> ring
  · rw [show U+su*t=U+2^198*(9*t) by unfold su;ring,shortcutIterate_add_pow,upper_center.1,upper_center.2]
    unfold upper;rw [Nat.mul_add,show 3^139*(9*t)=9*(3^139*t) by ring]
    have := positive;omega
  · rw [Nat.mul_add,←Nat.mul_assoc]
    exact affine_lt (by decide +kernel) (by decide +kernel) t

theorem cylinder {Y : ℕ} (near : Y ≡ b [MOD 3^139]) (scope : b≤Y) : ∃ A C D U, Payment Y A C D U := by
  obtain ⟨t,rfl⟩:=(Nat.modEq_iff_exists_eq_add scope).mp near.symm
  exact ⟨_,_,_,_,progression t⟩

/-- Clock-label preservation through the second level is enough to apply
the strict numerical obstruction to every competing physical prefix. -/
theorem Payment.short {Y A C D U Z : ℕ} {w : List (ℕ×ℕ)} (p : Payment Y A C D U)
    (actual : Walk Y w Z) (len : w.length≤2) (represented : ∃ z, Walk b w z) : Y<2*Z := by
  obtain ⟨z,base⟩:=represented
  rcases short_labels base len with rfl|rfl|rfl
  · have eq:=actual.unique (Walk.nil Y)
    have := p.positive.1;have := p.decreases.1;omega
  · have eq:=actual.unique (.cons p.positive.1 p.decreases.1 p.first_block (.nil A))
    have := p.floor;have := p.decreases.2.1;omega
  · have eq:=actual.unique (.cons p.positive.1 p.decreases.1 p.first_block
      (.cons p.positive.2.1 p.decreases.2.1 p.second_block (.nil C)))
    exact eq ▸ p.floor

#print axioms first_edges
#print axioms short_labels
#print axioms center_short
#print axioms cylinder
#print axioms Payment.short
end CollatzConjecture.OriginalIntrinsicThreeDonorDepth
