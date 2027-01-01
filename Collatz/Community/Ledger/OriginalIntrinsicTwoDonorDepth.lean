import Collatz.Community.Ledger.OriginalOddEvenDonorMinimum
import Collatz.Community.Ledger.OriginalSignedWallExitTerminalClass

/-! # A terminal center at which the lower arm needs two ordinary blocks

Its first donor is the absolute least among every positive single odd
block followed by a halving tail, with no clock cap or admission test.
A second such block funds the lower component. A separate ordinary
135-step ancestor funds the upper component on the same ternary cylinder.
-/
namespace CollatzConjecture.OriginalIntrinsicTwoDonorDepth

open Function
open OriginalPositiveCenterTwoBlock (word)
open OriginalPositiveCenterTwoBlockBarrier (block_iff)
open OriginalOddEvenDonorMinimum (accepts accepts_iff)
open OriginalSignedWallExitIteration (grade)
open OriginalSinglePairReduction (upper)
open TriplingPhysicalBitHorizonWords (Route)
open private grade_centers from Collatz.Community.Ledger.OriginalGradeTwoInverseBarrier
open private grade_of_class from Collatz.Community.Ledger.OriginalSignedWallExitTerminalClass
local notation "T" => shortcutStep

def b : ℕ := 31333520409468597401378582712019024125400998129185999359
def A₁ : ℕ := 3216345634213862084679541534190217313554710611682656255
def A₂ : ℕ := 134188385590405302834314182853083227095178848239615
def U : ℕ := 71498494737021104094762105627489855052328072118271

theorem positive : 0<b := by decide +kernel
theorem unit : ¬3∣b := by decide +kernel

theorem location : b%27=1 ∧ b%2^30=328092159 := by decide +kernel

theorem grade_two : grade b=2 :=
  grade_of_class (s:=3) le_rfl (grade_centers (.inl rfl)) (by decide +kernel : b ≡ 1 [MOD 3^3])

theorem first_center : Route (word 21 9) A₁ b :=
  block_iff.mpr ⟨1533673112017565767612238661856754929330210977403,
    by decide +kernel,by decide +kernel,by decide +kernel⟩

theorem second_center : Route (word 30 3) A₂ A₁ :=
  block_iff.mpr ⟨124972672751550844716200775330032433471809,
    by decide +kernel,by decide +kernel,by decide +kernel⟩

/-- Computation is finite by the published square bound and exact
per-tail minimum, which cover all possible pairs of clocks. -/
theorem reject_below_first : accepts false (A₁-1) b=false := by decide +kernel

/-- The first chosen donor attains the minimum among all unrestricted
positive ordinary odd-prefix/halving-tail sources at this center. -/
theorem minimum {C n m : ℕ} (cp : 0<C) (path : Route (word n m) C b) : A₁≤C := by
  by_contra! bad
  have yes:=(accepts_iff false (A₁-1) positive).mpr
    ⟨C,cp,by omega,by simp,n,m,path⟩
  rw [reject_below_first] at yes
  contradiction

/-- The least source has exactly these clocks, even without admission
or a prior time bound on the competing word. -/
theorem unique_first {n m : ℕ} (path : Route (word n m) A₁ b) : n=21 ∧ m=9 := by
  have range:=OriginalOddEvenDonorMinimum.in_range positive (L:=A₁) le_rfl path
  have phase : A₁%3=1 := by decide +kernel
  rcases OriginalOddEvenDonorMinimum.minimum path with ⟨hn,ha⟩|⟨_,impossible⟩
  · have table : ∀ j : Fin (OriginalOddEvenDonorMinimum.tails A₁ b),
        OriginalOddEvenDonorMinimum.least j.val b=A₁ → j.val=9 := by decide +kernel
    have em : m=9 := table ⟨m,range⟩ ha.symm
    exact ⟨hn.trans (em ▸ (by decide +kernel : OriginalOddEvenDonorMinimum.height 9 b=21)),em⟩
  · omega

private theorem rejects_smaller (L : ℕ) (small : L<A₁) : accepts false L b=false := by
  cases h:accepts false L b with
  | false => rfl
  | true =>
    obtain ⟨C,cp,lo,_,n,m,path⟩:=(accepts_iff false L positive).mp h
    exact False.elim ((Nat.not_lt_of_ge (minimum cp path)) (lo.trans_lt small))

theorem reject_ten : accepts false (b/10) b=false :=
  rejects_smaller _ (by decide +kernel)

theorem reject : accepts false (b/98304) b=false :=
  rejects_smaller _ (by decide +kernel)

/-- The homogeneous coefficient of the two composed lower blocks. -/
theorem lower_rate : 196609*2^63<3^51 := by decide +kernel

/-- The independent upper route burns 99 ternary digits in 135 steps. -/
theorem upper_center : T^[135] U=upper b ∧ shortcutSlope 135 U=3^99 := by decide +kernel

private theorem lift_block {n m A X : ℕ} (path : Route (word n m) A X) (s : ℕ) :
    Route (word n m) (A+2^(n+m)*s) (X+3^n*s) := by
  obtain ⟨v,vp,left,right⟩:=block_iff.mp path
  refine block_iff.mpr ⟨v+2^m*s,Nat.add_pos_left vp _,?_,?_⟩
  · calc A+2^(n+m)*s+1=A+1+2^(n+m)*s := by omega
         _=_ := by rw [left,pow_add];ring
  · calc 3^n*(v+2^m*s)=3^n*v+3^n*(2^m*s) := Nat.mul_add ..
         _=_ := by rw [right];ring

private def aStride : ℕ := 2^30*3^78
private def cStride : ℕ := 2^63*3^48
private def uStride : ℕ := 9*2^135

private theorem affine_admitted {a s : ℕ} (phase : a%9=1) (stride : 9∣s) (t : ℕ) :
    (a+s*t)%9=1 := by
  obtain ⟨z,rfl⟩:=stride
  rw [Nat.mul_assoc,Nat.add_mul_mod_self_left];exact phase

private theorem affine_lt {a x s q : ℕ} (base : a<x) (slope : s≤q) (t : ℕ) :
    a+s*t<x+q*t := Nat.add_lt_add_of_lt_of_le base (Nat.mul_le_mul_right _ slope)

private theorem affine_paid {a x s q : ℕ} (base : 196609*a≤x) (slope : 196609*s≤q) (t : ℕ) :
    196609*(a+s*t)≤x+q*t := by
  rw [Nat.mul_add,←Nat.mul_assoc]
  exact Nat.add_le_add base (Nat.mul_le_mul_right _ slope)

structure Payment (Y A C U : ℕ) : Prop where
  middle_pos : 0<A
  middle_admitted : A%9=1
  middle_smaller : A<Y
  lower_pos : 0<C
  lower_admitted : C%9=1
  lower_smaller : C<A
  first_block : Route (word 21 9) A Y
  second_block : Route (word 30 3) C A
  lower_paid : 196609*C≤Y
  upper_pos : 0<U
  upper_admitted : U%9=1
  upper_paid : 196609*U≤Y
  upper_path : T^[135] U=upper Y
  middle_floor : Y<10*A

/-- Both lower blocks and the independent upper word lift throughout
one ternary progression. All three selected representatives are admitted. -/
theorem progression (t : ℕ) : Payment (b+3^99*t) (A₁+aStride*t) (A₂+cStride*t) (U+uStride*t) := by
  refine ⟨Nat.add_pos_left (by decide +kernel) _,affine_admitted (by decide +kernel) (by decide +kernel) t,
    affine_lt (by decide +kernel) (by decide +kernel) t,Nat.add_pos_left (by decide +kernel) _,
    affine_admitted (by decide +kernel) (by decide +kernel) t,affine_lt (by decide +kernel) (by decide +kernel) t,
    ?_,?_,affine_paid (by decide +kernel) (by decide +kernel) t,Nat.add_pos_left (by decide +kernel) _,
    affine_admitted (by decide +kernel) (by decide +kernel) t,affine_paid (by decide +kernel) (by decide +kernel) t,
    ?_,?_⟩
  · convert lift_block first_center (3^78*t) using 1 <;> (try unfold aStride) <;> ring
  · convert lift_block second_center (2^30*3^48*t) using 1 <;> (try unfold aStride) <;> (try unfold cStride) <;> ring
  · rw [show U+uStride*t=U+2^135*(9*t) by unfold uStride;ring,shortcutIterate_add_pow,
      upper_center.1,upper_center.2]
    change 9*b-1+3^99*(9*t)=9*(b+3^99*t)-1
    rw [Nat.mul_add,show 3^99*(9*t)=9*(3^99*t) by ring]
    have := positive;omega
  · rw [Nat.mul_add,←Nat.mul_assoc]
    exact affine_lt (by decide +kernel) (by decide +kernel) t

theorem cylinder99 {Y : ℕ} (near : Y ≡ b [MOD 3^99]) (scope : b≤Y) :
    ∃ A C U, Payment Y A C U := by
  obtain ⟨t,rfl⟩:=(Nat.modEq_iff_exists_eq_add scope).mp near.symm
  exact ⟨_,_,_,progression t⟩

theorem cylinder {Y : ℕ} (near : Y ≡ b [MOD 3^101]) (scope : b≤Y) :
    ∃ A C U, Payment Y A C U := cylinder99 (near.of_dvd (pow_dvd_pow 3 (by decide))) scope

#print axioms minimum
#print axioms unique_first
#print axioms reject_ten
#print axioms cylinder
end CollatzConjecture.OriginalIntrinsicTwoDonorDepth
