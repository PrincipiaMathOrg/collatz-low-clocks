import Collatz.Community.Ledger.TriplingPositivePoleOriginalRequest
import Collatz.Community.Ledger.TriplingPositivePoleSourcePrecision

/-! Actual original support on the positive-pole source families.
The literal accepted request and inclusive horizon are used at the unchanged S.
This makes no two-arm comparison or rank-closure claim. -/
namespace CollatzConjecture.TriplingPositivePoleActualSupport
open Function TriplingBinarySurvivalRays TriplingSurvivingSourceTransfer
open TriplingMersenneSupport TriplingPositivePoleOriginalRequest

set_option maxRecDepth 4096
set_option maxHeartbeats 600000

/-- Cofinal source parameters fund the literal original request. -/
theorem cofinal_original_support {H P w s a A : ℕ}
    (large : 96 ≤ H) (enough : 11 ≤ P) (short : P ≤ H)
    (positive : 0<w) (phase : 3^(H+2)*w ≡ 1 [MOD 2^P]) (odd : Odd s)
    (base : 2^H*w=243*(9237+8192*a)+17)
    (stride : 2^(H+P)*s=243*8192*A) :
    ∀ N,∃ v,N ≤ v ∧ S (1330138+1179648*(a+A*v)) := by
  let useAt : ℕ → ℕ → Prop := fun n c =>
    ∃ t,n=561151+497664*t ∧ c=1330138+1179648*t
  have record : ∀ t,useAt (561151+497664*t) (1330138+1179648*t) :=
    fun t => ⟨t,rfl,rfl⟩
  intro N
  obtain ⟨v,hv,live,_⟩ := TriplingPositivePoleSourcePrecision.cofinal_row8677
    record large enough short positive phase odd base stride N
  exact ⟨v,hv,original_support _ live⟩

/-- The resulting actual parents themselves are unbounded. -/
theorem unbounded_original_support {H P w s a A : ℕ}
    (large : 96 ≤ H) (enough : 11 ≤ P) (short : P ≤ H)
    (positive : 0<w) (phase : 3^(H+2)*w ≡ 1 [MOD 2^P]) (odd : Odd s)
    (base : 2^H*w=243*(9237+8192*a)+17)
    (stride : 2^(H+P)*s=243*8192*A) :
    ∀ N,∃ B,N ≤ B ∧ S B := by
  have sp : 0<s := by obtain ⟨t,ht⟩ := odd; omega
  have product : 0<2^(H+P)*s := Nat.mul_pos (by positivity) sp
  have ap : 1≤A := by omega
  intro N
  obtain ⟨v,hv,live⟩ := cofinal_original_support large enough short positive phase odd base stride N
  refine ⟨1330138+1179648*(a+A*v),?_,live⟩
  have av : v≤A*v := by simpa using Nat.mul_le_mul_right v ap
  omega

/-- Every compatible original index has cofinal actual-S witnesses in each
finer ternary progression, at the same height and chosen shadow precision. -/
theorem cofinal_ternary_ray {H P k w : ℕ}
    (large : 96 ≤ H) (enough : 11 ≤ P) (short : P ≤ H)
    (shape : 17+243*k=2^H*w)
    (phase : 3^(H+2)*w ≡ 1 [MOD 2^P]) (m : ℕ) :
    ∀ N,∃ v,N ≤ v ∧ S (10+144*(k+2^(H+P)*3^m*v)) := by
  have positive : 0<w := by
    by_contra h
    have : w=0 := by omega
    simp [this] at shape
  obtain ⟨a,ka,_⟩ := original_coordinates (by omega : 23≤H) shape
  let A := 2^(H+P-13)*3^m
  have scale : 2^(H+P)=8192*2^(H+P-13) := by
    calc
      2^(H+P)=2^(13+(H+P-13)) := by congr 1; omega
      _=8192*2^(H+P-13) := by rw [pow_add]; norm_num
  have stride : 2^(H+P)*3^(m+5)=243*8192*A := by
    dsimp [A]
    rw [scale,pow_add]
    norm_num
    ring
  have base : 2^H*w=243*(9237+8192*a)+17 := by rw [←shape,ka]; ring
  have odd : Odd (3^(m+5) : ℕ) := (show Odd (3:ℕ) by decide).pow
  intro N
  obtain ⟨v,hv,live⟩ := cofinal_original_support large enough short positive phase odd base stride N
  refine ⟨v,hv,?_⟩
  have parent : 10+144*(k+2^(H+P)*3^m*v)=1330138+1179648*(a+A*v) := by
    rw [ka,scale]
    dsimp [A]
    ring
  rw [parent]
  exact live

/-- An explicit nonvacuous positive-pole family in the actual S.  The height is
96 and the independent precision is78; any finer ternary stride is retained. -/
theorem height96_precision78_actual (m : ℕ) :
    ∀ N,∃ v,N ≤ v ∧ S (10+144*
      (9299343978076689785603392830807530723457376706061333+2^174*3^m*v)) := by
  simpa only [show (96:ℕ)+78=174 by decide] using
    (cofinal_ternary_ray (H:=96) (P:=78)
      (k:=9299343978076689785603392830807530723457376706061333)
      (w:=28521936076275769905532601)
      (by decide) (by decide) (by decide) (by decide) (by decide) m)

/-- The preceding literal family has arbitrarily large actual original parents. -/
theorem unbounded_actual_support : ∀ N,∃ B,N ≤ B ∧ S B := by
  intro N
  obtain ⟨v,hv,live⟩ := height96_precision78_actual 0 N
  refine ⟨10+144*(9299343978076689785603392830807530723457376706061333+
    2^174*3^0*v),?_,live⟩
  have av : v≤2^174*3^0*v := by
    have one : (1:ℕ)≤2^174*3^0 := by decide
    simpa using Nat.mul_le_mul_right v one
  omega

#print axioms cofinal_original_support
#print axioms unbounded_original_support
#print axioms cofinal_ternary_ray
#print axioms height96_precision78_actual
#print axioms unbounded_actual_support
end CollatzConjecture.TriplingPositivePoleActualSupport
