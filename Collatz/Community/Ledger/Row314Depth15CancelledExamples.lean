import Collatz.Community.Ledger.Row314Depth15CancelledReturns
import Collatz.Community.Ledger.Row314RationalLoopPowers

set_option maxRecDepth 100000
set_option maxHeartbeats 150000000
set_option exponentiation.threshold 4096

namespace CollatzConjecture.Row314Depth15CancelledExamples

open Function
open Row314ResidualBuyerRank (Source)
open Row314Depth15ExpandingReturns (index signedBase)
open Row314Depth15CancelledReturns (no_source_of_cancelled_returns offset shiftedCenter)
open Row314BatchRationalReturns (Returns)
open Row314Depth15ReverseSquareContacts (physical)
open Row314RationalLoopPowers (repeated)

abbrev residue1 : ℕ := 2^1210-offset 1660 206 17 3
abbrev indexParameter1 (z : ℕ) := residue1+2^1210*z
abbrev parent1 (z : ℕ) := physical (indexParameter1 z)
abbrev signedAnchor1 : ℤ := (physical 0:ℤ)-184884258895036416*(offset 1660 206 17 3:ℤ)

theorem no_source1 (z : ℕ) : ¬Source (index (indexParameter1 z)) := by
  have lo : (Returns 1 (signedBase 1660) 238 3 2) := by decide +kernel
  have hi : (Returns 1 (9*signedBase 1660-1) 230 3 2) := by decide +kernel
  have lo' : (Returns 1 (signedBase (shiftedCenter 1660 206 17 2)) 1090 1 1) := by decide +kernel
  have hi' : (Returns 1 (9*signedBase (shiftedCenter 1660 206 17 2)-1) 1239 1 1) := by decide +kernel
  have fit : shiftedCenter 1660 206 17 2≤2^1207*2^2*(z+1) :=
    (by decide +kernel : shiftedCenter 1660 206 17 2≤2^1207*2^2).trans
      (Nat.le_mul_of_pos_right _ (Nat.succ_pos z))
  have paid : ¬Source (index (2^1207*2^3*(z+1)-offset 1660 206 17 3)) :=
    no_source_of_cancelled_returns (repeated lo 1) (repeated hi 1)
      (repeated lo' 2) (repeated hi' 2) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (Nat.succ_pos z) fit
  have addr : indexParameter1 z=2^1207*2^3*(z+1)-offset 1660 206 17 3 := by
    unfold indexParameter1 residue1
    rw [←pow_add,show 1207+3=1210 by decide,Nat.mul_add,Nat.mul_one,Nat.add_comm _ (2^1210*z)]
    exact (Nat.add_sub_assoc
      (by decide +kernel : offset 1660 206 17 3≤2^1210) _).symm
  rwa [addr]

theorem residue1_small : residue1<2^1210 := by decide +kernel

theorem signed_address1 (z : ℕ) :
    (parent1 z:ℤ)=signedAnchor1+(184884258895036416:ℤ)*2^1210*(z+1) := by
  unfold parent1 indexParameter1 residue1 signedAnchor1 physical
  rw [Nat.cast_add,Nat.cast_mul,Nat.cast_add,Nat.cast_sub
    (by decide +kernel : offset 1660 206 17 3≤2^1210),Nat.cast_mul]
  push_cast
  ring

theorem signed_tail1 :
    (shortcutRationalNumeratorStep 1)^[1242] signedAnchor1=-1 ∧
    (shortcutRationalNumeratorStep 1)^[1242] (9*signedAnchor1-1)=-1 ∧
    shortcutRationalOddCount 1 1242 signedAnchor1=668 ∧
    shortcutRationalOddCount 1 1242 (9*signedAnchor1-1)=611 := by decide +kernel

#print axioms no_source1
#print axioms signed_tail1

abbrev residue2 : ℕ := 2^1249-offset 62 220 38 11
abbrev indexParameter2 (z : ℕ) := residue2+2^1249*z
abbrev parent2 (z : ℕ) := physical (indexParameter2 z)
abbrev signedAnchor2 : ℤ := (physical 0:ℤ)-184884258895036416*(offset 62 220 38 11:ℤ)

theorem no_source2 (z : ℕ) : ¬Source (index (indexParameter2 z)) := by
  have lo : (Returns 1 (signedBase 62) 204 11 7) := by decide +kernel
  have hi : (Returns 1 (9*signedBase 62-1) 252 11 7) := by decide +kernel
  have lo' : (Returns 1 (signedBase (shiftedCenter 62 220 38 7)) 1270 1 1) := by decide +kernel
  have hi' : (Returns 1 (9*signedBase (shiftedCenter 62 220 38 7)-1) 1205 1 1) := by decide +kernel
  have fit : shiftedCenter 62 220 38 7≤2^1238*2^7*(z+1) :=
    (by decide +kernel : shiftedCenter 62 220 38 7≤2^1238*2^7).trans
      (Nat.le_mul_of_pos_right _ (Nat.succ_pos z))
  have paid : ¬Source (index (2^1238*2^11*(z+1)-offset 62 220 38 11)) :=
    no_source_of_cancelled_returns (repeated lo 1) (repeated hi 1)
      (repeated lo' 7) (repeated hi' 7) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (Nat.succ_pos z) fit
  have addr : indexParameter2 z=2^1238*2^11*(z+1)-offset 62 220 38 11 := by
    unfold indexParameter2 residue2
    rw [←pow_add,show 1238+11=1249 by decide,Nat.mul_add,Nat.mul_one,Nat.add_comm _ (2^1249*z)]
    exact (Nat.add_sub_assoc
      (by decide +kernel : offset 62 220 38 11≤2^1249) _).symm
  rwa [addr]

theorem residue2_small : residue2<2^1249 := by decide +kernel

theorem signed_address2 (z : ℕ) :
    (parent2 z:ℤ)=signedAnchor2+(184884258895036416:ℤ)*2^1249*(z+1) := by
  unfold parent2 indexParameter2 residue2 signedAnchor2 physical
  rw [Nat.cast_add,Nat.cast_mul,Nat.cast_add,Nat.cast_sub
    (by decide +kernel : offset 62 220 38 11≤2^1249),Nat.cast_mul]
  push_cast
  ring

theorem signed_tail2 :
    (shortcutRationalNumeratorStep 1)^[1281] signedAnchor2=-1 ∧
    (shortcutRationalNumeratorStep 1)^[1281] (9*signedAnchor2-1)=-1 ∧
    shortcutRationalOddCount 1 1281 signedAnchor2=623 ∧
    shortcutRationalOddCount 1 1281 (9*signedAnchor2-1)=645 := by decide +kernel

#print axioms no_source2
#print axioms signed_tail2

end CollatzConjecture.Row314Depth15CancelledExamples
