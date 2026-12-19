import Collatz.Community.Ledger.TriplingPositiveGermTables

/-! Verified mixed profile rows for clock three. -/

namespace CollatzConjecture.MixedFreeProfiles.Frontier
open CollatzConjecture.MixedFreeProfiles
set_option maxRecDepth 100000
set_option maxHeartbeats 32000000

/-- Physical (g,d,D)=(3,0,3), ternary cofactor t=0. -/
def profile_3_0_3 : Profile := ⟨308,8,27,91⟩
private theorem table_3_0_3_0 : (List.range' 0 822).all (checkY profile_3_0_3) = true := by decide +kernel

theorem noAligned_3_0_3 (y k r e : Nat)
    (small : rate profile_3_0_3*y < profile_3_0_3.height*profile_3_0_3.numerator*cap y) :
    ¬ Possible profile_3_0_3 y (orbit k ⟨y,1,1⟩) (2^r) e (3^e) := by
  apply table_sound profile_3_0_3 822 (by decide) (by decide) _ y k r e small
  apply List.all_eq_true.mpr
  intro x hx
  have h := List.mem_range.mp hx
  exact List.all_eq_true.mp table_3_0_3_0 x (List.mem_range'_1.mpr ⟨by omega,by omega⟩)

/-- Physical (g,d,D)=(3,1,3), ternary cofactor t=0. -/
def profile_3_1_3 : Profile := ⟨200,16,27,118⟩
private theorem table_3_1_3_0 : (List.range' 0 1067).all (checkY profile_3_1_3) = true := by decide +kernel

theorem noAligned_3_1_3 (y k r e : Nat)
    (small : rate profile_3_1_3*y < profile_3_1_3.height*profile_3_1_3.numerator*cap y) :
    ¬ Possible profile_3_1_3 y (orbit k ⟨y,1,1⟩) (2^r) e (3^e) := by
  apply table_sound profile_3_1_3 1067 (by decide) (by decide) _ y k r e small
  apply List.all_eq_true.mpr
  intro x hx
  have h := List.mem_range.mp hx
  exact List.all_eq_true.mp table_3_1_3_0 x (List.mem_range'_1.mpr ⟨by omega,by omega⟩)

/-- Physical (g,d,D)=(3,1,4), ternary cofactor t=0. -/
def profile_3_1_4 : Profile := ⟨416,16,81,82⟩
private theorem table_3_1_4_0 : (List.range' 0 740).all (checkY profile_3_1_4) = true := by decide +kernel

theorem noAligned_3_1_4 (y k r e : Nat)
    (small : rate profile_3_1_4*y < profile_3_1_4.height*profile_3_1_4.numerator*cap y) :
    ¬ Possible profile_3_1_4 y (orbit k ⟨y,1,1⟩) (2^r) e (3^e) := by
  apply table_sound profile_3_1_4 740 (by decide) (by decide) _ y k r e small
  apply List.all_eq_true.mpr
  intro x hx
  have h := List.mem_range.mp hx
  exact List.all_eq_true.mp table_3_1_4_0 x (List.mem_range'_1.mpr ⟨by omega,by omega⟩)

/-- Physical (g,d,D)=(3,2,4), ternary cofactor t=0. -/
def profile_3_2_4 : Profile := ⟨254,32,81,100⟩
private theorem table_3_2_4_0 : (List.range' 0 904).all (checkY profile_3_2_4) = true := by decide +kernel

theorem noAligned_3_2_4 (y k r e : Nat)
    (small : rate profile_3_2_4*y < profile_3_2_4.height*profile_3_2_4.numerator*cap y) :
    ¬ Possible profile_3_2_4 y (orbit k ⟨y,1,1⟩) (2^r) e (3^e) := by
  apply table_sound profile_3_2_4 904 (by decide) (by decide) _ y k r e small
  apply List.all_eq_true.mpr
  intro x hx
  have h := List.mem_range.mp hx
  exact List.all_eq_true.mp table_3_2_4_0 x (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
end CollatzConjecture.MixedFreeProfiles.Frontier

namespace CollatzConjecture.MixedFreeProfiles.Frontier
open CollatzConjecture.MixedFreeProfiles
set_option maxRecDepth 100000
set_option maxHeartbeats 32000000

/-- Physical (g,d,D)=(3,2,5), ternary cofactor t=0. -/
def profile_3_2_5 : Profile := ⟨3494,32,243,460⟩
private theorem table_3_2_5_0 : (List.range' 0 2048).all (Extended.checkY profile_3_2_5) = true := by decide +kernel
private theorem table_3_2_5_2048 : (List.range' 2048 2048).all (Extended.checkY profile_3_2_5) = true := by decide +kernel
private theorem table_3_2_5_4096 : (List.range' 4096 46).all (Extended.checkY profile_3_2_5) = true := by decide +kernel

theorem noAligned_3_2_5 (y k r e : Nat)
    (small : rate profile_3_2_5*y < profile_3_2_5.height*profile_3_2_5.numerator*cap y) :
    ¬ Possible profile_3_2_5 y (orbit k ⟨y,1,1⟩) (2^r) e (3^e) := by
  apply Extended.table_sound profile_3_2_5 4142 (by decide) (by decide) _ y k r e small
  apply List.all_eq_true.mpr
  intro x hx
  have h := List.mem_range.mp hx
  by_cases hx2048 : x < 2048
  · exact List.all_eq_true.mp table_3_2_5_0 x (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases hx4096 : x < 4096
  · exact List.all_eq_true.mp table_3_2_5_2048 x (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  exact List.all_eq_true.mp table_3_2_5_4096 x (List.mem_range'_1.mpr ⟨by omega,by omega⟩)

/-- Physical (g,d,D)=(3,3,5), ternary cofactor t=0. -/
def profile_3_3_5 : Profile := ⟨1064,64,243,280⟩
private theorem table_3_3_5_0 : (List.range' 0 2048).all (Extended.checkY profile_3_3_5) = true := by decide +kernel
private theorem table_3_3_5_2048 : (List.range' 2048 475).all (Extended.checkY profile_3_3_5) = true := by decide +kernel

theorem noAligned_3_3_5 (y k r e : Nat)
    (small : rate profile_3_3_5*y < profile_3_3_5.height*profile_3_3_5.numerator*cap y) :
    ¬ Possible profile_3_3_5 y (orbit k ⟨y,1,1⟩) (2^r) e (3^e) := by
  apply Extended.table_sound profile_3_3_5 2523 (by decide) (by decide) _ y k r e small
  apply List.all_eq_true.mpr
  intro x hx
  have h := List.mem_range.mp hx
  by_cases hx2048 : x < 2048
  · exact List.all_eq_true.mp table_3_3_5_0 x (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  exact List.all_eq_true.mp table_3_3_5_2048 x (List.mem_range'_1.mpr ⟨by omega,by omega⟩)

/-- Physical (g,d,D)=(3,3,6), ternary cofactor t=0. -/
def profile_3_3_6 : Profile := ⟨1550,64,729,136⟩
private theorem table_3_3_6_0 : (List.range' 0 1225).all (Extended.checkY profile_3_3_6) = true := by decide +kernel

theorem noAligned_3_3_6 (y k r e : Nat)
    (small : rate profile_3_3_6*y < profile_3_3_6.height*profile_3_3_6.numerator*cap y) :
    ¬ Possible profile_3_3_6 y (orbit k ⟨y,1,1⟩) (2^r) e (3^e) := by
  apply Extended.table_sound profile_3_3_6 1225 (by decide) (by decide) _ y k r e small
  apply List.all_eq_true.mpr
  intro x hx
  have h := List.mem_range.mp hx
  exact List.all_eq_true.mp table_3_3_6_0 x (List.mem_range'_1.mpr ⟨by omega,by omega⟩)

/-- Physical (g,d,D)=(3,4,6), ternary cofactor t=1. -/
def profile_3_4_6 : Profile := ⟨17588,128,729,3088⟩
private theorem table_3_4_6_0 : (List.range' 0 2048).all (Extended.checkY profile_3_4_6) = true := by decide +kernel
private theorem table_3_4_6_2048 : (List.range' 2048 2048).all (Extended.checkY profile_3_4_6) = true := by decide +kernel
private theorem table_3_4_6_4096 : (List.range' 4096 2048).all (Extended.checkY profile_3_4_6) = true := by decide +kernel
private theorem table_3_4_6_6144 : (List.range' 6144 2048).all (Extended.checkY profile_3_4_6) = true := by decide +kernel
private theorem table_3_4_6_8192 : (List.range' 8192 2048).all (Extended.checkY profile_3_4_6) = true := by decide +kernel
private theorem table_3_4_6_10240 : (List.range' 10240 2048).all (Extended.checkY profile_3_4_6) = true := by decide +kernel
private theorem table_3_4_6_12288 : (List.range' 12288 2048).all (Extended.checkY profile_3_4_6) = true := by decide +kernel
private theorem table_3_4_6_14336 : (List.range' 14336 2048).all (Extended.checkY profile_3_4_6) = true := by decide +kernel
private theorem table_3_4_6_16384 : (List.range' 16384 2048).all (Extended.checkY profile_3_4_6) = true := by decide +kernel
private theorem table_3_4_6_18432 : (List.range' 18432 2048).all (Extended.checkY profile_3_4_6) = true := by decide +kernel
private theorem table_3_4_6_20480 : (List.range' 20480 2048).all (Extended.checkY profile_3_4_6) = true := by decide +kernel
private theorem table_3_4_6_22528 : (List.range' 22528 2048).all (Extended.checkY profile_3_4_6) = true := by decide +kernel
private theorem table_3_4_6_24576 : (List.range' 24576 2048).all (Extended.checkY profile_3_4_6) = true := by decide +kernel
private theorem table_3_4_6_26624 : (List.range' 26624 1170).all (Extended.checkY profile_3_4_6) = true := by decide +kernel

theorem noAligned_3_4_6 (y k r e : Nat)
    (small : rate profile_3_4_6*y < profile_3_4_6.height*profile_3_4_6.numerator*cap y) :
    ¬ Possible profile_3_4_6 y (orbit k ⟨y,1,1⟩) (2^r) e (3^e) := by
  apply Extended.table_sound profile_3_4_6 27794 (by decide) (by decide) _ y k r e small
  apply List.all_eq_true.mpr
  intro x hx
  have h := List.mem_range.mp hx
  by_cases hx2048 : x < 2048
  · exact List.all_eq_true.mp table_3_4_6_0 x (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases hx4096 : x < 4096
  · exact List.all_eq_true.mp table_3_4_6_2048 x (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases hx6144 : x < 6144
  · exact List.all_eq_true.mp table_3_4_6_4096 x (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases hx8192 : x < 8192
  · exact List.all_eq_true.mp table_3_4_6_6144 x (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases hx10240 : x < 10240
  · exact List.all_eq_true.mp table_3_4_6_8192 x (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases hx12288 : x < 12288
  · exact List.all_eq_true.mp table_3_4_6_10240 x (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases hx14336 : x < 14336
  · exact List.all_eq_true.mp table_3_4_6_12288 x (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases hx16384 : x < 16384
  · exact List.all_eq_true.mp table_3_4_6_14336 x (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases hx18432 : x < 18432
  · exact List.all_eq_true.mp table_3_4_6_16384 x (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases hx20480 : x < 20480
  · exact List.all_eq_true.mp table_3_4_6_18432 x (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases hx22528 : x < 22528
  · exact List.all_eq_true.mp table_3_4_6_20480 x (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases hx24576 : x < 24576
  · exact List.all_eq_true.mp table_3_4_6_22528 x (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases hx26624 : x < 26624
  · exact List.all_eq_true.mp table_3_4_6_24576 x (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  exact List.all_eq_true.mp table_3_4_6_26624 x (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
end CollatzConjecture.MixedFreeProfiles.Frontier

namespace CollatzConjecture.MixedFreeProfiles.Frontier
open CollatzConjecture.MixedFreeProfiles
set_option maxRecDepth 100000
set_option maxHeartbeats 32000000

/-- Physical (g,d,D)=(3,4,7), ternary cofactor t=0. -/
def profile_3_4_7 : Profile := ⟨38000,128,2187,2224⟩
private theorem table_3_4_7_0 : (List.range' 0 2048).all (checkY profile_3_4_7) = true := by decide +kernel
private theorem table_3_4_7_2048 : (List.range' 2048 2048).all (checkY profile_3_4_7) = true := by decide +kernel
private theorem table_3_4_7_4096 : (List.range' 4096 2048).all (checkY profile_3_4_7) = true := by decide +kernel
private theorem table_3_4_7_6144 : (List.range' 6144 2048).all (checkY profile_3_4_7) = true := by decide +kernel
private theorem table_3_4_7_8192 : (List.range' 8192 2048).all (checkY profile_3_4_7) = true := by decide +kernel
private theorem table_3_4_7_10240 : (List.range' 10240 2048).all (checkY profile_3_4_7) = true := by decide +kernel
private theorem table_3_4_7_12288 : (List.range' 12288 2048).all (checkY profile_3_4_7) = true := by decide +kernel
private theorem table_3_4_7_14336 : (List.range' 14336 2048).all (checkY profile_3_4_7) = true := by decide +kernel
private theorem table_3_4_7_16384 : (List.range' 16384 2048).all (checkY profile_3_4_7) = true := by decide +kernel
private theorem table_3_4_7_18432 : (List.range' 18432 1585).all (checkY profile_3_4_7) = true := by decide +kernel

theorem noAligned_3_4_7 (y k r e : Nat)
    (small : rate profile_3_4_7*y < profile_3_4_7.height*profile_3_4_7.numerator*cap y) :
    ¬ Possible profile_3_4_7 y (orbit k ⟨y,1,1⟩) (2^r) e (3^e) := by
  apply table_sound profile_3_4_7 20017 (by decide) (by decide) _ y k r e small
  apply List.all_eq_true.mpr
  intro x hx
  have h := List.mem_range.mp hx
  by_cases hx2048 : x < 2048
  · exact List.all_eq_true.mp table_3_4_7_0 x (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases hx4096 : x < 4096
  · exact List.all_eq_true.mp table_3_4_7_2048 x (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases hx6144 : x < 6144
  · exact List.all_eq_true.mp table_3_4_7_4096 x (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases hx8192 : x < 8192
  · exact List.all_eq_true.mp table_3_4_7_6144 x (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases hx10240 : x < 10240
  · exact List.all_eq_true.mp table_3_4_7_8192 x (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases hx12288 : x < 12288
  · exact List.all_eq_true.mp table_3_4_7_10240 x (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases hx14336 : x < 14336
  · exact List.all_eq_true.mp table_3_4_7_12288 x (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases hx16384 : x < 16384
  · exact List.all_eq_true.mp table_3_4_7_14336 x (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases hx18432 : x < 18432
  · exact List.all_eq_true.mp table_3_4_7_16384 x (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  exact List.all_eq_true.mp table_3_4_7_18432 x (List.mem_range'_1.mpr ⟨by omega,by omega⟩)

/-- Physical (g,d,D)=(3,5,7), ternary cofactor t=0. -/
def profile_3_5_7 : Profile := ⟨3008,256,2187,352⟩
private theorem table_3_5_7_0 : (List.range' 0 2048).all (checkY profile_3_5_7) = true := by decide +kernel
private theorem table_3_5_7_2048 : (List.range' 2048 1121).all (checkY profile_3_5_7) = true := by decide +kernel

theorem noAligned_3_5_7 (y k r e : Nat)
    (small : rate profile_3_5_7*y < profile_3_5_7.height*profile_3_5_7.numerator*cap y) :
    ¬ Possible profile_3_5_7 y (orbit k ⟨y,1,1⟩) (2^r) e (3^e) := by
  apply table_sound profile_3_5_7 3169 (by decide) (by decide) _ y k r e small
  apply List.all_eq_true.mpr
  intro x hx
  have h := List.mem_range.mp hx
  by_cases hx2048 : x < 2048
  · exact List.all_eq_true.mp table_3_5_7_0 x (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  exact List.all_eq_true.mp table_3_5_7_2048 x (List.mem_range'_1.mpr ⟨by omega,by omega⟩)

/-- Physical (g,d,D)=(3,5,8), ternary cofactor t=0. -/
def profile_3_5_8 : Profile := ⟨112358,256,6561,4384⟩
private theorem table_3_5_8_0 : (List.range' 0 2048).all (checkY profile_3_5_8) = true := by decide +kernel
private theorem table_3_5_8_2048 : (List.range' 2048 2048).all (checkY profile_3_5_8) = true := by decide +kernel
private theorem table_3_5_8_4096 : (List.range' 4096 2048).all (checkY profile_3_5_8) = true := by decide +kernel
private theorem table_3_5_8_6144 : (List.range' 6144 2048).all (checkY profile_3_5_8) = true := by decide +kernel
private theorem table_3_5_8_8192 : (List.range' 8192 2048).all (checkY profile_3_5_8) = true := by decide +kernel
private theorem table_3_5_8_10240 : (List.range' 10240 2048).all (checkY profile_3_5_8) = true := by decide +kernel
private theorem table_3_5_8_12288 : (List.range' 12288 2048).all (checkY profile_3_5_8) = true := by decide +kernel
private theorem table_3_5_8_14336 : (List.range' 14336 2048).all (checkY profile_3_5_8) = true := by decide +kernel
private theorem table_3_5_8_16384 : (List.range' 16384 2048).all (checkY profile_3_5_8) = true := by decide +kernel
private theorem table_3_5_8_18432 : (List.range' 18432 2048).all (checkY profile_3_5_8) = true := by decide +kernel
private theorem table_3_5_8_20480 : (List.range' 20480 2048).all (checkY profile_3_5_8) = true := by decide +kernel
private theorem table_3_5_8_22528 : (List.range' 22528 2048).all (checkY profile_3_5_8) = true := by decide +kernel
private theorem table_3_5_8_24576 : (List.range' 24576 2048).all (checkY profile_3_5_8) = true := by decide +kernel
private theorem table_3_5_8_26624 : (List.range' 26624 2048).all (checkY profile_3_5_8) = true := by decide +kernel
private theorem table_3_5_8_28672 : (List.range' 28672 2048).all (checkY profile_3_5_8) = true := by decide +kernel
private theorem table_3_5_8_30720 : (List.range' 30720 2048).all (checkY profile_3_5_8) = true := by decide +kernel
private theorem table_3_5_8_32768 : (List.range' 32768 2048).all (checkY profile_3_5_8) = true := by decide +kernel
private theorem table_3_5_8_34816 : (List.range' 34816 2048).all (checkY profile_3_5_8) = true := by decide +kernel
private theorem table_3_5_8_36864 : (List.range' 36864 2048).all (checkY profile_3_5_8) = true := by decide +kernel
private theorem table_3_5_8_38912 : (List.range' 38912 545).all (checkY profile_3_5_8) = true := by decide +kernel

theorem noAligned_3_5_8 (y k r e : Nat)
    (small : rate profile_3_5_8*y < profile_3_5_8.height*profile_3_5_8.numerator*cap y) :
    ¬ Possible profile_3_5_8 y (orbit k ⟨y,1,1⟩) (2^r) e (3^e) := by
  apply table_sound profile_3_5_8 39457 (by decide) (by decide) _ y k r e small
  apply List.all_eq_true.mpr
  intro x hx
  have h := List.mem_range.mp hx
  by_cases hx2048 : x < 2048
  · exact List.all_eq_true.mp table_3_5_8_0 x (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases hx4096 : x < 4096
  · exact List.all_eq_true.mp table_3_5_8_2048 x (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases hx6144 : x < 6144
  · exact List.all_eq_true.mp table_3_5_8_4096 x (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases hx8192 : x < 8192
  · exact List.all_eq_true.mp table_3_5_8_6144 x (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases hx10240 : x < 10240
  · exact List.all_eq_true.mp table_3_5_8_8192 x (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases hx12288 : x < 12288
  · exact List.all_eq_true.mp table_3_5_8_10240 x (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases hx14336 : x < 14336
  · exact List.all_eq_true.mp table_3_5_8_12288 x (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases hx16384 : x < 16384
  · exact List.all_eq_true.mp table_3_5_8_14336 x (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases hx18432 : x < 18432
  · exact List.all_eq_true.mp table_3_5_8_16384 x (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases hx20480 : x < 20480
  · exact List.all_eq_true.mp table_3_5_8_18432 x (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases hx22528 : x < 22528
  · exact List.all_eq_true.mp table_3_5_8_20480 x (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases hx24576 : x < 24576
  · exact List.all_eq_true.mp table_3_5_8_22528 x (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases hx26624 : x < 26624
  · exact List.all_eq_true.mp table_3_5_8_24576 x (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases hx28672 : x < 28672
  · exact List.all_eq_true.mp table_3_5_8_26624 x (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases hx30720 : x < 30720
  · exact List.all_eq_true.mp table_3_5_8_28672 x (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases hx32768 : x < 32768
  · exact List.all_eq_true.mp table_3_5_8_30720 x (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases hx34816 : x < 34816
  · exact List.all_eq_true.mp table_3_5_8_32768 x (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases hx36864 : x < 36864
  · exact List.all_eq_true.mp table_3_5_8_34816 x (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases hx38912 : x < 38912
  · exact List.all_eq_true.mp table_3_5_8_36864 x (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  exact List.all_eq_true.mp table_3_5_8_38912 x (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
end CollatzConjecture.MixedFreeProfiles.Frontier
