import Collatz.Community.Ledger.TriplingPositiveGermTables

/-! Verified mixed profile rows for clock two. -/

namespace CollatzConjecture.MixedFreeProfiles.Frontier
open CollatzConjecture.MixedFreeProfiles
set_option maxRecDepth 100000
set_option maxHeartbeats 32000000

/-- Physical (g,d,D)=(2,1,3), ternary cofactor t=1. -/
def profile_2_1_3 : Profile := ⟨642,8,27,190⟩
private theorem table_2_1_3_0 : (List.range' 0 1712).all (checkY profile_2_1_3) = true := by decide +kernel

theorem noAligned_2_1_3 (y k r e : Nat)
    (small : rate profile_2_1_3*y < profile_2_1_3.height*profile_2_1_3.numerator*cap y) :
    ¬ Possible profile_2_1_3 y (orbit k ⟨y,1,1⟩) (2^r) e (3^e) := by
  apply table_sound profile_2_1_3 1712 (by decide) (by decide) _ y k r e small
  apply List.all_eq_true.mpr
  intro x hx
  have h := List.mem_range.mp hx
  exact List.all_eq_true.mp table_2_1_3_0 x (List.mem_range'_1.mpr ⟨by omega,by omega⟩)

/-- Physical (g,d,D)=(2,1,4), ternary cofactor t=0. -/
def profile_2_1_4 : Profile := ⟨102,8,81,10⟩
private theorem table_2_1_4_0 : (List.range' 0 91).all (checkY profile_2_1_4) = true := by decide +kernel

theorem noAligned_2_1_4 (y k r e : Nat)
    (small : rate profile_2_1_4*y < profile_2_1_4.height*profile_2_1_4.numerator*cap y) :
    ¬ Possible profile_2_1_4 y (orbit k ⟨y,1,1⟩) (2^r) e (3^e) := by
  apply table_sound profile_2_1_4 91 (by decide) (by decide) _ y k r e small
  apply List.all_eq_true.mpr
  intro x hx
  have h := List.mem_range.mp hx
  exact List.all_eq_true.mp table_2_1_4_0 x (List.mem_range'_1.mpr ⟨by omega,by omega⟩)

/-- Physical (g,d,D)=(2,2,4), ternary cofactor t=0. -/
def profile_2_2_4 : Profile := ⟨1236,16,81,244⟩
private theorem table_2_2_4_0 : (List.range' 0 2048).all (checkY profile_2_2_4) = true := by decide +kernel
private theorem table_2_2_4_2048 : (List.range' 2048 150).all (checkY profile_2_2_4) = true := by decide +kernel

theorem noAligned_2_2_4 (y k r e : Nat)
    (small : rate profile_2_2_4*y < profile_2_2_4.height*profile_2_2_4.numerator*cap y) :
    ¬ Possible profile_2_2_4 y (orbit k ⟨y,1,1⟩) (2^r) e (3^e) := by
  apply table_sound profile_2_2_4 2198 (by decide) (by decide) _ y k r e small
  apply List.all_eq_true.mpr
  intro x hx
  have h := List.mem_range.mp hx
  by_cases hx2048 : x < 2048
  · exact List.all_eq_true.mp table_2_2_4_0 x (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  exact List.all_eq_true.mp table_2_2_4_2048 x (List.mem_range'_1.mpr ⟨by omega,by omega⟩)

/-- Physical (g,d,D)=(2,2,5), ternary cofactor t=0. -/
def profile_2_2_5 : Profile := ⟨426,16,243,28⟩
private theorem table_2_2_5_0 : (List.range' 0 253).all (checkY profile_2_2_5) = true := by decide +kernel

theorem noAligned_2_2_5 (y k r e : Nat)
    (small : rate profile_2_2_5*y < profile_2_2_5.height*profile_2_2_5.numerator*cap y) :
    ¬ Possible profile_2_2_5 y (orbit k ⟨y,1,1⟩) (2^r) e (3^e) := by
  apply table_sound profile_2_2_5 253 (by decide) (by decide) _ y k r e small
  apply List.all_eq_true.mpr
  intro x hx
  have h := List.mem_range.mp hx
  exact List.all_eq_true.mp table_2_2_5_0 x (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
end CollatzConjecture.MixedFreeProfiles.Frontier

namespace CollatzConjecture.MixedFreeProfiles.Frontier
open CollatzConjecture.MixedFreeProfiles
set_option maxRecDepth 100000
set_option maxHeartbeats 32000000

/-- Physical (g,d,D)=(2,3,5), ternary cofactor t=0. -/
def profile_2_3_5 : Profile := ⟨4314,32,243,568⟩
private theorem table_2_3_5_0 : (List.range' 0 2048).all (checkY profile_2_3_5) = true := by decide +kernel
private theorem table_2_3_5_2048 : (List.range' 2048 2048).all (checkY profile_2_3_5) = true := by decide +kernel
private theorem table_2_3_5_4096 : (List.range' 4096 1017).all (checkY profile_2_3_5) = true := by decide +kernel

theorem noAligned_2_3_5 (y k r e : Nat)
    (small : rate profile_2_3_5*y < profile_2_3_5.height*profile_2_3_5.numerator*cap y) :
    ¬ Possible profile_2_3_5 y (orbit k ⟨y,1,1⟩) (2^r) e (3^e) := by
  apply table_sound profile_2_3_5 5113 (by decide) (by decide) _ y k r e small
  apply List.all_eq_true.mpr
  intro x hx
  have h := List.mem_range.mp hx
  by_cases hx2048 : x < 2048
  · exact List.all_eq_true.mp table_2_3_5_0 x (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases hx4096 : x < 4096
  · exact List.all_eq_true.mp table_2_3_5_2048 x (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  exact List.all_eq_true.mp table_2_3_5_4096 x (List.mem_range'_1.mpr ⟨by omega,by omega⟩)

/-- Physical (g,d,D)=(2,3,6), ternary cofactor t=0. -/
def profile_2_3_6 : Profile := ⟨9660,32,729,424⟩
private theorem table_2_3_6_0 : (List.range' 0 2048).all (checkY profile_2_3_6) = true := by decide +kernel
private theorem table_2_3_6_2048 : (List.range' 2048 1769).all (checkY profile_2_3_6) = true := by decide +kernel

theorem noAligned_2_3_6 (y k r e : Nat)
    (small : rate profile_2_3_6*y < profile_2_3_6.height*profile_2_3_6.numerator*cap y) :
    ¬ Possible profile_2_3_6 y (orbit k ⟨y,1,1⟩) (2^r) e (3^e) := by
  apply table_sound profile_2_3_6 3817 (by decide) (by decide) _ y k r e small
  apply List.all_eq_true.mpr
  intro x hx
  have h := List.mem_range.mp hx
  by_cases hx2048 : x < 2048
  · exact List.all_eq_true.mp table_2_3_6_0 x (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  exact List.all_eq_true.mp table_2_3_6_2048 x (List.mem_range'_1.mpr ⟨by omega,by omega⟩)

/-- Physical (g,d,D)=(2,4,6), ternary cofactor t=1. -/
def profile_2_4_6 : Profile := ⟨15492,64,729,1360⟩
private theorem table_2_4_6_0 : (List.range' 0 2048).all (checkY profile_2_4_6) = true := by decide +kernel
private theorem table_2_4_6_2048 : (List.range' 2048 2048).all (checkY profile_2_4_6) = true := by decide +kernel
private theorem table_2_4_6_4096 : (List.range' 4096 2048).all (checkY profile_2_4_6) = true := by decide +kernel
private theorem table_2_4_6_6144 : (List.range' 6144 2048).all (checkY profile_2_4_6) = true := by decide +kernel
private theorem table_2_4_6_8192 : (List.range' 8192 2048).all (checkY profile_2_4_6) = true := by decide +kernel
private theorem table_2_4_6_10240 : (List.range' 10240 2001).all (checkY profile_2_4_6) = true := by decide +kernel

theorem noAligned_2_4_6 (y k r e : Nat)
    (small : rate profile_2_4_6*y < profile_2_4_6.height*profile_2_4_6.numerator*cap y) :
    ¬ Possible profile_2_4_6 y (orbit k ⟨y,1,1⟩) (2^r) e (3^e) := by
  apply table_sound profile_2_4_6 12241 (by decide) (by decide) _ y k r e small
  apply List.all_eq_true.mpr
  intro x hx
  have h := List.mem_range.mp hx
  by_cases hx2048 : x < 2048
  · exact List.all_eq_true.mp table_2_4_6_0 x (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases hx4096 : x < 4096
  · exact List.all_eq_true.mp table_2_4_6_2048 x (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases hx6144 : x < 6144
  · exact List.all_eq_true.mp table_2_4_6_4096 x (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases hx8192 : x < 8192
  · exact List.all_eq_true.mp table_2_4_6_6144 x (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases hx10240 : x < 10240
  · exact List.all_eq_true.mp table_2_4_6_8192 x (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  exact List.all_eq_true.mp table_2_4_6_10240 x (List.mem_range'_1.mpr ⟨by omega,by omega⟩)

/-- Physical (g,d,D)=(2,4,7), ternary cofactor t=0. -/
def profile_2_4_7 : Profile := ⟨16950,64,2187,496⟩
private theorem table_2_4_7_0 : (List.range' 0 2048).all (checkY profile_2_4_7) = true := by decide +kernel
private theorem table_2_4_7_2048 : (List.range' 2048 2048).all (checkY profile_2_4_7) = true := by decide +kernel
private theorem table_2_4_7_4096 : (List.range' 4096 369).all (checkY profile_2_4_7) = true := by decide +kernel

theorem noAligned_2_4_7 (y k r e : Nat)
    (small : rate profile_2_4_7*y < profile_2_4_7.height*profile_2_4_7.numerator*cap y) :
    ¬ Possible profile_2_4_7 y (orbit k ⟨y,1,1⟩) (2^r) e (3^e) := by
  apply table_sound profile_2_4_7 4465 (by decide) (by decide) _ y k r e small
  apply List.all_eq_true.mpr
  intro x hx
  have h := List.mem_range.mp hx
  by_cases hx2048 : x < 2048
  · exact List.all_eq_true.mp table_2_4_7_0 x (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases hx4096 : x < 4096
  · exact List.all_eq_true.mp table_2_4_7_2048 x (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  exact List.all_eq_true.mp table_2_4_7_4096 x (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
end CollatzConjecture.MixedFreeProfiles.Frontier

namespace CollatzConjecture.MixedFreeProfiles.Frontier
open CollatzConjecture.MixedFreeProfiles
set_option maxRecDepth 100000
set_option maxHeartbeats 32000000

/-- Physical (g,d,D)=(2,5,7), ternary cofactor t=2. -/
def profile_2_5_7 : Profile := ⟨104430,128,2187,6112⟩
private theorem table_2_5_7_0 : (List.range' 0 2048).all (checkY profile_2_5_7) = true := by decide +kernel
private theorem table_2_5_7_2048 : (List.range' 2048 2048).all (checkY profile_2_5_7) = true := by decide +kernel
private theorem table_2_5_7_4096 : (List.range' 4096 2048).all (checkY profile_2_5_7) = true := by decide +kernel
private theorem table_2_5_7_6144 : (List.range' 6144 2048).all (checkY profile_2_5_7) = true := by decide +kernel
private theorem table_2_5_7_8192 : (List.range' 8192 2048).all (checkY profile_2_5_7) = true := by decide +kernel
private theorem table_2_5_7_10240 : (List.range' 10240 2048).all (checkY profile_2_5_7) = true := by decide +kernel
private theorem table_2_5_7_12288 : (List.range' 12288 2048).all (checkY profile_2_5_7) = true := by decide +kernel
private theorem table_2_5_7_14336 : (List.range' 14336 2048).all (checkY profile_2_5_7) = true := by decide +kernel
private theorem table_2_5_7_16384 : (List.range' 16384 2048).all (checkY profile_2_5_7) = true := by decide +kernel
private theorem table_2_5_7_18432 : (List.range' 18432 2048).all (checkY profile_2_5_7) = true := by decide +kernel
private theorem table_2_5_7_20480 : (List.range' 20480 2048).all (checkY profile_2_5_7) = true := by decide +kernel
private theorem table_2_5_7_22528 : (List.range' 22528 2048).all (checkY profile_2_5_7) = true := by decide +kernel
private theorem table_2_5_7_24576 : (List.range' 24576 2048).all (checkY profile_2_5_7) = true := by decide +kernel
private theorem table_2_5_7_26624 : (List.range' 26624 2048).all (checkY profile_2_5_7) = true := by decide +kernel
private theorem table_2_5_7_28672 : (List.range' 28672 2048).all (checkY profile_2_5_7) = true := by decide +kernel
private theorem table_2_5_7_30720 : (List.range' 30720 2048).all (checkY profile_2_5_7) = true := by decide +kernel
private theorem table_2_5_7_32768 : (List.range' 32768 2048).all (checkY profile_2_5_7) = true := by decide +kernel
private theorem table_2_5_7_34816 : (List.range' 34816 2048).all (checkY profile_2_5_7) = true := by decide +kernel
private theorem table_2_5_7_36864 : (List.range' 36864 2048).all (checkY profile_2_5_7) = true := by decide +kernel
private theorem table_2_5_7_38912 : (List.range' 38912 2048).all (checkY profile_2_5_7) = true := by decide +kernel
private theorem table_2_5_7_40960 : (List.range' 40960 2048).all (checkY profile_2_5_7) = true := by decide +kernel
private theorem table_2_5_7_43008 : (List.range' 43008 2048).all (checkY profile_2_5_7) = true := by decide +kernel
private theorem table_2_5_7_45056 : (List.range' 45056 2048).all (checkY profile_2_5_7) = true := by decide +kernel
private theorem table_2_5_7_47104 : (List.range' 47104 2048).all (checkY profile_2_5_7) = true := by decide +kernel
private theorem table_2_5_7_49152 : (List.range' 49152 2048).all (checkY profile_2_5_7) = true := by decide +kernel
private theorem table_2_5_7_51200 : (List.range' 51200 2048).all (checkY profile_2_5_7) = true := by decide +kernel
private theorem table_2_5_7_53248 : (List.range' 53248 1761).all (checkY profile_2_5_7) = true := by decide +kernel

theorem noAligned_2_5_7 (y k r e : Nat)
    (small : rate profile_2_5_7*y < profile_2_5_7.height*profile_2_5_7.numerator*cap y) :
    ¬ Possible profile_2_5_7 y (orbit k ⟨y,1,1⟩) (2^r) e (3^e) := by
  apply table_sound profile_2_5_7 55009 (by decide) (by decide) _ y k r e small
  apply List.all_eq_true.mpr
  intro x hx
  have h := List.mem_range.mp hx
  by_cases hx2048 : x < 2048
  · exact List.all_eq_true.mp table_2_5_7_0 x (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases hx4096 : x < 4096
  · exact List.all_eq_true.mp table_2_5_7_2048 x (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases hx6144 : x < 6144
  · exact List.all_eq_true.mp table_2_5_7_4096 x (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases hx8192 : x < 8192
  · exact List.all_eq_true.mp table_2_5_7_6144 x (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases hx10240 : x < 10240
  · exact List.all_eq_true.mp table_2_5_7_8192 x (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases hx12288 : x < 12288
  · exact List.all_eq_true.mp table_2_5_7_10240 x (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases hx14336 : x < 14336
  · exact List.all_eq_true.mp table_2_5_7_12288 x (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases hx16384 : x < 16384
  · exact List.all_eq_true.mp table_2_5_7_14336 x (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases hx18432 : x < 18432
  · exact List.all_eq_true.mp table_2_5_7_16384 x (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases hx20480 : x < 20480
  · exact List.all_eq_true.mp table_2_5_7_18432 x (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases hx22528 : x < 22528
  · exact List.all_eq_true.mp table_2_5_7_20480 x (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases hx24576 : x < 24576
  · exact List.all_eq_true.mp table_2_5_7_22528 x (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases hx26624 : x < 26624
  · exact List.all_eq_true.mp table_2_5_7_24576 x (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases hx28672 : x < 28672
  · exact List.all_eq_true.mp table_2_5_7_26624 x (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases hx30720 : x < 30720
  · exact List.all_eq_true.mp table_2_5_7_28672 x (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases hx32768 : x < 32768
  · exact List.all_eq_true.mp table_2_5_7_30720 x (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases hx34816 : x < 34816
  · exact List.all_eq_true.mp table_2_5_7_32768 x (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases hx36864 : x < 36864
  · exact List.all_eq_true.mp table_2_5_7_34816 x (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases hx38912 : x < 38912
  · exact List.all_eq_true.mp table_2_5_7_36864 x (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases hx40960 : x < 40960
  · exact List.all_eq_true.mp table_2_5_7_38912 x (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases hx43008 : x < 43008
  · exact List.all_eq_true.mp table_2_5_7_40960 x (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases hx45056 : x < 45056
  · exact List.all_eq_true.mp table_2_5_7_43008 x (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases hx47104 : x < 47104
  · exact List.all_eq_true.mp table_2_5_7_45056 x (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases hx49152 : x < 49152
  · exact List.all_eq_true.mp table_2_5_7_47104 x (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases hx51200 : x < 51200
  · exact List.all_eq_true.mp table_2_5_7_49152 x (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases hx53248 : x < 53248
  · exact List.all_eq_true.mp table_2_5_7_51200 x (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  exact List.all_eq_true.mp table_2_5_7_53248 x (List.mem_range'_1.mpr ⟨by omega,by omega⟩)

/-- Physical (g,d,D)=(2,5,8), ternary cofactor t=0. -/
def profile_2_5_8 : Profile := ⟨47568,128,6561,928⟩
private theorem table_2_5_8_0 : (List.range' 0 2048).all (checkY profile_2_5_8) = true := by decide +kernel
private theorem table_2_5_8_2048 : (List.range' 2048 2048).all (checkY profile_2_5_8) = true := by decide +kernel
private theorem table_2_5_8_4096 : (List.range' 4096 2048).all (checkY profile_2_5_8) = true := by decide +kernel
private theorem table_2_5_8_6144 : (List.range' 6144 2048).all (checkY profile_2_5_8) = true := by decide +kernel
private theorem table_2_5_8_8192 : (List.range' 8192 161).all (checkY profile_2_5_8) = true := by decide +kernel

theorem noAligned_2_5_8 (y k r e : Nat)
    (small : rate profile_2_5_8*y < profile_2_5_8.height*profile_2_5_8.numerator*cap y) :
    ¬ Possible profile_2_5_8 y (orbit k ⟨y,1,1⟩) (2^r) e (3^e) := by
  apply table_sound profile_2_5_8 8353 (by decide) (by decide) _ y k r e small
  apply List.all_eq_true.mpr
  intro x hx
  have h := List.mem_range.mp hx
  by_cases hx2048 : x < 2048
  · exact List.all_eq_true.mp table_2_5_8_0 x (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases hx4096 : x < 4096
  · exact List.all_eq_true.mp table_2_5_8_2048 x (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases hx6144 : x < 6144
  · exact List.all_eq_true.mp table_2_5_8_4096 x (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases hx8192 : x < 8192
  · exact List.all_eq_true.mp table_2_5_8_6144 x (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  exact List.all_eq_true.mp table_2_5_8_8192 x (List.mem_range'_1.mpr ⟨by omega,by omega⟩)

/-- Physical (g,d,D)=(2,6,8), ternary cofactor t=0. -/
def profile_2_6_8 : Profile := ⟨60690,256,6561,2368⟩
private theorem table_2_6_8_0 : (List.range' 0 2048).all (checkY profile_2_6_8) = true := by decide +kernel
private theorem table_2_6_8_2048 : (List.range' 2048 2048).all (checkY profile_2_6_8) = true := by decide +kernel
private theorem table_2_6_8_4096 : (List.range' 4096 2048).all (checkY profile_2_6_8) = true := by decide +kernel
private theorem table_2_6_8_6144 : (List.range' 6144 2048).all (checkY profile_2_6_8) = true := by decide +kernel
private theorem table_2_6_8_8192 : (List.range' 8192 2048).all (checkY profile_2_6_8) = true := by decide +kernel
private theorem table_2_6_8_10240 : (List.range' 10240 2048).all (checkY profile_2_6_8) = true := by decide +kernel
private theorem table_2_6_8_12288 : (List.range' 12288 2048).all (checkY profile_2_6_8) = true := by decide +kernel
private theorem table_2_6_8_14336 : (List.range' 14336 2048).all (checkY profile_2_6_8) = true := by decide +kernel
private theorem table_2_6_8_16384 : (List.range' 16384 2048).all (checkY profile_2_6_8) = true := by decide +kernel
private theorem table_2_6_8_18432 : (List.range' 18432 2048).all (checkY profile_2_6_8) = true := by decide +kernel
private theorem table_2_6_8_20480 : (List.range' 20480 833).all (checkY profile_2_6_8) = true := by decide +kernel

theorem noAligned_2_6_8 (y k r e : Nat)
    (small : rate profile_2_6_8*y < profile_2_6_8.height*profile_2_6_8.numerator*cap y) :
    ¬ Possible profile_2_6_8 y (orbit k ⟨y,1,1⟩) (2^r) e (3^e) := by
  apply table_sound profile_2_6_8 21313 (by decide) (by decide) _ y k r e small
  apply List.all_eq_true.mpr
  intro x hx
  have h := List.mem_range.mp hx
  by_cases hx2048 : x < 2048
  · exact List.all_eq_true.mp table_2_6_8_0 x (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases hx4096 : x < 4096
  · exact List.all_eq_true.mp table_2_6_8_2048 x (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases hx6144 : x < 6144
  · exact List.all_eq_true.mp table_2_6_8_4096 x (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases hx8192 : x < 8192
  · exact List.all_eq_true.mp table_2_6_8_6144 x (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases hx10240 : x < 10240
  · exact List.all_eq_true.mp table_2_6_8_8192 x (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases hx12288 : x < 12288
  · exact List.all_eq_true.mp table_2_6_8_10240 x (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases hx14336 : x < 14336
  · exact List.all_eq_true.mp table_2_6_8_12288 x (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases hx16384 : x < 16384
  · exact List.all_eq_true.mp table_2_6_8_14336 x (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases hx18432 : x < 18432
  · exact List.all_eq_true.mp table_2_6_8_16384 x (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases hx20480 : x < 20480
  · exact List.all_eq_true.mp table_2_6_8_18432 x (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  exact List.all_eq_true.mp table_2_6_8_20480 x (List.mem_range'_1.mpr ⟨by omega,by omega⟩)

/-- Physical (g,d,D)=(2,6,9), ternary cofactor t=0. -/
def profile_2_6_9 : Profile := ⟨270642,256,19683,3520⟩
private theorem table_2_6_9_0 : (List.range' 0 2048).all (checkY profile_2_6_9) = true := by decide +kernel
private theorem table_2_6_9_2048 : (List.range' 2048 2048).all (checkY profile_2_6_9) = true := by decide +kernel
private theorem table_2_6_9_4096 : (List.range' 4096 2048).all (checkY profile_2_6_9) = true := by decide +kernel
private theorem table_2_6_9_6144 : (List.range' 6144 2048).all (checkY profile_2_6_9) = true := by decide +kernel
private theorem table_2_6_9_8192 : (List.range' 8192 2048).all (checkY profile_2_6_9) = true := by decide +kernel
private theorem table_2_6_9_10240 : (List.range' 10240 2048).all (checkY profile_2_6_9) = true := by decide +kernel
private theorem table_2_6_9_12288 : (List.range' 12288 2048).all (checkY profile_2_6_9) = true := by decide +kernel
private theorem table_2_6_9_14336 : (List.range' 14336 2048).all (checkY profile_2_6_9) = true := by decide +kernel
private theorem table_2_6_9_16384 : (List.range' 16384 2048).all (checkY profile_2_6_9) = true := by decide +kernel
private theorem table_2_6_9_18432 : (List.range' 18432 2048).all (checkY profile_2_6_9) = true := by decide +kernel
private theorem table_2_6_9_20480 : (List.range' 20480 2048).all (checkY profile_2_6_9) = true := by decide +kernel
private theorem table_2_6_9_22528 : (List.range' 22528 2048).all (checkY profile_2_6_9) = true := by decide +kernel
private theorem table_2_6_9_24576 : (List.range' 24576 2048).all (checkY profile_2_6_9) = true := by decide +kernel
private theorem table_2_6_9_26624 : (List.range' 26624 2048).all (checkY profile_2_6_9) = true := by decide +kernel
private theorem table_2_6_9_28672 : (List.range' 28672 2048).all (checkY profile_2_6_9) = true := by decide +kernel
private theorem table_2_6_9_30720 : (List.range' 30720 961).all (checkY profile_2_6_9) = true := by decide +kernel

theorem noAligned_2_6_9 (y k r e : Nat)
    (small : rate profile_2_6_9*y < profile_2_6_9.height*profile_2_6_9.numerator*cap y) :
    ¬ Possible profile_2_6_9 y (orbit k ⟨y,1,1⟩) (2^r) e (3^e) := by
  apply table_sound profile_2_6_9 31681 (by decide) (by decide) _ y k r e small
  apply List.all_eq_true.mpr
  intro x hx
  have h := List.mem_range.mp hx
  by_cases hx2048 : x < 2048
  · exact List.all_eq_true.mp table_2_6_9_0 x (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases hx4096 : x < 4096
  · exact List.all_eq_true.mp table_2_6_9_2048 x (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases hx6144 : x < 6144
  · exact List.all_eq_true.mp table_2_6_9_4096 x (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases hx8192 : x < 8192
  · exact List.all_eq_true.mp table_2_6_9_6144 x (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases hx10240 : x < 10240
  · exact List.all_eq_true.mp table_2_6_9_8192 x (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases hx12288 : x < 12288
  · exact List.all_eq_true.mp table_2_6_9_10240 x (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases hx14336 : x < 14336
  · exact List.all_eq_true.mp table_2_6_9_12288 x (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases hx16384 : x < 16384
  · exact List.all_eq_true.mp table_2_6_9_14336 x (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases hx18432 : x < 18432
  · exact List.all_eq_true.mp table_2_6_9_16384 x (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases hx20480 : x < 20480
  · exact List.all_eq_true.mp table_2_6_9_18432 x (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases hx22528 : x < 22528
  · exact List.all_eq_true.mp table_2_6_9_20480 x (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases hx24576 : x < 24576
  · exact List.all_eq_true.mp table_2_6_9_22528 x (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases hx26624 : x < 26624
  · exact List.all_eq_true.mp table_2_6_9_24576 x (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases hx28672 : x < 28672
  · exact List.all_eq_true.mp table_2_6_9_26624 x (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases hx30720 : x < 30720
  · exact List.all_eq_true.mp table_2_6_9_28672 x (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  exact List.all_eq_true.mp table_2_6_9_30720 x (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
end CollatzConjecture.MixedFreeProfiles.Frontier
