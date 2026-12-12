import Collatz.Community.Ledger.OriginalShiftedDivisorIndependent
import Collatz.Community.Ledger.OriginalPositiveCenterTwoDonors

/-! # Prescribing ordinary smaller ancestors on the exact meeting family

The row-22 parents run through every refinement of 1135 modulo 3^8.
Consequently the two affordable scalar ancestors can be placed on the
same genuine parent whose first meeting is known for independent clocks.
-/
namespace CollatzConjecture.OriginalShiftedDivisorDonorPlacement

open Function
open OriginalShiftedDivisorSparse (depth)
open OriginalPositiveCenterTwoDonors (Donors)
open OriginalSinglePairReduction (upper)
open TriplingMersenneSupport (S)
local notation "T" => shortcutStep

set_option maxRecDepth 16000
set_option exponentiation.threshold 256

private theorem initial : 2^564601 ≡ 243*1135+2738 [MOD 3^13] := by decide +kernel

private theorem cancel {s q v z : ℕ} (h : 2^s*v ≡ 2^s*z [MOD 3^q]) : v ≡ z [MOD 3^q] :=
  Nat.ModEq.cancel_left_of_coprime ((by decide : Nat.Coprime 3 2).pow q s) h

/-- Every further ternary digit on this row is free. The exponent may be
taken arbitrarily large while retaining the certified binary progression. -/
theorem place (s a L : ℕ) (compatible : a ≡ 1135 [MOD 3^8]) :
    ∃ i>L, ∀ B : ℕ, 243*B+2738=2^(depth i+13) → B ≡ a [MOD 3^s] := by
  let p:=max 13 (5+s)
  let target:=243*a+2738
  have lift : 243*1135 ≡ 243*a [MOD 3^13] := by
    exact compatible.symm.mul_left' 243
  have coarse : 2^564601 ≡ target [MOD 3^13] := initial.trans (lift.add_right 2738)
  have unit : ¬3∣2^564601 := fun dv =>
    (by decide : ¬3∣2) ((by decide : Nat.Prime 3).dvd_of_dvd_pow dv)
  have tp : ¬3∣target := by dsimp only [target];omega
  obtain ⟨e,far,phase⟩ := Monks.two_power_unit_multiple p (2^564601) target (1062882*(L+1)) unit tp
  have same : 2^564601*2^e ≡ 2^564601*1 [MOD 3^13] := by
    rw [Nat.mul_comm (2^564601),Nat.mul_one]
    exact (phase.of_dvd (pow_dvd_pow 3 (le_max_left ..))).trans coarse.symm
  have period := cancel (s:=564601) (q:=13) same
  let u : (ZMod (3^13))ˣ := ZMod.unitOfCoprime 2 ((by decide : Nat.Coprime 2 3).pow_right 13)
  have power : u^e=1 := by
    apply Units.ext
    rw [←ZMod.natCast_eq_natCast_iff] at period
    simpa [u,ZMod.coe_unitOfCoprime] using period
  have order : orderOf u=1062882 := Monks.order_two_ternary 12
  obtain ⟨i,equal⟩ : 1062882∣e := order ▸ orderOf_dvd_of_pow_eq_one power
  refine ⟨i,by omega,?_⟩
  intro B mass
  have atB : 243*B+2738 ≡ target [MOD 3^(5+s)] := by
    rw [mass,show depth i+13=e+564601 by unfold depth;omega,pow_add (2:ℕ) e 564601]
    exact phase.of_dvd (pow_dvd_pow 3 (le_max_right ..))
  have pure := Nat.ModEq.add_right_cancel' 2738 atB
  rw [pow_add,show (3:ℕ)^5=243 by decide] at pure
  exact Nat.ModEq.mul_left_cancel' (by decide : (243:ℕ)≠0) pure

/-- The forced first meeting and both scalar donors occur at the same
parent, with independent freedom in the previous size and clock cutoffs. -/
theorem cofinal (H L M : ℕ) :
    ∃ i>L, ∃ B k m l n A D C E : ℕ, L < B ∧ S B ∧ B%144=10 ∧ (B ≡ 1135 [MOD 3^H]) ∧
      M < m ∧ M < n ∧ Donors k m l n B A D C E ∧ B.log2=depth i+5 ∧
      T^[depth i+15] B=T^[depth i+15] (upper B) ∧
      2^i*B<2*T^[depth i+15] B ∧
      ∀ u v, T^[u] B=T^[v] (upper B) → depth i+15≤ max u v := by
  let p:=max H 8
  obtain ⟨m,mb,first⟩ := OriginalPositiveCenterTwoDonors.addresses p 1135 (M+p) (M+p)
    (by dsimp only [p];omega) (by decide)
  let k:=m+21
  obtain ⟨n,nb,second⟩ := first k le_rfl
  let l:=n+24
  obtain ⟨a,_,near,all⟩ := second l le_rfl
  have pmax : p≤3*l := by dsimp only [l];omega
  obtain ⟨i,large,use⟩ := place (3*l) a L (near.of_dvd (pow_dvd_pow 3 (le_max_right ..)))
  obtain ⟨B,big,profile,sparse,mass,horizon,_,crest,_,_,low,high,apart⟩ :=
    OriginalShiftedDivisorSparse.cofinal i
  have addr := use B mass
  have sector := (addr.of_dvd (pow_dvd_pow 3 pmax)).trans near
  obtain ⟨A,D,C,E,donors⟩ := all B (by omega) addr
  refine ⟨i,large,B,k,m,l,n,A,D,C,E,large.trans big,sparse,profile,
    sector.of_dvd (pow_dvd_pow 3 (le_max_left ..)),by omega,by omega,
    donors,horizon,low.trans high.symm,by rw [low];omega,?_⟩
  intro u v hit
  by_contra! early
  exact OriginalShiftedDivisorIndependent.first_square (by unfold depth;omega : 342≤depth i) mass
    apart (by omega) (by omega) hit

#print axioms place
#print axioms cofinal
end CollatzConjecture.OriginalShiftedDivisorDonorPlacement
