import Collatz.Community.Ledger.OriginalShiftedDivisorPhysical
import Collatz.Community.Ledger.OriginalSignedWallNestedChild

/-! # A genuine paper request for the shifted-divisor meeting

The original row 22 source joins the lower parent arm after fifteen and
twelve steps respectively. Its first fifteen slopes do not fall, and its
remaining full binary observation fits inside the next odd tower.
-/
namespace CollatzConjecture.OriginalShiftedDivisorSparse

open Function FullHorizonOccupancy
open OriginalSignedWallNestedChild (row row_mem)
open TriplingOneFamilySparseRequests (parent source sparse_of_request)
open TriplingMersenneSupport (S)
open TriplingProfile214ThickOriginalS (odd_run_survives)
open private line from Collatz.Community.Ledger.OriginalSignedWallSingleChild
open private drops_false_iff_stays from Collatz.Community.Ledger.TriplingFullHorizonSparseOccupancy
local notation "T" => shortcutStep

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 6000 in
private theorem source_path {d X : ℕ} (mass : 19683*X+43531=2^(d+16)) :
    T^[15] X+1=3*2^(d+1) ∧ ∀ i≤X.size, X≤T^[i] X := by
  have dyadic : 19683*X+43531 ≡ 0 [MOD 2^15] := by
    rw [mass]
    exact Nat.modEq_zero_iff_dvd.mpr (pow_dvd_pow 2 (by omega : 15≤d+16))
  have phase : X ≡ 24903 [MOD 2^15] := Nat.ModEq.cancel_left_of_coprime
    (by decide +kernel : (2^15).Coprime 19683) (Nat.ModEq.add_right_cancel' 43531
      (dyadic.trans (by decide +kernel : 0 ≡ 19683*24903+43531 [MOD 2^15])))
  have head_survives (i : ℕ) (clock : i≤15) : X≤T^[i] X := by
    have table : ∀ k : Fin 16, 2^k.val≤ shortcutSlope k.val 24903 := by decide +kernel
    exact prefix_no_drop (phase.of_dvd (pow_dvd_pow 2 clock)) (table ⟨i,by omega⟩)
  have repr:=Nat.mod_add_div X (2^15)
  rw [show X%2^15=24903 from phase] at repr
  let t:=X/2^15
  change 24903+2^15*t=X at repr
  have exactClock : T^[15] X+1=3*2^(d+1) := by
    rw [←repr,line (by decide : 2^15∣2^15),show T^[15] 24903=44879 by decide +kernel,
      show shortcutSlope 15 24903*(2^15/2^15)=59049 by decide +kernel]
    rw [←repr,pow_add,show (2:ℕ)^16=65536 by decide] at mass
    change 19683*(24903+32768*t)+43531=2^d*65536 at mass
    rw [pow_succ];omega
  refine ⟨exactClock,?_⟩
  have size : X.size≤d+2 := Nat.size_le.mpr (by
    rw [pow_add,show (2:ℕ)^16=65536 by decide] at mass
    rw [pow_add,show (2:ℕ)^2=4 by decide];omega)
  intro i clock
  by_cases pre : i≤15
  · exact head_survives i pre
  let k:=i-15
  have kc : k≤d+1 := by dsimp only [k];omega
  have out : T^[15] X=2^(d+1)*3-1 := by rw [Nat.mul_comm] at exactClock;omega
  calc X≤T^[15] X := head_survives 15 le_rfl
       _≤T^[k] (T^[15] X) := by rw [out];exact odd_run_survives (d+1) 3 (by decide) k kc
       _=T^[i] X := by rw [←iterate_add_apply,show k+15=i by dsimp only [k];omega]

/-- Incidence and survival for the actual row in the published original table. -/
theorem row22 {d B : ℕ} (deep : 24≤d) (mass : 243*B+2738=2^(d+13))
    (address : 2^(d+7) ≡ 2669861 [MOD 3^13]) :
    S B ∧ ∃ t, B=parent row t ∧ 19683*source row t+43531=2^(d+16) ∧
      T^[15] (source row t)=T^[12] B ∧ ∀ i≤(source row t).size, source row t≤T^[i] (source row t) := by
  have lb : 2669861≤(2:ℕ)^(d+7) := (by decide : 2669861≤(2:ℕ)^24).trans
    (Nat.pow_le_pow_right (by decide) (by omega))
  obtain ⟨t,addr⟩:=(Nat.modEq_iff_exists_eq_add lb).mp address.symm
  have inc : B=parent row t := by
    change B=703162+419904*t
    rw [show d+13=(d+7)+6 by omega,pow_add,addr] at mass
    change 243*B+2738=(2669861+1594323*t)*64 at mass
    omega
  have src : 19683*source row t+43531=2^(d+16) := by
    rw [show d+16=(d+13)+3 by omega,pow_add,←mass,inc]
    change 19683*(69447+41472*t)+43531=(243*(703162+419904*t)+2738)*8
    ring
  obtain ⟨atSource,live⟩:=source_path src
  have actual : S B := by
    rw [inc]
    apply sparse_of_request row_mem (by decide) (show parent row t%144=10 by change (703162+419904*t)%144=10;omega)
    exact (drops_false_iff_stays _ _ _ (by change 0<69447+41472*t;omega)).mpr live
  refine ⟨actual,t,inc,src,?_,live⟩
  have dyadic : 243*B+2738 ≡ 0 [MOD 8192] := Nat.modEq_zero_iff_dvd.mpr
    (mass ▸ (show 2^13∣2^(d+13) from pow_dvd_pow 2 (by omega)))
  have phase : B ≡ 6394 [MOD 8192] := Nat.ModEq.cancel_left_of_coprime
    (by decide : Nat.Coprime 8192 243) (Nat.ModEq.add_right_cancel' 2738
      (dyadic.trans (by decide : 0 ≡ 243*6394+2738 [MOD 8192])))
  have below : 6394≤B := by rw [inc];change 6394≤703162+419904*t;omega
  obtain ⟨j,b⟩:=(Nat.modEq_iff_exists_eq_add below).mp phase.symm
  have atParent:=(OriginalShiftedDivisorPhysical.head j).1
  rw [←b] at atParent
  rw [pow_add,show (2:ℕ)^13=8192 by decide,b] at mass
  rw [pow_succ (2:ℕ) d] at atSource
  omega

/-- This exponent selects the row-22 source from the general physical progression. -/
abbrev depth (n : ℕ) : ℕ := 564588+1062882*n

private theorem ternary (n : ℕ) : 2^(depth n+7) ≡ 2669861 [MOD 3^13] := by
  rw [show depth n+7=564595+1062882*n by unfold depth;omega,pow_add,pow_mul]
  have initial : (2:ℕ)^564595 ≡ 2669861 [MOD 3^13] := by decide +kernel
  have period : (2:ℕ)^1062882 ≡ 1 [MOD 3^13] := by decide +kernel
  simpa only [one_pow,mul_one] using initial.mul (period.pow n)

/-- Genuine original sparse parents with their first synchronous meeting
nine steps after the complete binary observation. Their smaller reduced
crest can exceed the original parent by any prescribed power of two. -/
theorem cofinal (n : ℕ) :
    let d:=depth n
    let h:=3^(d+1)
    ∃ B : ℕ, n<B ∧ B%144=10 ∧ S B ∧ 243*B+2738=2^(d+13) ∧ B.log2=d+5 ∧
      9*3^(12+13)<(T^[12] B+1).gcd (T^[13] (9*B-1)+1) ∧
      2^n*B<h-1 ∧ T^[d+13] B=3*h-1 ∧ T^[d+13] (9*B-1)=h-1 ∧
      T^[d+15] B=(3*h-1)/4 ∧ T^[d+15] (9*B-1)=(3*h-1)/4 ∧
      ∀ i<d+15, T^[i] B≠T^[i] (9*B-1) := by
  let m:=387+729*n
  have formula : 342+1458*m=depth n := by dsimp only [m,depth];ring
  have physical:=OriginalShiftedDivisorPhysical.family m
  dsimp only at physical ⊢
  rw [formula] at physical
  obtain ⟨B,big,profile,mass,horizon,gcd,threshold,_,price,lo,hi,l,r,early⟩:=physical
  have order : n≤ m := by dsimp only [m];omega
  have paid:=(row22 (by dsimp only [depth];omega : 24≤depth n) mass (ternary n)).1
  exact ⟨B,order.trans_lt big,profile,paid,mass,horizon,threshold.trans_eq gcd.symm,
    (Nat.mul_le_mul_right B (Nat.pow_le_pow_right (by decide) order)).trans_lt price,lo,hi,l,r,early⟩

#print axioms row22
#print axioms cofinal
end CollatzConjecture.OriginalShiftedDivisorSparse
