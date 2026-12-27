import Collatz.Community.Ledger.OriginalDyadicReferenceEscape
import Collatz.Community.Ledger.OriginalDyadicWordClearance
import Collatz.Community.Ledger.OriginalTransientShortPath

/-! # Physical prefix classes at a dyadic upper reference

The last q letters fix a positive integral reference endpoint. Its visit
determines one ordinary suffix length after fixing the reference source
and its odd count. Two comparisons give both the usual word eligibility
and the additional finite-visit constraint.
-/
namespace CollatzConjecture.OriginalDyadicReferenceCover

open Function WidePaidShortPaths WidePaidProgression
open TriplingPhysicalBitHorizonWords (odds odds_le)
open OriginalDyadicWordClearance (PositiveTail)
open OriginalDyadicReferenceEscape (Possible)
open private take_suffix from Collatz.Community.Ledger.WidePaidShortPaths
open private growth from Collatz.Community.Ledger.OriginalTransientShortPath
local notation "T" => shortcutStep
set_option Elab.async false

theorem address {q N m A : ℕ} (mp : 1 ≤ m) (ap : 0 < A) (small : N ≤ 2^q*(9*A-1))
    (near : 2^q*(9*A-1) ≡ N [MOD 3^(10*m+1)]) :
    ∃ v, ∀ t : ℕ, 2^q*(9*(A+stride m*t)-1)=N+3^(10*m)*(3*(v+2^(1000*m+109+q)*t)) := by
  obtain ⟨v,eqn⟩:=(Nat.modEq_iff_dvd' small).mp near.symm
  have base : 2^q*(9*A-1)=N+3^(10*m+1)*v := by omega
  have fac : 3^(10*m)=3^(10*m-1)*3 := by
    have h : 10*m-1+1=10*m := by omega
    exact h ▸ pow_succ 3 (10*m-1)
  have strideVal : 2^q*9*stride m=3^(10*m)*(3*2^(1000*m+109+q)) := by
    rw [fac,pow_add];unfold stride;ring
  refine ⟨v,fun t=>?_⟩
  rw [show 9*(A+stride m*t)-1=(9*A-1)+9*(stride m*t) by rw [Nat.mul_add];omega,
    Nat.mul_add,base,show 2^q*(9*(stride m*t))=(2^q*9*stride m)*t by ring,strideVal,pow_succ]
  ring

private theorem step_bound (e y : ℕ) : T^[e] y ≤ 2^e*y := by
  induction e with
  | zero => simp
  | succ e ih =>
    have move (z : ℕ) : T z ≤ 2*z := by unfold shortcutStep;split <;> omega
    rw [iterate_succ_apply',pow_succ',Nat.mul_assoc]
    exact (move _).trans (Nat.mul_le_mul_left _ ih)

private theorem visit_bound {q N H U u x y e l : ℕ}
    (up : 0 < U) (yp : y ≤ U) (far : 2*N ≤ U) (target : 2^q*U=N+3^H*u)
    (shift : 2^l*u ≤ x) (val : x=T^[e] y) : 2^l ≤ (2*2^e)*3^H := by
  have pow : U ≤ 2^q*U := Nat.le_mul_of_pos_left _ (by positivity)
  have side : U ≤ 2*(3^H*u) := by omega
  have cap : x ≤ 2^e*U := val ▸ (step_bound e y).trans (Nat.mul_le_mul_left _ yp)
  apply Nat.le_of_mul_le_mul_right _ up
  calc
    2^l*U ≤ 2^l*(2*(3^H*u)) := Nat.mul_le_mul_left _ side
    _ = (2*3^H)*(2^l*u) := by ring
    _ ≤ (2*3^H)*(2^e*U) := Nat.mul_le_mul_left _ (shift.trans cap)
    _ = _ := by ring

theorem key {q N m A P j y v : ℕ} (positive : PositiveTail q N) (qm : q ≤ 10*m)
    (far : 2*N ≤ 9*P-1) (big : 2^(1000*m) ≤ A) (ap : A ≤ P)
    (phase : 2^q*(9*P-1)=N+3^(10*m)*v)
    (yp : 0 < y) (fee : 196609*y ≤ P) (clock : j ≤ 100*m) (hit : T^[j] y=9*P-1)
    (high : 10*m ≤ shortcutOddCount j y) :
    ∃ w b z e r : ℕ, w ≤ N ∧ b ≤ q ∧ 0 < z ∧ z ≤ N*2^(100*m) ∧ e ≤ 100*m ∧ r < 2^e ∧
      Possible q N m z e ∧ ((z:ℝ)/(N+1))*2^e ≤ (3:ℝ)^shortcutOddCount e r ∧
      z+2^(suffixLength w (10*m-b) z)*v ≡ T^[e] r [MOD 3^shortcutOddCount e r] := by
  obtain ⟨e,s,time,exactOdds⟩:=take_suffix (10*m) j y high
  have oddsTime : 10*m ≤ s := exactOdds ▸ shortcutOddCount_le s (T^[e] y)
  have atEnd : T^[s] (T^[e] y)=9*P-1 := by rw [←iterate_add_apply,Nat.add_comm s e,time,hit]
  obtain ⟨path,w,z,len,form,wp,zp,reach,count,shift⟩:=
    OriginalDyadicWordClearance.lift positive (qm.trans oddsTime) phase atEnd exactOdds
  let b:=odds path
  let l:=s-q
  have lowB : b ≤ q := len ▸ odds_le path
  have be := lowB.trans qm
  have massW : 3^b*w ≤ N := by change 3^(odds path)*w ≤ N;omega
  have wN := (Nat.le_mul_of_pos_left _ (by positivity : 0 < (3:ℕ)^b)).trans massW
  have ratio : 3^(10*m)=3^b*shortcutSlope l z := by
    rw [shortcutSlope_eq_three_pow,count,←pow_add,Nat.add_sub_of_le be]
  have ordinary := shortcutSlope_mul_le_shortcutIterate l z
  rw [reach] at ordinary
  have bound : 3^(10*m)*z ≤ 2^l*N := calc
    _ = 3^b*(shortcutSlope l z*z) := by rw [ratio,Nat.mul_assoc]
    _ ≤ 3^b*(2^l*w) := Nat.mul_le_mul_left _ ordinary
    _ = 2^l*(3^b*w) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ massW
  have mass : (2^q*(9*P-1))*z ≤ N*T^[e] y := calc
    _ = N*z+(3^(10*m)*z)*v := by rw [phase];ring
    _ ≤ N*z+(2^l*N)*v := Nat.add_le_add_left (Nat.mul_le_mul_right _ bound) _
    _ = _ := by rw [shift];dsimp only [l];ring
  have bp : 0 < P := (by positivity : 0 < (2:ℕ)^(1000*m)).trans_le (big.trans ap)
  have Ucover : 8*P ≤ 2^q*(9*P-1) := (show 8*P ≤ 9*P-1 by omega).trans
    (Nat.le_mul_of_pos_left _ (by positivity))
  have start := source_size (y:=y) (j:=j) (calc
    _ ≤ 2^(1000*m) := Nat.pow_le_pow_right (by decide) (by omega)
    _ ≤ A := big
    _ ≤ 9*P-1 := by omega
    _ = _ := hit.symm)
  have elig:=growth (D:=N+1) (by omega) (by omega : 2*N ≤ (N+1)*(8*196609)) yp fee
    ((Nat.pow_le_pow_right (by decide : 0 < (3:ℕ)) (by omega : e ≤ j)).trans start) rfl
    ((Nat.mul_le_mul_right z Ucover).trans mass)
  have zb : z ≤ N*2^(100*m) := calc
    _ ≤ shortcutSlope l z*z := Nat.le_mul_of_pos_left _ (shortcutSlope_pos ..)
    _ ≤ 2^l*w := ordinary
    _ ≤ 2^(100*m)*N := Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) (by dsimp only [l];omega)) wN
    _ = _ := Nat.mul_comm ..
  have vb:=visit_bound (l:=l) (by omega : 0 < 9*P-1) (by omega : y ≤ 9*P-1) far phase
    (show 2^l*v ≤ T^[e] y from shift ▸ Nat.le_add_left ..) rfl
  have ps : Possible q N m z e := by
    refine ⟨w,l,wp,wN,by dsimp only [l];omega,reach,?_⟩
    rw [ratio] at vb
    calc
      _ ≤ (2*2^e)*(3^b*shortcutSlope l z) := vb
      _ = ((2*3^b)*2^e)*shortcutSlope l z := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _
        (Nat.pow_le_pow_right (by decide : 0 < (3:ℕ)) lowB)))
  have res:=prefix_residue e y
  dsimp only at res
  rw [shift] at res
  refine ⟨w,b,z,e,y%2^e,wN,lowB,zp,zb,by omega,Nat.mod_lt _ (by positivity),ps,?_,?_⟩
  · simpa only [Nat.cast_add,Nat.cast_one] using elig
  · rwa [suffixLength_eq wp reach count]

#print axioms address
#print axioms key
end CollatzConjecture.OriginalDyadicReferenceCover
