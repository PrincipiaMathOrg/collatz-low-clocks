import Collatz.Community.Ledger.OriginalTernarySlopeMeeting
import Collatz.Community.Ledger.OriginalUniformResidualClass

/-! # Funding one common state after its size has been brought under control

Across a physical block the last odd cofactor is an affine function of
the index with odd stride. This permits an arbitrary fixed crest word,
even if the required binary residue changes with the height.
-/
namespace CollatzConjecture.OriginalSharedCrestDiscount

open Function
open OriginalRowZeroInheritedCallback (rowSource)
open WidePaidProgression (stride)
open private linear_class from Collatz.Community.Ledger.TowerDescentPlacement
open private signedFive_adaptive_odd_run from Collatz.Ledger.SignedFiveAdaptive
local notation "T" => shortcutStep
set_option Elab.async false
set_option maxHeartbeats 240000

structure Gap (s : ℕ) where
  clock : ℕ
  start : ℕ
  merge : ∀ t : ℕ,let n:=start+2^clock*t
    T^[clock] (3^s*n-1)=T^[clock] (n-1)

theorem exists_gap (s : ℕ) : Nonempty (Gap s) := by
  obtain ⟨d,c,_,_,_,hit⟩:=OriginalTernarySlopeMeeting.crest_gap s 1 1
  exact ⟨⟨d,c,hit⟩⟩

theorem select {s : ℕ} (g : Gap s) (h v K : ℕ) (unit : Odd K) :
    ∃ a<2^g.clock,∀ t,t%2^g.clock=a → 3^(h-s)*(v+K*t) ≡ g.start [MOD 2^g.clock] := by
  have cop : Nat.Coprime (2^g.clock) (3^(h-s)*K) :=
    (((by decide : Nat.Coprime 2 3).pow g.clock (h-s))).mul_right (unit.coprime_two_left.pow_left g.clock)
  obtain ⟨a,small,ph⟩:=linear_class (b:=3^(h-s)*v) (t:=g.start) (by positivity : 0<2^g.clock) cop
  refine ⟨a,small,?_⟩
  intro t atIndex
  have eqn : t ≡ a [MOD 2^g.clock] := Eq.trans atIndex (Nat.mod_eq_of_lt small).symm
  simpa only [Nat.mul_add,←Nat.mul_assoc] using (ph t).mpr eqn

theorem cofactors {A m f h : ℕ} (ap : 0<A) (split : f+h=1000*m+109)
    (div : 2^h∣T^[f+2] (rowSource A)+1) :
    ∃ v K,Odd K ∧ ∀ t,T^[f+2] (rowSource (A+stride m*t))+1=2^h*(v+K*t) := by
  let Q:=3^(10*m-1)
  let K:=shortcutSlope (f+2) (rowSource A)*Q
  obtain ⟨v,initial⟩:=div
  have unit : Odd K := by
    dsimp only [K,Q]
    rw [shortcutSlope_eq_three_pow]
    exact ((by decide : Odd (3:ℕ)).pow).mul ((by decide : Odd (3:ℕ)).pow)
  refine ⟨v,K,unit,?_⟩
  intro t
  have coeff : 4*stride m=2^(f+2)*(2^h*Q) := by
    unfold stride
    dsimp only [Q]
    rw [←split,pow_add 2 f h,pow_add 2 f 2];ring
  have line : rowSource (A+stride m*t)=rowSource A+2^(f+2)*(2^h*(Q*t)) := by
    unfold rowSource
    have pos : 0<4*A := Nat.mul_pos (by decide) ap
    rw [Nat.mul_add,←Nat.mul_assoc 4 (stride m) t,coeff]
    rw [Nat.mul_assoc (2^(f+2)) (2^h*Q) t,Nat.mul_assoc (2^h) Q t]
    omega
  rw [line,shortcutIterate_add_pow,show T^[f+2] (rowSource A)+shortcutSlope (f+2) (rowSource A)*(2^h*(Q*t))+1=
    (T^[f+2] (rowSource A)+1)+shortcutSlope (f+2) (rowSource A)*(2^h*(Q*t)) by omega,initial]
  dsimp only [K];ring

/-- An ordinary common value X below 8B admits a source smaller by
the chosen fee when its long odd cofactor passes the selected gap test. -/
theorem payer {F B X s h w : ℕ} (g : Gap s) (wp : 0<w) (room : s<h)
    (fee : 8*F≤2^s) (head : X+1=2^h*w) (budget : X<8*B)
    (phase : 3^(h-s)*w ≡ g.start [MOD 2^g.clock]) (base : g.start≤3^(h-s)*w) :
    ∃ y>0,F*y≤B ∧ y+1=2^(h-s)*w ∧ T^[g.clock+(h-s)] y=T^[g.clock+h] X := by
  have ex : 2^h*w=2^s*(2^(h-s)*w) := by rw [←Nat.mul_assoc,←pow_add,Nat.add_sub_of_le room.le]
  have two : 2≤2^(h-s)*w := (Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) (by omega : 1≤h-s)).trans
    (Nat.le_mul_of_pos_right _ wp)
  have price : F*(2^(h-s)*w-1)≤B := by
    apply Nat.le_of_mul_le_mul_left _ (by decide : 0<8)
    calc 8*(F*(2^(h-s)*w-1)) ≤ 8*(F*(2^(h-s)*w)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.sub_le ..))
         _ = (8*F)*(2^(h-s)*w) := (Nat.mul_assoc ..).symm
         _ ≤ 2^s*(2^(h-s)*w) := Nat.mul_le_mul_right _ fee
         _ = X+1 := ex.symm.trans head.symm
         _ ≤ _ := budget
  obtain ⟨t,form⟩:=(Nat.modEq_iff_exists_eq_add base).mp phase.symm
  have high : 3^h*w=3^s*(3^(h-s)*w) := by rw [←Nat.mul_assoc,←pow_add,Nat.add_sub_of_le room.le]
  refine ⟨_,by clear * - two;omega,price,by clear * - two;omega,?_⟩
  rw [iterate_add_apply T g.clock (h-s),iterate_add_apply T g.clock h,
    show X=2^h*w-1 from Nat.eq_sub_of_add_eq head,signedFive_adaptive_odd_run _ _ wp,
    signedFive_adaptive_odd_run _ _ wp,high,form]
  exact (g.merge t).symm

#print axioms select
#print axioms cofactors
#print axioms payer
end CollatzConjecture.OriginalSharedCrestDiscount
