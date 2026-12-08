import Collatz.Community.Ledger.TriplingLongEvenReset
import Collatz.Community.Ledger.TriplingInitialInterval38

namespace CollatzConjecture.TriplingTiedUniformInterval
open Function
open private shortcutStep_add_double from Collatz.Ledger.MixedResiduesMore

/-- Propagate the intercept and stride of a binary progression of starts. -/
def run : ℕ → ℕ → ℕ → ℕ × ℕ
  | 0, y, s => (y,s)
  | n+1, y, s => if y%2=0 then run n (y/2) (s/2)
      else run n ((3*y+1)/2) (3*s/2)

/-- The two last inequalities prove the original interval bound at the
initial cofactor and on each increment of the entire congruence class. -/
def Certified (h t v n : ℕ) : Prop :=
  let Y:=243*2^(h-5)*v-7
  let p:=run n Y (243*2^(h-5+t))
  0<v ∧ v<2^t ∧ t≤3*h ∧ n≤h-5+t ∧ (3^h*v)%2^t=1 ∧ 0<p.1 ∧
    342*p.1+37<32*2^h*v ∧ 342*p.2≤32*2^(h+t)
instance (h t v n : ℕ) : Decidable (Certified h t v n) := by
  unfold Certified
  infer_instance

private theorem eval (n y m q : ℕ) :
    shortcutStep^[n] (y+2^n*m*q)=
      (run n y (2^n*m)).1+(run n y (2^n*m)).2*q := by
  induction n generalizing y m with
  | zero => simp [run]
  | succ n ih =>
    have ar : 2^(n+1)*m=2*(2^n*m) := by rw [pow_succ'];ring
    have step:=shortcutStep_add_double y (2^n*m*q)
    rw [iterate_succ_apply,ar,show 2*(2^n*m)*q=2*(2^n*m*q) by ring,step]
    by_cases e : y%2=0
    · have even:=Nat.even_iff.mpr e
      simp only [run,e,ite_true,even,shortcutStep,one_mul,Nat.mul_div_cancel_left _ (by decide : 0<2)]
      exact ih _ _
    · have ne : ¬Even y := fun hy=>e (Nat.even_iff.mp hy)
      have st : 3*(2*(2^n*m))/2=2^n*(3*m) := by
        rw [show 3*(2*(2^n*m))=(2^n*(3*m))*2 by ring,Nat.mul_div_cancel _ (by decide : 0<2)]
      simp only [run,ite_eq_right e,shortcutStep,ite_eq_right ne,st]
      rw [show 3*(2^n*m*q)=2^n*(3*m)*q by ring]
      exact ih _ _

private theorem stable {P : ℕ → Prop} (hp : ∀ x,P x ↔ P (shortcutStep x)) (i n : ℕ) :
    P n ↔ P (shortcutStep^[i] n) := by
  induction i generalizing n with
  | zero => rfl
  | succ i ih => rw [iterate_succ_apply];exact (hp n).trans (ih _)

/-- A certificate checks one binary residue and proves the ranked comparison
for every cofactor and every sufficiently long reset at this physical height.
The long-reset family and the observed height pattern were studied by Sven
Ullrich using the signed rational (2/3)^a−7. -/
theorem agreement {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hw : TriplingRaisedWeightCompatible W)
    {b h v k s t r n : ℕ} (hh : 40≤h) (shape : 2+18*b=2^h*v)
    (reset : 3^h*v=1+2^k*s) (odd : Odd s) (long : 3*h≤k)
    (cert : Certified h t r n) (below : TriplingAgreementBelowWith W P (3+64*b)) :
    P (3+64*b) ↔ P (9*(3+64*b)-1) := by
  let a:=h-5
  let y:=243*2^a*r-7
  let stepSize:=243*2^(a+t)
  let p:=run n y stepSize
  obtain ⟨rp,small,tk,depth,ar,positive,fee,slope⟩:=cert
  change 0<p.1 at positive
  change 342*p.1+37<32*2^h*r at fee
  change 342*p.2≤32*2^(h+t) at slope
  have tk' : t≤k := tk.trans long
  have modv : 3^h*v ≡ 1 [MOD 2^t] := by
    obtain ⟨d,e⟩:=Nat.exists_eq_add_of_le tk'
    rw [reset,e,pow_add, Nat.mul_assoc]
    exact (Nat.add_mul_mod_self_left 1 (2^t) (2^d*s) : _)
  have modr : 3^h*r ≡ 1 [MOD 2^t] := ar.trans (Nat.mod_eq_of_lt (by omega : 1<2^t)).symm
  have rc : v ≡ r [MOD 2^t] := Nat.ModEq.cancel_left_of_coprime
    (Nat.Coprime.pow t h (by decide : Nat.Coprime 2 3)) (modv.trans modr.symm)
  let q:=v/(2^t)
  have vr : v=r+2^t*q := by
    have qv:=Nat.mod_add_div v (2^t)
    change v%2^t=r%2^t at rc
    rw [show v%2^t=r from Eq.trans rc (Nat.mod_eq_of_lt small)] at qv
    exact qv.symm
  clear_value q
  let d:=a+t-n
  have ad : a+t=n+d := by dsimp [d];clear * -depth;omega
  let m:=243*2^d
  have sm : stepSize=2^n*m := by dsimp [stepSize,m];rw [ad,pow_add];ring
  have ya : 7≤243*2^a*r := by
    have z : 0<2^a*r := by positivity
    nlinarith only [z]
  have line : 243*2^a*v-7=y+2^n*m*q := by
    rw [←sm,vr]
    dsimp only [y,stepSize]
    have u : 243*2^a*(r+2^t*q)=243*2^a*r+243*2^(a+t)*q := by rw [pow_add];ring
    rw [u];clear * -ya;omega
  let B:=3+64*b
  have budget : 9*B+37=32*2^h*v := by dsimp [B];linarith only [shape]
  have bound : 38*(p.1+p.2*q)<B := by
    have delta:=Nat.mul_le_mul_right q slope
    have pr : 32*2^h*v=32*2^h*r+(32*2^(h+t))*q := by rw [vr,pow_add];ring
    linarith only [fee,delta,budget,pr]
  have visit := eval n y m q
  have hit : shortcutStep^[n] (243*2^a*v-7)=p.1+p.2*q := by
    dsimp only [p];rw [line,sm];exact visit
  have got:=stable hp n (243*2^a*v-7)
  rw [hit] at got
  have paid := got.trans (TriplingInitialInterval38.initial_interval hp hw below
    (show 0<p.1+p.2*q by clear * -positive;omega)
    (bound.trans_le ((extendedTriplingWeight_ge B).trans (hw.1 B))))
  have rc:=TriplingLongEvenReset.width_six_center hp hw b h v k s hh shape reset odd long below
  let z:=27*((2+18*b)/32)-1
  change (P z ↔ P 1) ∧ ((P B ↔ P (9*B-1)) ↔ (P z ↔ P (9*z+2))) at rc
  have he : h=5+a := by dsimp [a];clear * -hh;omega
  have xx : 2+18*b=32*(2^a*v) := by rw [shape];nth_rw 1 [he];rw [pow_add];ring
  have vp : 0<2^a*v := by clear * -xx;omega
  have eqn : 9*z+2=243*2^a*v-7 := by
    dsimp [z];rw [xx,Nat.mul_div_cancel_left _ (by decide : 0<32)]
    nlinarith only [vp,Nat.sub_add_cancel (show 1≤27*(2^a*v) by linarith only [vp]),
      Nat.sub_add_cancel (show 7≤243*2^a*v by nlinarith only [vp])]
  rw [eqn] at rc
  exact rc.2.mpr (rc.1.trans paid.symm)

#print axioms agreement
end CollatzConjecture.TriplingTiedUniformInterval
