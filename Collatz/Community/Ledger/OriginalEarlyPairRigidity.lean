import Collatz.Community.Ledger.OrdinaryAffineMeetingClocks
import Collatz.Community.Ledger.OriginalSinglePairReduction

/-! # Every sufficiently early two-arm reduction belongs to a full affine family

The putative child is free to depend on the input. Two observed contacts
give two equations in the parent and child. Their bounded remainders
force the determinant of the leading coefficients to vanish. This also
decides whether the given price persists on every translate.
-/
namespace CollatzConjecture.OriginalEarlyPairRigidity

open Function
open OriginalSinglePairReduction (upper)
open private shifted_digits leading_eq from Collatz.Community.Ledger.OrdinaryAffineMeetingClocks
open private slopes scale_bound from Collatz.Community.Ledger.OriginalMeetingClockDichotomy
local notation "T" => shortcutStep
set_option Elab.async false
set_option maxHeartbeats 350000

def arm (high : Bool) (n : ℕ) := if high then upper n else n
def mult (high : Bool) : ℕ := if high then 9 else 1
def coeff (m i : ℕ) (high : Bool) (n : ℕ) :=
  (2^(m-i)*shortcutSlope i (arm high n))*mult high

private theorem size {m i : ℕ} (early : i ≤ m) (s : Bool) (n : ℕ) :
    0 < coeff m i s n ∧ coeff m i s n ≤ mult s*3^m := by
  have h:=scale_bound early (slopes i (arm s n)).2
  have pos:=shortcutSlope_pos i (arm s n)
  have mp : 0 < mult s := by cases s <;> decide
  unfold coeff
  exact ⟨by positivity,(Nat.mul_le_mul_right _ h).trans_eq (Nat.mul_comm ..)⟩

private theorem digits {m i n : ℕ} (early : i ≤ m) (np : 0 < n) (s : Bool) :
    ∃ e < 2*3^m, 2^m*(T^[i] (arm s n)+1)=coeff m i s n*n+e := by
  obtain ⟨e,small,form⟩:=shifted_digits (arm s n) early
  have bound:=scale_bound early (slopes i (arm s n)).2
  cases s with
  | false =>
    refine ⟨2^(m-i)*shortcutSlope i n+e,by change 2^(m-i)*shortcutSlope i n ≤ 3^m at bound;omega,?_⟩
    simpa only [arm,mult,coeff,Bool.false_eq_true,ite_false,Nat.mul_one,Nat.mul_add,
      Nat.add_assoc] using form
  | true =>
    have h : arm true n+1=9*n := by change 9*n-1+1=9*n;omega
    refine ⟨e,by omega,?_⟩
    rw [form,h];unfold coeff mult;simp only [ite_true];ring

private theorem determinant {P B C a b c d u v w z : ℕ}
    (smallU : u < 2*P) (smallV : v < 2*P) (smallW : w < 2*P) (smallZ : z < 2*P)
    (positiveC : 0 < c) (positiveD : 0 < d) (width : c+d ≤ 10*P)
    (big : 20*(P*P) ≤ B) (lo : a*B+u=c*C+v) (hi : b*B+w=d*C+z) : a*d=b*c := by
  have bound {x y : ℕ} (xp : x < 2*P) (yp : y < 2*P) : d*x+c*y < B := calc
    d*x+c*y < d*(2*P)+c*(2*P) := Nat.add_lt_add
      (Nat.mul_lt_mul_of_pos_left xp positiveD) (Nat.mul_lt_mul_of_pos_left yp positiveC)
    _ = (c+d)*(2*P) := by ring
    _ ≤ (10*P)*(2*P) := Nat.mul_le_mul_right _ width
    _ = 20*(P*P) := by ring
    _ ≤ B := big
  apply leading_eq (bound smallU smallZ) (bound smallV smallW)
  calc
    a*d*B+(d*u+c*z) = d*(a*B+u)+c*z := by ring
    _ = c*(d*C+z)+d*v := by rw [lo];ring
    _ = c*(b*B+w)+d*v := by rw [hi]
    _ = b*c*B+(d*v+c*w) := by ring

private theorem compare_fee {P B C F a c u v : ℕ} (small : v < 2*P)
    (big : 2*F*P < B) (paid : F*C ≤ B) (lo : a*B+u=c*C+v) : F*a ≤ c := by
  by_contra! tooDear
  have grow:=Nat.mul_le_mul_right B (show c+1 ≤ F*a by omega)
  have cap := Nat.mul_le_mul_left c paid
  have spill : F*v ≤ 2*F*P := (Nat.mul_le_mul_left F small.le).trans_eq (by ring)
  have eqn := congrArg (fun t : ℕ=>F*t) lo
  have cash : F*a*B+F*u=c*(F*C)+F*v := calc
    _ = F*(a*B+u) := by ring
    _ = F*(c*C+v) := eqn
    _ = _ := by ring
  rw [Nat.add_mul,one_mul] at grow
  omega

/-- The two entries on the child may occur in either orientation. -/
structure Contacts (B C i j k l : ℕ) (crossed : Bool) : Prop where
  low : T^[i] (arm false B)=T^[j] (arm crossed C)
  high : T^[k] (arm true B)=T^[l] (arm (!crossed) C)

theorem leading {B C m i j k l : ℕ} {s : Bool} (bp : 0 < B) (cp : 0 < C)
    (ie : i ≤ m) (je : j ≤ m) (ke : k ≤ m) (le : l ≤ m)
    (big : 20*(3^m*3^m) ≤ B) (hit : Contacts B C i j k l s) :
    coeff m i false B*coeff m l (!s) C=coeff m k true B*coeff m j s C := by
  obtain ⟨u,us,U⟩:=digits ie bp false
  obtain ⟨v,vs,V⟩:=digits je cp s
  obtain ⟨w,ws,W⟩:=digits ke bp true
  obtain ⟨z,zs,Z⟩:=digits le cp (!s)
  have low:=U.symm.trans ((congrArg (fun x : ℕ=>2^m*(x+1)) hit.low).trans V)
  have high:=W.symm.trans ((congrArg (fun x : ℕ=>2^m*(x+1)) hit.high).trans Z)
  have bound:=(Nat.add_le_add (size je s C).2 (size le (!s) C).2)
  have total : mult s*3^m+mult (!s)*3^m=10*3^m := by cases s <;> simp [mult] <;> ring
  exact determinant us vs ws zs (size je s C).1 (size le (!s) C).1 (bound.trans_eq total) big low high

private theorem line {n i m : ℕ} (np : 0 < n) (early : i ≤ m) (s : Bool) (t : ℕ) :
    T^[i] (arm s (n+2^m*t))=T^[i] (arm s n)+coeff m i s n*t := by
  have a : arm s (n+2^m*t)=arm s n+2^m*(mult s*t) := by
    cases s with
    | false => simp [arm,mult]
    | true =>
      change 9*(n+2^m*t)-1=(9*n-1)+2^m*(9*t)
      rw [Nat.mul_add,show 9*(2^m*t)=2^m*(9*t) by ring];omega
  have eqn : 2^m=2^i*2^(m-i) := by rw [←pow_add,Nat.add_sub_of_le early]
  rw [a,eqn,Nat.mul_assoc,shortcutIterate_add_pow];unfold coeff;ring

/-- Given one observed reduction, these fixed positive strides preserve
both ordinary contacts on the entire ray. They preserve any fee that
the observation meets past the additional linear price threshold. -/
theorem translates {B C m i j k l F : ℕ} {s : Bool} (bp : 0 < B) (cp : 0 < C)
    (ie : i ≤ m) (je : j ≤ m) (ke : k ≤ m) (le : l ≤ m)
    (big : 20*(3^m*3^m) ≤ B) (largeFee : 2*F*3^m < B) (paid : F*C ≤ B)
    (hit : Contacts B C i j k l s) :
    let a:=coeff m i false B
    let c:=coeff m j s C
    F*a ≤ c ∧ ∀ t, let B':=B+2^m*(c*t)
                    let C':=C+2^m*(a*t)
                    F*C' ≤ B' ∧ Contacts B' C' i j k l s := by
  let a:=coeff m i false B
  let c:=coeff m j s C
  have dir:=leading bp cp ie je ke le big hit
  obtain ⟨u,_,U⟩:=digits ie bp false
  obtain ⟨v,vs,V⟩:=digits je cp s
  have price : F*a ≤ c := compare_fee vs largeFee paid
    (U.symm.trans ((congrArg (fun x : ℕ=>2^m*(x+1)) hit.low).trans V))
  refine ⟨price,fun t=>⟨?_,?_,?_⟩⟩
  · change F*(C+2^m*(a*t)) ≤ B+2^m*(c*t)
    rw [Nat.mul_add,show F*(2^m*(a*t))=2^m*((F*a)*t) by ring]
    exact Nat.add_le_add paid (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ price))
  · rw [line bp ie,line cp je,hit.low];ring
  · rw [line bp ke,line cp le,hit.high]
    apply congrArg (fun z : ℕ=>T^[l] (arm (!s) C)+z)
    calc _ = (coeff m k true B*coeff m j s C)*t := (Nat.mul_assoc ..).symm
         _ = (coeff m i false B*coeff m l (!s) C)*t := by rw [dir]
         _ = _ := by ring

#print axioms leading
#print axioms translates
end CollatzConjecture.OriginalEarlyPairRigidity
