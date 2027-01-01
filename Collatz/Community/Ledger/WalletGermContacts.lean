import Collatz.Community.Ledger.WalletAffineUnitChain
import Collatz.Community.Ledger.WalletUnitDonorArithmetic
import Collatz.Community.Ledger.WalletAffineRibbon
namespace CollatzConjecture.WalletGermContacts
open AffineMergeChecker
open WalletAffineRibbon (grade score)
local notation "T" => shortcutStep

def Meet (f g : Aff) (z : ℕ) :=∃ D i j,∀ t,T^[i] (f.eval (z+2^D*t))=T^[j] (g.eval (z+2^D*t))

private theorem terminalAt (f : Aff) (z ν τ m h r D : ℕ) (sl : f.s=2^ν*3^τ*m)
    (hit : T^[h] (f.eval z)=1) (room : h+2*r≤D+ν) (t : ℕ) :
    T^[2*r+h] (f.eval (z+2^D*t))=
      1+2^(D+ν-(h+2*r))*3^(r+shortcutOddCount h (f.eval z)+τ)*m*t :=by
  let e:=D+ν-(h+2*r)
  have dep : h+2*r+e=D+ν :=by unfold e;omega
  have p : 2^h*(2^(2*r)*2^e)=2^D*2^ν :=by
    rw [←Nat.mul_assoc,←pow_add,←pow_add,dep,pow_add]
  have aff : f.eval (z+2^D*t)=f.eval z+2^h*(2^(2*r)*(2^e*3^τ*m)*t) :=by
    unfold Aff.eval;rw [Nat.mul_add]
    calc _ = f.a+f.s*z+(2^D*2^ν)*(3^τ*m*t) :=by rw [sl];ring
         _ = _ :=by rw [←p];ring
  rw [aff,WalletAffineUnitChain.terminal _ _ _ _ _ hit,shortcutSlope_eq_three_pow,←show e=D+ν-(h+2*r) from rfl,
    pow_add,pow_add]
  ring

theorem contact {f g : Aff} {m ν τ μ σ z h k : ℕ}
    (sf : f.s=2^ν*3^τ*m) (sg : g.s=2^μ*3^σ*m)
    (lo : T^[h] (f.eval z)=1) (hi : T^[k] (g.eval z)=1)
    (same : (ν:ℤ)+2*τ+score h (f.eval z)=(μ:ℤ)+2*σ+score k (g.eval z)) :
    Meet f g z :=by
  let r:=σ+shortcutOddCount k (g.eval z)
  let w:=τ+shortcutOddCount h (f.eval z)
  let D:=max (h+2*r) (k+2*w)
  have hroom : h+2*r≤D+ν :=(le_max_left ..).trans (Nat.le_add_right ..)
  have kroom : k+2*w≤D+μ :=(le_max_right ..).trans (Nat.le_add_right ..)
  have eu : D+ν-(h+2*r)=D+μ-(k+2*w) :=by
    unfold score at same;dsimp only [r,w] at *;omega
  have u : r+shortcutOddCount h (f.eval z)+τ=w+shortcutOddCount k (g.eval z)+σ :=by dsimp only [r,w];omega
  exact ⟨D,2*r+h,2*w+k,fun t=>by
    rw [terminalAt f z ν τ m h r D sf lo hroom t,terminalAt g z μ σ m k w D sg hi kroom t,eu,u]⟩

theorem deepen {P : ℕ→Prop} {z d e : ℕ} (deep : d≤e) (h : ∀ t,P (z+2^d*t)) : ∀ t,P (z+2^e*t) :=by
  obtain ⟨v,rfl⟩:=Nat.exists_eq_add_of_le deep
  intro t;rw [pow_add,Nat.mul_assoc];exact h _

/-- Fixed paid comparisons can be joined with arbitrary ordinary affine contacts. -/
inductive Route (H : List Aff) (z : ℕ) : Aff→Aff→Prop where
  | orbit {f g : Aff} (meet : Meet f g z) : Route H z f g
  | buy {f : Aff} (mem : f∈H) : Route H z f f.nine
  | reverse {f g : Aff} (previous : Route H z f g) : Route H z g f
  | trans {f g v : Aff} (one : Route H z f g) (two : Route H z g v) : Route H z f v

theorem sound {H : List Aff} {z : ℕ} {f g : Aff} (path : Route H z f g) :
    ∃ D,∀ t (P : ℕ→Prop),(∀ y,P y↔P (T y)) →
      (∀ q∈H,P (q.eval (z+2^D*t))↔P (q.nine.eval (z+2^D*t))) →
      (P (f.eval (z+2^D*t))↔P (g.eval (z+2^D*t))) :=by
  induction path with
  | @orbit f g meet=>
    obtain ⟨D,i,j,e⟩:=meet;refine ⟨D,?_⟩
    intro t P inv _
    have l:=WalletUnitDonorArithmetic.walk inv i (f.eval (z+2^D*t))
    have r:=WalletUnitDonorArithmetic.walk inv j (g.eval (z+2^D*t))
    exact l.trans ((Iff.of_eq (congrArg P (e t))).trans r.symm)
  | buy mem=>exact ⟨0,fun t P inv pay=>pay _ mem⟩
  | reverse prev ih=>
    obtain ⟨D,h⟩:=ih
    exact ⟨D,fun t P inv fund=>(h t P inv fund).symm⟩
  | @trans f g v p q ih jh=>
    obtain ⟨d,first⟩:=ih
    obtain ⟨e,last⟩:=jh
    refine ⟨max d e,?_⟩
    intro t P inv fund
    let S (x : ℕ):=∀ q∈H,P (q.eval x)↔P (q.nine.eval x)
    have raised {a b : Aff} {i j : ℕ} (order : i≤j)
        (base : ∀ t,S (z+2^i*t) → (P (a.eval (z+2^i*t))↔P (b.eval (z+2^i*t)))) :
        ∀ t,S (z+2^j*t) → (P (a.eval (z+2^j*t))↔P (b.eval (z+2^j*t))) :=
      deepen (P:=fun x=>S x→(P (a.eval x)↔P (b.eval x))) order base
    exact (raised (le_max_left d e) (fun k=>first k P inv) t fund).trans
      (raised (le_max_right d e) (fun k=>last k P inv) t fund)

#print axioms contact
#print axioms sound
end CollatzConjecture.WalletGermContacts
