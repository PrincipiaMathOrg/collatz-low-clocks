import Collatz.Community.Ledger.WalletContactTail
namespace CollatzConjecture.WalletReducedContact
open WalletInverseDebt (word ones debt)
open WalletContactTail (oddSteps)
local notation "T" => shortcutStep

theorem relative (w : List Bool) : debt w<2^w.length*3^ones w :=by
  induction w with
  | nil=>decide
  | cons b w ih=>
    have hp : 0<2^w.length:=by positivity
    have hq : 0<3^ones w:=by positivity
    cases b <;> simp only [debt,ones,List.length_cons,pow_succ,ite_true,
      Bool.false_eq_true,ite_false,Nat.add_zero] <;> nlinarith

def P (i j a b : ℕ) := 2^(j-i)*3^(a-b)
def Q (i j a b : ℕ) := 2^(i-j)*3^(b-a)
def common (i j a b : ℕ) := 2^(min i j)*3^(min a b)

theorem splitP (i j a b : ℕ) : common i j a b*P i j a b=2^j*3^a :=by
  unfold common P
  calc
    _=(2^(min i j)*2^(j-i))*(3^(min a b)*3^(a-b)) :=by ring
    _=_ :=by rw [←pow_add,←pow_add,show min i j+(j-i)=j by omega,show min a b+(a-b)=a by omega]

theorem splitQ (i j a b : ℕ) : common i j a b*Q i j a b=2^i*3^b :=by
  simpa only [common,P,Q,min_comm] using splitP j i b a

theorem limit {i j a b D C : ℕ} (ci : i≤D) (cj : j≤D) (cp : 0<C)
    (ratio : Q i j a b ≤ C*P i j a b) : Q i j a b ≤ C*2^D :=by
  by_cases gap : b≤a
  · have eq : b-a=0:=by omega
    simp only [Q,eq,pow_zero,mul_one]
    exact (Nat.pow_le_pow_right (by decide : 0<2) (show i-j≤D by omega)).trans
      (Nat.le_mul_of_pos_left _ cp)
  · have eq : a-b=0:=by omega
    simp only [P,eq,pow_zero,mul_one] at ratio
    exact ratio.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega)))

theorem cut {i j D y s c t v n : ℕ} (ci : i≤D) (cj : j≤D)
    (hit : T^[i] (y+s*v)=T^[j] n) (cap : n≤c+t*v)
    (ceiling : v≤n ∨ j=0) (room : (y+s+1)*(c+1)*4^D<v) :
    let a:=oddSteps i (y+s*v)
    let b:=oddSteps j n
    Q i j a b≤(y+s+1)*2^D ∧ P i j a b*s≤Q i j a b*t :=by
  let X:=y+s*v
  let a:=oddSteps i X
  let b:=oddSteps j n
  let A:=3^a
  let B:=3^b
  let g:=common i j a b
  let p:=P i j a b
  let q:=Q i j a b
  have factor1 : g*p=2^j*A:=splitP i j a b
  have factor2 : g*q=2^i*B:=splitQ i j a b
  have gp : 0<g:=by dsimp only [g,common];positivity
  have vp : 0<v:=by omega
  have bin : 2^D≤v:=by
    have d : 2^D≤4^D:=Nat.pow_le_pow_left (by decide) D
    exact d.trans ((Nat.le_mul_of_pos_left _ (by positivity : 0<(y+s+1)*(c+1))).trans room.le)
  have eq : 2^j*(A*X+debt (word X i))=2^i*(B*n+debt (word n j)) :=by
    dsimp only [A,B,a,b,oddSteps]
    rw [←WalletInverseDebt.affine,←WalletInverseDebt.affine,show T^[i] X=T^[j] n from hit];ring
  have smallS : debt (word X i)≤2^i*A:=by simpa only [A,a,oddSteps,WalletInverseDebt.length] using (relative (word X i)).le
  have smallR : debt (word n j)≤2^j*B:=by simpa only [B,b,oddSteps,WalletInverseDebt.length] using (relative (word n j)).le
  have bound : q≤(y+s+1)*2^D:=by
    rcases ceiling with lower|rfl
    · apply limit ci cj (by omega)
      have xcap : X+2^i≤(y+s+1)*v:=by
        have ii:2^i≤v:=(Nat.pow_le_pow_right (by decide) ci).trans bin
        have yy:y≤y*v:=Nat.le_mul_of_pos_right _ vp
        dsimp only [X];nlinarith only [ii,yy]
      have cmp : (g*q)*v≤(g*p)*((y+s+1)*v):=by
        rw [factor1,factor2]
        calc
          _ ≤ 2^i*(B*n+debt (word n j)) :=by rw [Nat.mul_assoc];gcongr;nlinarith only [Nat.zero_le (debt (word n j)),Nat.mul_le_mul_left B lower]
          _ = _ :=eq.symm
          _ ≤ 2^j*(A*(X+2^i)) :=by
            apply Nat.mul_le_mul_left
            calc
              _ ≤ A*X+A*2^i:=Nat.add_le_add_left (by simpa only [Nat.mul_comm A] using smallS) _
              _ = _ :=(Nat.mul_add _ _ _).symm
          _ ≤ _ :=by rw [Nat.mul_assoc];gcongr
      have m : g*(q*v)≤g*((y+s+1)*p*v):=by convert cmp using 1 <;> ring
      exact Nat.le_of_mul_le_mul_right (Nat.le_of_mul_le_mul_left m gp) vp
    · have bo : b=0:=rfl
      dsimp only [q,Q];rw [bo,Nat.zero_sub,pow_zero,mul_one,Nat.sub_zero]
      exact (Nat.pow_le_pow_right (by decide) ci).trans (Nat.le_mul_of_pos_left _ (by omega))
  have rest : q*(c+2^j)<v:=by
    have add : c+2^j≤(c+1)*2^D:=by
      have k:=Nat.pow_le_pow_right (by decide : 0<2) cj
      have h:c≤c*2^D:=Nat.le_mul_of_pos_right _ (by positivity)
      nlinarith only [k,h]
    calc
      _ ≤ ((y+s+1)*2^D)*((c+1)*2^D) :=Nat.mul_le_mul bound add
      _ = (y+s+1)*(c+1)*4^D :=by rw [show (4:ℕ)=2*2 by decide,mul_pow];ring
      _ < _ :=room
  have cmp : (g*p)*(s*v)≤(g*q)*(c+t*v+2^j) :=by
    rw [factor1,factor2]
    calc
      _ ≤ 2^j*(A*X+debt (word X i)) :=by dsimp only [X];nlinarith only [Nat.zero_le (2^j*(A*y+debt (word (y+s*v) i)))]
      _ = _ :=eq
      _ ≤ 2^i*(B*(c+t*v+2^j)) :=by
        apply Nat.mul_le_mul_left
        rw [Nat.mul_add]
        exact Nat.add_le_add (Nat.mul_le_mul_left _ cap) (by simpa only [Nat.mul_comm B] using smallR)
      _ = _ :=by ring
  have m:g*((p*s)*v)≤g*((q*t)*v+q*(c+2^j)):=by convert cmp using 1 <;> ring
  have est:=Nat.le_of_mul_le_mul_left m gp
  refine ⟨bound,?_⟩
  change p*s≤q*t
  by_contra! wrong
  have bad:=Nat.mul_le_mul_right v (show q*t+1≤p*s by omega)
  rw [Nat.add_mul,one_mul] at bad
  omega

#print axioms cut
end CollatzConjecture.WalletReducedContact
