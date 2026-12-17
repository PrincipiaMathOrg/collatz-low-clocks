import Collatz.Community.Ledger.WalletReducedContact
namespace CollatzConjecture.WalletReducedLift
open WalletReducedContact (P Q)
open WalletContactTail (oddSteps transport)
local notation "T" => shortcutStep

theorem balance (a b : ℕ) : 3^a*3^(b-a)=3^b*3^(a-b) :=by
  rw [←pow_add,←pow_add,show a+(b-a)=b+(a-b) by omega]

theorem leftCoeff (i j a b : ℕ) : 2^(min i j)*P i j a b=2^j*3^(a-b) :=by
  unfold P
  rw [←Nat.mul_assoc,←pow_add,show min i j+(j-i)=j by omega]

theorem rightCoeff (i j a b : ℕ) : 2^(min i j)*Q i j a b=2^i*3^(b-a) :=by
  unfold Q
  rw [←Nat.mul_assoc,←pow_add,show min i j+(i-j)=i by omega]

theorem lift {i j D y s c t v n : ℕ} (ci : i≤D) (cj : j≤D)
    (hit : T^[i] (y+s*v)=T^[j] n) (cap : n≤c+t*v)
    (ceiling : v≤n ∨ j=0) (room : (y+s+1)*(c+1)*4^D<v) (k : ℕ) :
    let a:=oddSteps i (y+s*v)
    let b:=oddSteps j n
    let v':=v+2^i*3^(b-a)*k
    let n':=n+2^j*3^(a-b)*s*k
    3^(b-a)≤(y+s+1)*2^D ∧ T^[i] (y+s*v')=T^[j] n' ∧ n'≤c+t*v' ∧
      (n<c+t*v → n'<c+t*v') :=by
  let a:=oddSteps i (y+s*v)
  let b:=oddSteps j n
  obtain ⟨q,rate⟩:=WalletReducedContact.cut ci cj hit cap ceiling room
  have q' : 3^(b-a)≤(y+s+1)*2^D :=
    (Nat.le_mul_of_pos_left _ (by positivity : 0<2^(i-j))).trans q
  have rr:=Nat.mul_le_mul_left (2^(min i j)) rate
  rw [←Nat.mul_assoc,←Nat.mul_assoc,leftCoeff,rightCoeff] at rr
  have inc : 2^j*3^(a-b)*s*k≤t*(2^i*3^(b-a)*k) :=by
    calc
      _ ≤ (2^i*3^(b-a)*t)*k :=Nat.mul_le_mul_right k rr
      _ = _ :=by ring
  have sy : y+s*(v+2^i*3^(b-a)*k)=(y+s*v)+2^i*(s*3^(b-a)*k) :=by ring
  have sn : n+2^j*3^(a-b)*s*k=n+2^j*(3^(a-b)*s*k) :=by ring
  refine ⟨q',?_,?_⟩
  · change T^[i] (y+s*(v+2^i*3^(b-a)*k))=T^[j] (n+2^j*3^(a-b)*s*k)
    rw [sy,sn,transport,transport,hit]
    change _+3^a*(s*3^(b-a)*k)=_+3^b*(3^(a-b)*s*k)
    apply congrArg
    calc
      _ = (3^a*3^(b-a))*(s*k) :=by ring
      _ = _ :=by rw [balance];ring
  · change n+2^j*3^(a-b)*s*k≤c+t*(v+2^i*3^(b-a)*k) ∧ _
    rw [Nat.mul_add,←Nat.add_assoc]
    exact ⟨Nat.add_le_add cap inc,fun under=>Nat.add_lt_add_of_lt_of_le under inc⟩

#print axioms lift
end CollatzConjecture.WalletReducedLift
