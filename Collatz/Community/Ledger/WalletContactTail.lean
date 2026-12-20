import Collatz.Community.Ledger.WalletActualDebt
namespace CollatzConjecture.WalletContactTail
open WalletInverseDebt (word ones debt)
local notation "T" => shortcutStep

def oddSteps (j x : ℕ) := ones (word x j)

theorem transport (x j k : ℕ) : T^[j] (x+2^j*k)=T^[j] x+3^(oddSteps j x)*k :=by
  have l:=WalletScaledSignedLift.physical (q:=1) (n:=x+2^j*k) (j:=j)
    (x:=(x:ℤ)) (u:=(k:ℤ)) (by decide) (by push_cast;ring)
  have base:=WalletInverseDebt.labels (q:=1) (by decide) x j
  simp only [Nat.cast_one,one_mul] at base l
  rw [base] at l
  dsimp only at l
  unfold oddSteps
  exact_mod_cast l

theorem slope {c t y s v n i j h : ℕ} (ci : i≤h) (cj : j≤h)
    (hit : T^[i] (y+s*v)=T^[j] n) (buy : n≤c+t*v) (large : (c+1)*6^h<v) :
    2^j*3^(oddSteps i (y+s*v))*s≤2^i*3^(oddSteps j n)*t :=by
  let X:=y+s*v
  let A:=3^(oddSteps i X)
  let B:=3^(oddSteps j n)
  let ds:=debt (word X i)
  let dr:=debt (word n j)
  have src : 2^i*T^[i] X=A*X+ds:=WalletInverseDebt.affine i X
  have receiver : 2^j*T^[j] n=B*n+dr:=WalletInverseDebt.affine j n
  have same : 2^j*(A*X+ds)=2^i*(B*n+dr) :=by
    rw [←src,←receiver,show T^[i] X=T^[j] n from hit];ring
  have ob : oddSteps j n≤h :=by
    have o:=WalletActualDebt.odds_le (word n j)
    rw [WalletInverseDebt.length] at o
    exact o.trans cj
  have db : dr≤3^h :=by
    have d:=WalletActualDebt.debt_lt (word n j)
    rw [WalletInverseDebt.length] at d
    exact d.le.trans (Nat.pow_le_pow_right (by decide) cj)
  have bb : B≤3^h:=Nat.pow_le_pow_right (by decide) ob
  have room : 2^i*(B*c+dr)≤(c+1)*6^h :=by
    calc
      _ ≤ 2^h*(3^h*c+3^h) :=by gcongr <;> exact Nat.pow_le_pow_right (by decide) ci
      _ = _ :=by rw [show (6:ℕ)=2*3 by decide,mul_pow];ring
  have est : (2^j*A*s)*v≤(2^i*B*t)*v+2^i*(B*c+dr) :=by
    calc
      _ ≤ 2^j*(A*X+ds) :=by dsimp only [X];nlinarith only [Nat.zero_le (2^j*(A*y+ds))]
      _ = 2^i*(B*n+dr) :=same
      _ ≤ 2^i*(B*(c+t*v)+dr) :=by gcongr
      _ = _ :=by ring
  change 2^j*A*s≤2^i*B*t
  by_contra! neg
  have bad:=Nat.mul_le_mul_right v (show 2^i*B*t+1≤2^j*A*s by omega)
  rw [Nat.add_mul,one_mul] at bad
  omega

theorem lift {c t y s v n i j h : ℕ} (ci : i≤h) (cj : j≤h)
    (hit : T^[i] (y+s*v)=T^[j] n) (buy : n≤c+t*v) (large : (c+1)*6^h<v) (k : ℕ) :
    let a:=oddSteps i (y+s*v)
    let b:=oddSteps j n
    let v':=v+2^i*3^b*k
    let n':=n+2^j*3^a*s*k
    T^[i] (y+s*v')=T^[j] n' ∧ n'≤c+t*v' ∧ (n<c+t*v → n'<c+t*v') :=by
  let a:=oddSteps i (y+s*v)
  let b:=oddSteps j n
  have rate : 2^j*3^a*s≤2^i*3^b*t :=slope ci cj hit buy large
  have left : y+s*(v+2^i*3^b*k)=(y+s*v)+2^i*(s*3^b*k) :=by ring
  have right : n+2^j*3^a*s*k=n+2^j*(3^a*s*k) :=by ring
  have inc : (2^j*3^a*s)*k≤t*(2^i*3^b*k) :=by
    calc
      _ ≤ (2^i*3^b*t)*k :=Nat.mul_le_mul_right k rate
      _ = _ :=by ring
  dsimp only
  change T^[i] (y+s*(v+2^i*3^b*k))=T^[j] (n+2^j*3^a*s*k) ∧ _
  constructor
  · rw [left,right,transport,transport,hit];dsimp only [a,b];ring
  · change n+2^j*3^a*s*k≤c+t*(v+2^i*3^b*k) ∧ _
    rw [Nat.mul_add,←Nat.add_assoc]
    exact ⟨Nat.add_le_add buy inc,fun st=>Nat.add_lt_add_of_lt_of_le st inc⟩

#print axioms slope
#print axioms lift
end CollatzConjecture.WalletContactTail
