import Collatz.Community.Ledger.WalletPairedWords
namespace CollatzConjecture.WalletPairedMoves
open WalletPairedWords
set_option maxHeartbeats 600000
private theorem parity_pair {x y : ℕ} {c : ℤ} (k : ℕ) (rule : (y:ℤ)=3^k*(x:ℤ)+c) :
    (y:ℤ)%2=((x:ℤ)%2+c)%2:=by
  obtain ⟨s,ss⟩:=(show Odd (3:ℤ) by decide).pow (n:=k)
  have e : (3:ℤ)^k*x=2*(s*x)+x:=by rw [ss];ring
  rw [rule,e];omega
private theorem charge (x e : ℕ) (bit : x%2=e) :
    2*(shortcutStep x:ℤ)=(1+2*(e:ℤ))*x+e:=by
  rcases (show e=0 ∨ e=1 by omega) with rfl|rfl
  · simpa using even_step bit
  · simpa using odd_step bit
private theorem combine {u v X Y A D e f k l c z : ℤ}
    (start : v=k*u+c) (left : 2*X=A*u+e) (right : 2*Y=D*v+f)
    (scale : D*k=l*A) (off : D*c+f=l*e+2*z) : Y=l*X+z:=by
  have equal : 2*Y=2*(l*X+z):=calc
    _ = D*(k*u+c)+f :=right.trans (congrArg (fun a=>D*a+f) start)
    _ = (D*k)*u+(D*c+f) :=by ring
    _ = (l*A)*u+(l*e+2*z) :=by rw [scale,off]
    _ = l*(A*u+e)+2*z :=by ring
    _ = 2*(l*X+z) :=by rw [←left];ring
  omega
theorem branch {k l : ℕ} {c z : ℤ} {e f : ℕ} (es : e<2)
    (bits : ((e:ℤ)+c)%2=(f:ℤ))
    (scale : (1+2*(f:ℤ))*3^k=3^l*(1+2*(e:ℤ)))
    (off : (1+2*(f:ℤ))*c+f=3^l*e+2*z) (ok : Solved l z) : Solved k c:=by
  intro p q rel
  obtain ⟨i,is_,pick⟩:=choose p e es
  apply back is_;apply ok;intro t;rw [change,change]
  let x:=val p (i+2*t)
  let y:=val q (i+2*t)
  have rule : (y:ℤ)=3^k*(x:ℤ)+c:=rel _
  have xp : x%2=e:=parity p t pick
  have yp : y%2=f:=by
    have a:=parity_pair k rule
    have xz : (x:ℤ)%2=(e:ℤ):=by exact_mod_cast xp
    rw [xz,bits] at a;exact_mod_cast a
  exact combine rule (charge x e xp) (charge y f yp) scale off
theorem halve {k : ℕ} {c : ℤ} (ev : c%2=0) (ok : Solved k (c/2)) : Solved k c :=
  branch (e:=0) (f:=0) (by decide) (by simpa using ev) (by ring) (by simp;omega) ok
theorem lower {k : ℕ} {c : ℤ} (odd : c%2=1) (ok : Solved k ((c-3^k)/2)) : Solved (k+1) c:=by
  apply branch (e:=1) (f:=0) (z:=(c-3^k)/2) (l:=k) (by decide) (by omega) (by rw [pow_succ];ring) _ ok
  obtain ⟨r,rr⟩:=(show Odd (3:ℤ) by decide).pow (n:=k)
  simp only [Nat.cast_zero,Nat.cast_one,mul_zero,add_zero,one_mul,mul_one];omega
theorem escape (k : ℕ) (ok : Solved k ((1-3^k)/2)) : Solved k 0:=by
  apply branch (e:=1) (f:=1) (z:=(1-3^k)/2) (l:=k) (by decide) (by decide) (by ring) _ ok
  obtain ⟨r,rr⟩:=(show Odd (3:ℤ) by decide).pow (n:=k)
  simp only [mul_zero,zero_add,Nat.cast_one,mul_one];omega
theorem raise {c : ℤ} (odd : c%2=1) (ok : Solved 1 ((3*c+1)/2)) : Solved 0 c:=by
  apply branch (e:=0) (f:=1) (z:=(3*c+1)/2) (l:=1) (by decide) (by simpa using odd) (by decide) _ ok
  norm_num;omega
#print axioms branch
end CollatzConjecture.WalletPairedMoves
