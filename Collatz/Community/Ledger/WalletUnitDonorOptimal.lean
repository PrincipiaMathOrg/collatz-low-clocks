import Collatz.Community.Ledger.WalletUnitDonorCone
namespace CollatzConjecture.WalletUnitDonorOptimal
open WalletUnitDonorArithmetic
open private scaled priced enough next_pow from Collatz.Community.Ledger.WalletUnitDonorCone
local notation "T" => shortcutStep

private theorem pure {P : ℕ→Prop} (inv : ∀ x,P x↔P (T x)) (x a b : ℕ) :
    Label P (x*(2^a*3^b)) ↔ Label P (x*2^(a+2*b)) :=by
  have h:=(shrink inv (x*2^a) b).symm
  rw [pow_add,pow_mul]
  convert h using 1 <;> congr 1 <;> ring

private theorem normalize {P : ℕ→Prop} (inv : ∀ x,P x↔P (T x)) (x a b L : ℕ)
    (bound : 2*L≤a+2*b) : Label P (x*(2^a*3^b)) ↔ Label P (x*(2^(a+2*b-2*L)*3^L)) :=by
  apply (pure inv x a b).trans
  have h:=(pure inv x (a+2*b-2*L) L).symm
  rwa [show a+2*b-2*L+2*L=a+2*b by omega] at h

private theorem path {P : ℕ→Prop} (inv : ∀ n,P n↔P (T n)) (x e l : ℕ)
    (paid : ∀ i,i<l → Q P (1+8*(x*2^(e+i)))) :
    Label P (8*(x*2^e)) ↔ Label P (8*(x*2^(e+l))) :=by
  induction l with
  | zero=>simp
  | succ l ih=>
    apply (ih (fun v hv=>paid v (by omega))).trans
    have al:=(half inv (x*2^(e+l)) (paid l (by omega))).symm
    rw [show e+(l+1)=e+l+1 by omega,pow_succ]
    convert al using 1 <;> congr 1 <;> ring

structure Trace where
  H : ℕ
  small : ℕ
  large : ℕ

def trace (b h k : ℕ) : Trace :=
  let H:=max h k
  let a:=H-h+2*shortcutOddCount h b
  let c:=H-k+2*(shortcutOddCount k (9*b-1)+2)
  ⟨H,min a c,max a c⟩

def Trace.length (p : Trace) :=p.large-p.small
def Trace.level (p : Trace) :=p.small/2
def Trace.start (p : Trace) :=p.small-2*p.level
def Trace.top (p : Trace) :=2^(p.large-2*p.level)*3^p.level
def rounds (b C depth : ℕ) (p : Trace) :=
  max (3*((C*(2+8*p.top)).log2+1)+2) (max depth (b.log2+1))
def bits (b h k C depth : ℕ) :=(trace b h k).H+3+2*rounds b C depth (trace b h k)
def donor (b h k C depth t i : ℕ) :=
  let p:=trace b h k
  1+8*(3^(rounds b C depth p)*t*(3^p.level*2^(p.start+i)))

theorem buy {b h k : ℕ} (bp : 0<b) (lo : T^[h] b=1) (hi : T^[k] (9*b-1)=1)
    (C depth t : ℕ) {P : ℕ→Prop} (inv : ∀ n,P n↔P (T n))
    (fund : ∀ i,i<(trace b h k).length → Q P (donor b h k C depth t i)) :
    Q P (b+2^(bits b h k C depth)*t) :=by
  let H:=max h k
  let a:=H-h
  let c:=H-k
  let p:=shortcutOddCount h b
  let q:=shortcutOddCount k (9*b-1)+2
  let G:=a+2*p
  let D:=c+2*q
  let L:=min G D /2
  let j:=rounds b C depth (trace b h k)
  let M:=bits b h k C depth
  have hl : h+a=H :=by dsimp [H,a];omega
  have hu : k+c=H :=by dsimp [H,c];omega
  have low:=scaled b h a j t lo
  have high:=scaled (9*b-1) k c j (9*t) hi
  rw [hl] at low;rw [hu] at high
  have top : 9*(b+2^M*t)-1=(9*b-1)+2^M*(9*t) :=by rw [Nat.mul_add,Nat.mul_left_comm];omega
  change T^[h] (b+2^M*t)=1+4^j*(8*((2^a*3^p)*t)) at low
  change T^[k] ((9*b-1)+2^M*(9*t))=1+4^j*(8*((2^c*3^(shortcutOddCount k (9*b-1)))*(9*t))) at high
  rw [←top,show (2^c*3^(shortcutOddCount k (9*b-1)))*(9*t)=2^c*3^q*t by dsimp only [q];rw [pow_add];ring] at high
  let x:=3^j*t*3^L
  have nrm (a p : ℕ) (bound : 2*L≤a+2*p) :
      Label P (4^j*(8*((2^a*3^p)*t))) ↔ Label P (8*(x*2^(a+2*p-2*L))) :=by
    apply (shrink inv _ j).trans
    have hit:=normalize inv (8*(3^j*t)) a p L bound
    dsimp only [x]
    convert hit using 1 <;> congr 1 <;> ring
  have bounded : 2*L ≤ min G D :=by dsimp only [L];omega
  have l:=nrm a p (bounded.trans (min_le_left ..))
  have r:=nrm c q (bounded.trans (min_le_right ..))
  let e:= min G D-2*L
  let steps:= max G D-min G D
  have line:=path inv x e steps (by
    intro i il
    have receipt:=fund i il
    change Q P (1+8*(3^j*t*(3^L*2^(e+i)))) at receipt
    dsimp only [x];simpa only [Nat.mul_assoc] using receipt)
  have finish : e+steps=max G D-2*L :=by dsimp only [e,steps];omega
  rw [finish] at line
  have conn : Label P (8*(x*2^(G-2*L))) ↔ Label P (8*(x*2^(D-2*L))) :=by
    by_cases order : G≤D
    · simpa only [e,min_eq_left order,max_eq_right order] using line
    · have rev : D≤G :=by omega
      simpa only [e,min_eq_right rev,max_eq_left rev] using line.symm
  have lh:=walk inv h (b+2^M*t)
  have rh:=walk inv k (9*(b+2^M*t)-1)
  rw [low] at lh;rw [high] at rh
  exact lh.trans (l.trans (conn.trans (r.symm.trans rh.symm)))

theorem affordable (b h k C depth t i : ℕ) (tp : 0<t) (idx : i<(trace b h k).length) :
    C*(donor b h k C depth t i+1)<b+2^(bits b h k C depth)*t :=by
  let p:=trace b h k
  let A:=(C*(2+8*p.top)).log2+1
  let j:=rounds b C depth p
  have order : p.small≤p.large :=by dsimp [p,trace];omega
  have lab : 2*p.level≤p.small :=by dsimp [Trace.level];omega
  have bound : (3^p.level*2^(p.start+i))≤p.top :=by
    unfold Trace.top
    rw [Nat.mul_comm]
    apply Nat.mul_le_mul_right
    apply Nat.pow_le_pow_right (by decide)
    change i<p.large-p.small at idx
    dsimp only [Trace.start];omega
  have pay:=priced C p.top j A (next_pow _) (enough _ _ (by dsimp [rounds,j,A];omega)) t _ tp bound
  have small : 4^j≤2^(bits b h k C depth) :=by
    rw [show (4:ℕ)^j=2^(2*j) from (pow_mul 2 2 j).symm]
    apply Nat.pow_le_pow_right (by decide);dsimp only [bits,p,j];omega
  exact pay.trans_le ((Nat.mul_le_mul_right t small).trans (Nat.le_add_left ..))

theorem unit (b h k C depth t i : ℕ) : (donor b h k C depth t i)%9=1 :=by
  let p:=trace b h k
  let j:=rounds b C depth p
  have two : 2≤j :=by dsimp [j,rounds];omega
  obtain ⟨r,eq⟩:=Nat.exists_eq_add_of_le two
  change (1+8*(3^j*t*(3^p.level*2^(p.start+i))))%9=1
  rw [eq,pow_add]
  rw [show 1+8*(3^2*3^r*t*(3^p.level*2^(p.start+i)))=
    1+9*(8*3^r*t*(3^p.level*2^(p.start+i))) by ring];simp

#print axioms buy
#print axioms affordable
#print axioms unit
end CollatzConjecture.WalletUnitDonorOptimal
