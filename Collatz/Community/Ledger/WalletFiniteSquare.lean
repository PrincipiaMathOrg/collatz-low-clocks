import Collatz.Community.Ledger.WalletWholeH1
namespace CollatzConjecture.WalletFiniteSquare
structure Pair where
  first : ℕ
  second : ℕ
deriving DecidableEq
def rate (p : Pair) := p.second-p.first
def atLift (p : Pair) (k : ℕ) := p.first+rate p*k
def step (p : Pair) : Pair :=⟨shortcutStep p.first,shortcutStep p.second⟩
def run (p : Pair) : ℕ→Pair
  | 0 => p
  | j+1 => run (step p) j
theorem value (p : Pair) (j : ℕ) :
    (run p j).first=shortcutStep^[j] p.first ∧ (run p j).second=shortcutStep^[j] p.second :=by
  induction j generalizing p with
  | zero=>exact ⟨rfl,rfl⟩
  | succ j ih=>exact ih (step p)
def localCurve (z a c t : ℕ) := z+2^c*a*t
def initial (z a c d r : ℕ) : Pair :=⟨localCurve z a c r,localCurve z a c (r+2^d)⟩
theorem transfer (z a c d r k i : ℕ) (bound : i ≤ c+d) :
    shortcutStep^[i] (localCurve z a c (r+2^d*k))=atLift (run (initial z a c d r) i) k :=by
  let root:=localCurve z a c r
  let s:=2^(c+d-i)*a
  have pow : 2^c*2^d=2^i*2^(c+d-i) :=by rw [←pow_add,←pow_add,show i+(c+d-i)=c+d by omega]
  have line (u : ℕ) : localCurve z a c (r+2^d*u)=root+2^i*(s*u) :=by
    dsimp only [localCurve,root,s]
    calc
     _ = z+2^c*a*r+(2^c*2^d)*(a*u) :=by ring
     _ = _ :=by rw [pow];ring
  have one : localCurve z a c (r+2^d)=root+2^i*s :=by simpa only [Nat.mul_one] using line 1
  rw [line,shortcutIterate_add_pow]
  unfold atLift rate;rw [(value _ _).1,(value _ _).2]
  dsimp only [initial];rw [one,shortcutIterate_add_pow]
  change shortcutStep^[i] root+shortcutSlope i root*(s*k) = shortcutStep^[i] root+
    (shortcutStep^[i] root+shortcutSlope i root*s-shortcutStep^[i] root)*k
  rw [Nat.add_sub_cancel_left];dsimp only [s];ring

def exceeds (p q : Pair) := q.first ≤ p.first ∧ rate q-rate p ∣ p.first-q.first
def possible (p q : Pair) : Bool :=
  if rate p<rate q then decide (q.first ≤ p.first ∧ (rate q-rate p)∣(p.first-q.first))
  else if rate q<rate p then decide (p.first ≤ q.first ∧ (rate p-rate q)∣(q.first-p.first))
  else decide (p.first=q.first)
private theorem witness {p q : Pair} (lt : rate p<rate q) {n : ℕ} (hit : atLift p n=atLift q n) :
    q.first ≤ p.first ∧ (rate q-rate p)∣(p.first-q.first) :=by
  have rates :=Nat.sub_add_cancel lt.le
  have add : (rate q-rate p)*n+rate p*n=rate q*n :=by rw [←Nat.add_mul,rates]
  unfold atLift at hit
  exact ⟨by omega,n,by omega⟩
theorem sound {p q : Pair} {n : ℕ} (hit : atLift p n=atLift q n) : possible p q=true :=by
  unfold possible;split
  next lt=>exact decide_eq_true (witness lt hit)
  next nlt=>
    split
    next lt=>exact decide_eq_true (witness lt hit.symm)
    next ngt=>
      have eq : rate p=rate q:=by omega
      unfold atLift at hit;rw [eq] at hit;exact decide_eq_true (Nat.add_right_cancel hit)

def edges (L U : Pair) : ℕ→Pair→Pair→Bool
  | 0, _, _ => true
  | h+1, p, q => !possible L q && !possible p U && edges L U h (step p) (step q)

theorem edges_sound {L U p q : Pair} {h : ℕ} (ok : edges L U h p q=true) {j : ℕ} (early : j<h) :
    possible L (run q j)=false ∧ possible (run p j) U=false :=by
  induction h generalizing p q j with
  | zero=>omega
  | succ h ih=>
    simp only [edges,Bool.and_eq_true,Bool.not_eq_true'] at ok
    cases j with
    | zero=>exact ok.1
    | succ j=>exact ih ok.2 (by omega)

def screen (p q : Pair) (h : ℕ) (win : Bool) : Bool :=
 let l:=run p (h+1);let u:=run q (h+1)
 edges l u (h+1) p q && !possible (run p h) (run q h) &&
 (if win then decide (l=u) else !possible l u)
#print axioms transfer
#print axioms sound
end CollatzConjecture.WalletFiniteSquare
