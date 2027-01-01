import Collatz.Community.Ledger.WalletDistinctPrefix
import Collatz.Community.Ledger.WalletPairedAll
import Collatz.Community.Ledger.Row314GlobalLinearPrice
import Collatz.Community.Ledger.Row314ResidualBuyerRank
import Collatz.Community.Ledger.Row314BatchMixedPrice
import Collatz.Community.Ledger.Row314Ray40ThreeGates

/-!
# Dense purchases on the power window at the original price

After the long all-odd run the relevant labels are repunits.
The surviving shift is fixed. We lift a dyadic coalescence
of two ordinary affine forms through the exponential parameter.
-/
namespace CollatzConjecture.PowerWindowDense
open Function
open WalletPairedWords (Arm val)
open WalletPairedAll (Compatible every)
open Row314CommonRank (parent)
open Row314PrepaidFrontier (old)
open Row314ResidualBuyerRank (Source)
open private Extra from Collatz.Community.Ledger.Row314CrossedFloorBatchCriterion
set_option maxHeartbeats 5400000
set_option maxRecDepth 42000
set_option exponentiation.threshold 8192

variable {x y z a b c d n u v w k j h m r s i D : ℕ}
def Mode (j b : ℕ) := 2≤ j ∧ ∃ v : ℕ, Odd v ∧ b=1+2^j*v

theorem even_power (p : 0< d) : ∃ j, Mode j (3^(2*d)) := by
  have z : 1<(3:ℕ)^(2*d) := by
    have h:=Nat.pow_lt_pow_right (by decide : 1<(3:ℕ)) (by omega : 0<2*d)
    simpa using h
  have q : 3^(2*d)%4=1 := by
    rw [pow_mul]
    have w:=Nat.ModEq.pow d (by decide : 3^2 ≡ 1 [MOD 4])
    rw [one_pow] at w
    exact w
  obtain ⟨k,m,o,c⟩:=Nat.exists_eq_two_pow_mul_odd
    (by omega : (3:ℕ)^(2*d)-1≠0)
  have j : 2≤ k := by
    have u:=Nat.odd_iff.mp o
    by_contra! a
    rcases (show k=0 ∨ k=1 by omega) with rfl|rfl <;> norm_num at c <;> omega
  exact ⟨k,j,m,o,by omega⟩

theorem square (h : Mode j b) : Mode (j+1) (b*b) := by
  obtain ⟨l,v,o,rfl⟩:=h
  obtain ⟨s,rfl⟩:=Nat.exists_eq_add_of_le l
  refine ⟨by omega,v+2*(2^s*v*v),?_,?_⟩
  · rw [Nat.odd_iff] at o ⊢
    omega
  rw [pow_succ,pow_add 2 2]
  ring

theorem phase (h : Mode j b) (k : ℕ) : Mode (j+k) (b^(2^k)) := by
  induction k with
  | zero => simpa
  | succ k ih =>
    rw [pow_succ,pow_mul,pow_two]
    exact square ih

theorem multiple (h : Mode j b) (k t : ℕ) :
    ∃ y, b^(2^k*t)=1+2^(j+k)*y := by
  obtain ⟨_,v,_,r⟩:=phase h k
  rw [pow_mul,r]
  induction t with
  | zero => exact ⟨0,by simp⟩
  | succ t ih =>
    obtain ⟨y,w⟩:=ih
    refine ⟨y+v+2^(j+k)*y*v,?_⟩
    rw [pow_succ,w]; ring

theorem digit (o : Odd a) (w : ℕ) (i : ℕ) (b : i<2) :
    ∃ e<2, ∃ z, w+e*a=i+2*z := by
  have h:=Nat.odd_iff.mp o
  by_cases c : w%2=i
  · exact ⟨0,by decide,w/2,by simp only [zero_mul];omega⟩
  exact ⟨1,by decide,(w+a)/2,by simp only [one_mul];omega⟩

theorem choose_bit (h : Mode j b) (p : Odd b) (o : Odd a)
    (k r : ℕ) (c : r<2^k) :
    ∃ l<2^k, ∃ w, a*b^l=a+2^j*(r+2^k*w) := by
  induction k generalizing r with
  | zero =>
    have e : r=0 := by simpa using c
    exact ⟨0,by decide,0,by simp [e]⟩
  | succ k ih =>
    have y : 0<(2:ℕ)^k := by positivity
    obtain ⟨l,u,w,g⟩:=ih (r%2^k) (Nat.mod_lt _ y)
    obtain ⟨_,v,d,hv⟩:=phase h k
    have q : r/2^k<2 := by
      rw [Nat.div_lt_iff_lt_mul y, Nat.mul_comm]
      rwa [pow_succ] at c
    obtain ⟨e,f,z,eq⟩:=digit ((o.mul (p.pow (n:=l))).mul d) w _ q
    have delta : a*b^(l+e*2^k)=a*b^l+2^(j+k)*(e*(a*b^l*v)) := by
      rcases (show e=0 ∨ e=1 by omega) with rfl|rfl
      · simp
      rw [one_mul,pow_add,hv]
      ring
    refine ⟨l+e*2^k,?_,z,?_⟩
    · rw [pow_succ]
      rcases (show e=0 ∨ e=1 by omega) with rfl|rfl <;> simp only [zero_mul,one_mul] <;> omega
    rw [delta,pow_add,pow_succ]
    calc
      _ = a+2^j*(r%2^k+2^k*(w+e*(a*b^l*v))) := by rw [g];ring
      _ = a+2^j*((r%2^k+2^k*(r/2^k))+(2^k*2)*z) := by rw [eq];ring
      _ = _ := by rw [Nat.mod_add_div]

theorem rotate (h : Mode j b) (p : Odd b) (o : Odd a)
    (k r : ℕ) (c : r<2^k) :
    ∃ l<2^k, ∀ t, ∃ w, a*b^(l+2^k*t)=a+2^j*(r+2^k*w) := by
  obtain ⟨l,u,z,g⟩:=choose_bit h p o k r c
  refine ⟨l,u,fun t => ?_⟩
  obtain ⟨v,e⟩:=multiple h k t
  refine ⟨z+a*b^l*v,?_⟩
  rw [pow_add,e,pow_add 2 j k]
  calc
    _ = a*b^l+2^j*2^k*(a*b^l*v) := by ring
    _ = _ := by rw [g];ring

def patch (d : ℕ) : Arm := ⟨3^d-1,3^d,(by decide : Odd (3:ℕ)).pow⟩
def line : Arm := ⟨0,1,by decide⟩

theorem relation (d : ℕ) : Compatible (patch d) line := by
  refine ⟨0,d,?_⟩
  change 3^0*3^d=3^d*1
  rw [pow_zero,one_mul,mul_one]

theorem patch_value (d x : ℕ) : val (patch d) x=3^d*(x+1)-1 := by
  change 3^d-1+3^d*x=3^d*(x+1)-1
  rw [Nat.mul_add,Nat.mul_one]
  have : 0<(3:ℕ)^d:=by positivity
  omega

def Merge (d h z : ℕ) :=
  shortcutStep^[h] (3^d*z-1) = shortcutStep^[h] (z-1)

theorem longer (e : Merge d h z) (l : h≤ k) : Merge d k z := by
  obtain ⟨s,rfl⟩:=Nat.exists_eq_add_of_le l
  unfold Merge at e ⊢
  rw [Nat.add_comm h s,iterate_add_apply,iterate_add_apply,e]

theorem cylinder (d s j : ℕ) :
    ∃ k r, r<2^k ∧ ∀ v, Merge d (j+k) (s+2^j*(r+2^k*v)+1) := by
  obtain ⟨k,r,l,h⟩:=every (relation d) j s 1 (by decide)
  refine ⟨k,r,l,fun v => ?_⟩
  have m:=h v
  simp only [Nat.mul_one,Nat.add_comm k j,patch_value] at m
  unfold Merge
  rw [Nat.add_sub_cancel]
  have id (x : ℕ) : val line x=x := by
    change 0+1*x=x
    rw [one_mul,zero_add]
  rw [id] at m
  exact m

theorem within (l : r<2^k) (n : u<2^h) : r+2^k*u<2^(k+h) := by
  rw [pow_add]
  have m:=Nat.mul_le_mul_left (2^k) (Nat.succ_le_of_lt n)
  rw [Nat.mul_succ] at m
  omega

theorem many (D : ℕ → ℕ) (N s j : ℕ) :
    ∃ k r, r<2^k ∧ ∀ v i, i< N →
      Merge (D i) (j+k) (s+2^j*(r+2^k*v)+1) := by
  induction N with
  | zero => exact ⟨0,0,by decide,fun _ _ h => (Nat.not_lt_zero _ h).elim⟩
  | succ N ih =>
    obtain ⟨k,r,l,w⟩:=ih
    obtain ⟨h,u,m,p⟩:=cylinder (D N) (s+2^j*r) (j+k)
    refine ⟨k+h,r+2^k*u,within l m,fun v i a => ?_⟩
    by_cases b : i=N
    · subst i
      rw [show s+2^j*(r+2^k*u+2^(k+h)*v)+1=s+2^j*r+2^(j+k)*(u+2^h*v)+1 by
        rw [pow_add,pow_add];ring,←Nat.add_assoc j k h]
      exact p v
    rw [show r+2^k*u+2^(k+h)*v=r+2^k*(u+2^h*v) by rw [pow_add];ring]
    exact longer (w _ _ (by omega)) (by omega)

theorem on_powers (D : ℕ → ℕ) (N a : ℕ) (p : 0< d) :
    ∃ k r J, r<2^k ∧ ∀ t i, i< N →
      Merge (D i) J (3^(a+2*d*(r+2^k*t))) := by
  obtain ⟨j,h⟩:=even_power p
  obtain ⟨k,r,l,w⟩:=many D N (3^a-1) j
  have o : Odd (3:ℕ) := by decide
  obtain ⟨u,m,f⟩:=rotate h o.pow (o.pow (n:=a)) k r l
  refine ⟨k,u,j+k,m,fun t i e => ?_⟩
  obtain ⟨v,b⟩:=f t
  have g : 0<(3:ℕ)^a:=by positivity
  rw [pow_add,pow_mul,b]
  have c : 3^a+2^j*(r+2^k*v)=3^a-1+2^j*(r+2^k*v)+1 := by omega
  rw [c]
  exact w v i e

/-! ## Actual Shield inputs and prices -/

def H (q : ℕ) := 4660752673333325+11118121133111046*q
def E (q : ℕ) := 4660752673329228+11118121133111046*q
def shift (i : ℕ) := 4097+11118121133111046*i
def C (q : ℕ) := 2^(H q)
def X (q : ℕ) := 2^(E q)
def tick (q : ℕ) := C q / 3486784401
def index (q : ℕ) := 1399619584+2147483648*tick q
abbrev buyer (q : ℕ) := parent (index q)

def binary : List ℕ → ℕ
  | [] => 0
  | d::l => binary l*2+d

def residue (M : ℕ) : List ℕ → ℕ
  | [] => 1%M
  | d::l => ((residue M l)^2*2^d)%M

theorem correct (M : ℕ) (l : List ℕ) :
    2^(binary l)%M=residue M l := by
  induction l with
  | nil => simp [residue,binary]
  | cons d l ih =>
    have a : 2^binary l ≡ residue M l [MOD M] := by
      change _%M=_%M
      rw [← ih, Nat.mod_mod]
    simp only [binary,residue,pow_add,pow_mul]
    exact (a.pow 2).mul (Nat.ModEq.refl _)

theorem cert {n a : ℕ} (l : List ℕ) (v : binary l=n) (w : residue 16677181699666569 l=a) :
    2^n%16677181699666569=a := by rw [← v,correct,w]

theorem seq_mod {a d u M : ℕ} (p : 1< M) (f : 2^a%M=u) (g : 2^d%M=1) (q : ℕ) :
    2^(a+d*q)%M=u := by
  have o : 2^d ≡ 1 [MOD M] := by
    change _%M=1%M
    rwa [Nat.mod_eq_of_lt p]
  have v := o.pow q
  rw [one_pow] at v
  rw [pow_add,pow_mul,show (2^a*(2^d)^q)%M=(2^a*1)%M from
      (Nat.ModEq.refl _).mul v, Nat.mul_one,f]

theorem strong_phase (q : ℕ) : C q%16677181699666569=11137921367446976 :=
  seq_mod (a:=4660752673333325) (d:=11118121133111046) (by decide)
    (cert [1,0,1,1,0,0,1,0,0,0,0,0,0,1,1,1,0,1,0,1,1,1,1,0,1,1,0,1,0,0,0,0,0,1,1,1,0,1,1,1,0,1,1,1,0,0,0,1,0,0,0,0,1] (by decide +kernel) (by decide +kernel))
    (cert [0,1,1,0,0,0,0,0,1,1,1,0,1,1,1,0,1,0,1,0,1,1,0,1,0,0,1,1,0,0,1,0,1,1,1,1,1,0,1,1,1,1,1,1,1,1,1,0,1,1,1,0,0,1] (by decide +kernel) (by decide +kernel)) q

theorem full_param (q : ℕ) :
    C q=11137921367446976+16677181699666569*(C q/16677181699666569) := by
  rw [← strong_phase q]
  exact (Nat.mod_add_div _ _).symm

theorem phase_C (q : ℕ) : C q%3486784401=2272507052 := by
  have p:=full_param q
  omega

theorem param (q : ℕ) : C q=2272507052+3486784401*tick q := by
  rw [← phase_C q]
  exact (Nat.mod_add_div _ _).symm

theorem physical (q : ℕ) : buyer q=403090440274+618475290624*tick q := by
  unfold buyer parent index
  omega

theorem core (q : ℕ) : 3^18*buyer q+10131568286=2^36*C q := by
  rw [physical,param]
  norm_num
  omega

/-- The positive parameter in the original power-window progression. -/
theorem ray (q : ℕ) :
    ∃ v : ℕ, 0< v ∧
      2^(4660752673333329+11118121133111046*q)=11434924882485926+3^34*v ∧
      buyer q=126768278387294290+184884258895036416*v := by
  let v:=10+16*(C q/16677181699666569)
  have p:=full_param q
  have f:=core q
  refine ⟨v,by unfold v;omega,?_,?_⟩
  · rw [show 4660752673333329+11118121133111046*q=H q+4 by unfold H;omega, pow_add]
    change C q*16=11434924882485926+16677181699666569*v
    unfold v
    omega
  norm_num at f
  unfold v
  omega

theorem arms (w : ℕ) :
    shortcutStep^[36] (403090440274+618475290624*w)=9*(2272507052+3486784401*w)-1 ∧
    shortcutStep^[36] (9*(403090440274+618475290624*w)-1)=2272507052+3486784401*w := by
  constructor
  · have a : shortcutStep^[36] 403090440274=20452563467 := by decide +kernel
    have b : shortcutSlope 36 403090440274=3^20 := by decide +kernel
    rw [show 403090440274+618475290624*w=403090440274+2^36*(9*w) by norm_num;omega,
      shortcutIterate_add_pow,a,b]
    norm_num
    omega
  have a : shortcutStep^[36] 3627813962465=2272507052 := by decide +kernel
  have b : shortcutSlope 36 3627813962465=3^16 := by decide +kernel
  rw [show 9*(403090440274+618475290624*w)-1=3627813962465+2^36*(81*w) by norm_num;omega,
    shortcutIterate_add_pow,a,b]
  norm_num
  omega

theorem clock (q : ℕ) :
    shortcutStep^[36] (buyer q)=9*C q-1 ∧ shortcutStep^[36] (9*buyer q-1)=C q := by
  rw [physical,param]
  exact arms _

theorem proper (q : ℕ) : 0< X q ∧ X q%9=1 := by
  constructor
  · exact Nat.pow_pos (by decide)
  have e : E q=6*(776792112221538+1853020188851841*q) := by unfold E; omega
  unfold X
  rw [e,pow_mul]
  have l:=Nat.ModEq.pow (776792112221538+1853020188851841*q) (by decide : 2^6 ≡ 1 [MOD 9])
  rw [one_pow] at l
  exact l
/-! ## From a repunit meeting to a literal crossed purchase -/

theorem half (m : ℕ) : shortcutStep (2*m)=m := by
  have e : Even (2*m) := ⟨m, by omega⟩
  rw [shortcutStep,ite_eq_left e];omega

theorem odd_step (p : 0< m) : shortcutStep (2*m-1)=3*m-1 := by
  have f : ¬Even (2*m-1) := by rintro ⟨l,h⟩;omega
  rw [shortcutStep,ite_eq_right f];omega

theorem halves (d m : ℕ) : shortcutStep^[d] (2^d*m)=m := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [iterate_succ_apply,pow_succ',Nat.mul_assoc,half,ih]

theorem climb (p n : ℕ) : shortcutStep^[n] (3^p*2^n-1)=3^(n+p)-1 := by
  induction n generalizing p with
  | zero => simp
  | succ n ih =>
    rw [iterate_succ_apply,pow_succ' 2 n,
      show 3^p*(2*2^n)=2*(3^p*2^n) by ring,
      odd_step (by positivity), ←Nat.mul_assoc, ←pow_succ',
      ih,show n+(p+1)=n+1+p by omega]

def Meet (n m j k : ℕ) : Prop :=
  shortcutStep^[j] (3^(n+2)-1)=shortcutStep^[k] (3^(m+2)-1)

theorem descent {q m j k : ℕ} (unit : 2^m%9=1) (less : 4096+m< H q)
    (hit : Meet (H q) m j k) :
    old (2^m)< old (buyer q) ∧
    shortcutStep^[j+(H q+36)] (buyer q)=shortcutStep^[k+m] (9*2^m-1) ∧
    shortcutStep^[H q-m+36] (9*buyer q-1)=2^m ∧ ¬Source (index q) := by
  have fee : old (2^m)< old (buyer q) := by
    have r : 2^4096*2^m< C q := by
      rw [←pow_add]
      exact Nat.pow_lt_pow_right (by decide) less
    have h : C q< buyer q := by rw [physical,param];omega
    have u : buyer q%576=82 := by rw [physical];omega
    exact (lt_of_le_of_lt (Row314GlobalLinearPrice.old_price _) r).trans
      (lt_of_lt_of_le h (Row314BatchMixedPrice.physical Extra u))
  have low : shortcutStep^[j+(H q+36)] (buyer q)=shortcutStep^[k+m] (9*2^m-1) := by
    rw [iterate_add_apply,iterate_add_apply,iterate_add_apply,(clock q).1]
    change shortcutStep^[j] (shortcutStep^[H q] (3^2*2^(H q)-1))=
      shortcutStep^[k] (shortcutStep^[m] (3^2*2^m-1))
    rw [climb,climb]
    exact hit
  have high : shortcutStep^[H q-m+36] (9*buyer q-1)=2^m := by
    rw [iterate_add_apply,(clock q).2]
    have u : C q=2^(H q-m)*2^m := by
      rw [←pow_add,Nat.sub_add_cancel (by omega : m≤ H q)]; rfl
    rw [u,halves]
  refine ⟨fee,low,high,?_⟩
  intro src
  exact src.crossed (.inr ⟨2^m,by positivity,unit,fee,
    ⟨_,_,low⟩,⟨_,0,high⟩⟩)

def Funded (h : ℕ) : Prop :=
  ∃ q m j k, h=index q ∧ 2^m%9=1 ∧ 4096+m< H q ∧ Meet (H q) m j k

def Purchase (q i J : ℕ) :=
  old (X q)< old (buyer (q+i)) ∧
  shortcutStep^[J+(H (q+i)+36)] (buyer (q+i))=shortcutStep^[J+E q] (9*X q-1) ∧
  shortcutStep^[shift i+36] (9*buyer (q+i)-1)=X q ∧ Funded (index (q+i)) ∧ ¬Source (index (q+i))

theorem pay {q i J : ℕ} (g : Merge (shift i) J (3^(E q+2))) : Purchase q i J := by
  have l : 4096+E q< H (q+i) := by unfold E H;omega
  have e : H (q+i)=shift i+E q := by unfold H E shift;omega
  have h : Meet (H (q+i)) (E q) J J := by
    unfold Meet
    rw [e,Nat.add_assoc,pow_add 3 (shift i)]
    exact g
  have f:=descent (proper q).2 l h
  rw [show H (q+i)-E q=shift i by omega] at f
  exact ⟨f.1,f.2.1,f.2.2.1,⟨q+i,E q,J,J,rfl,(proper q).2,l,h⟩,f.2.2.2⟩

/-- Inside every positive-stride progression, a whole subprogression
of block starts uses one common clock, and one donor per block. -/
theorem blocks (N b : ℕ) {v : ℕ} (pv : 0< v) :
    ∃ k r J, r<2^k ∧ ∀ t i, i< N → Purchase (b+v*(r+2^k*t)) i J := by
  obtain ⟨k,r,J,l,w⟩:=on_powers shift N (E b+2)
    (by positivity : 0<5559060566555523*v)
  refine ⟨k,r,J,l,fun t i e => pay ?_⟩
  rw [show E (b+v*(r+2^k*t))+2=E b+2+2*(5559060566555523*v)*(r+2^k*t) by
    unfold E;ring]
  exact w t i e

theorem disjoint {h : ℕ} (f : Funded h) : ¬Source h := by
  obtain ⟨q,m,j,k,rfl,u,l,w⟩:=f
  exact (descent u l w).2.2.2

open Row314ResidualBuyerRank (rank Purchased)
open Row314CommonRank (Below)
open ThreeLowPairRank (Q)
open Row314Ray40Expanded (caller)
open ThreeHeightSixGateCertificates (value)

open private invariant from Collatz.Community.Ledger.ThreeRow303Closed

theorem labels {P : ℕ → Prop} (inv : ∀ x, P x ↔ P (shortcutStep x)) (q : ℕ) :
    Q P (buyer q) ↔ (P (3^(H q+2)-1) ↔ P 1) := by
  have lab (n x : ℕ) : P x ↔ P (shortcutStep^[n] x) := by
    induction n with
    | zero => rfl
    | succ n ih => rw [iterate_succ_apply'];exact ih.trans (inv _)
  have f : P (buyer q) ↔ P (3^(H q+2)-1) := by
    rw [lab (H q+36) (buyer q),iterate_add_apply,(clock q).1]
    exact iff_of_eq (congrArg P (climb 2 (H q)))
  have g : P (9*buyer q-1) ↔ P 1 := by
    rw [lab (H q+36) (9*buyer q-1),iterate_add_apply,(clock q).2]
    have v:=halves (H q) 1
    rw [Nat.mul_one] at v
    exact iff_of_eq (congrArg P v)
  unfold Q
  rw [f,g]

theorem target (q : ℕ) :
    Q ReachesOne (buyer q) ↔ ReachesOne (3^(H q+2)-1) := by
  rw [labels (P:=ReachesOne) invariant q, iff_true_intro (show ReachesOne 1 from ⟨0,rfl⟩),iff_true]

def Remaining (P : ℕ → Prop) :=
  ∀ h, Source h → ¬Purchased (parent h) →
    (∀ t, parent h=value caller t → ¬Row314Ray40ThreeGates.Funded t) →
    ¬Funded h → Below rank P (parent h) → Q P (parent h)

theorem remaining (P : ℕ → Prop) :
    Row314Ray40ThreeGates.Remaining P ↔ Remaining P := by
  constructor
  · intro f h a b c _
    exact f h a b c
  intro f h a b c
  exact f h a b c (fun t => disjoint t a)

theorem open_steps_iff :
    (NoNontrivialCycle ∧ NoDivergentOrbit) ↔ Remaining ReachesOne :=
  Row314Ray40ThreeGates.open_steps_iff.trans (remaining _)

#print axioms even_power
#print axioms square
#print axioms phase
#print axioms multiple
#print axioms digit
#print axioms choose_bit
#print axioms rotate
#print axioms relation
#print axioms patch_value
#print axioms longer
#print axioms cylinder
#print axioms within
#print axioms many
#print axioms on_powers
#print axioms correct
#print axioms cert
#print axioms seq_mod
#print axioms strong_phase
#print axioms full_param
#print axioms phase_C
#print axioms param
#print axioms physical
#print axioms core
#print axioms ray
#print axioms arms
#print axioms clock
#print axioms proper
#print axioms half
#print axioms odd_step
#print axioms halves
#print axioms climb
#print axioms descent
#print axioms pay
#print axioms blocks
#print axioms disjoint
#print axioms labels
#print axioms target
#print axioms remaining
#print axioms open_steps_iff
end CollatzConjecture.PowerWindowDense
