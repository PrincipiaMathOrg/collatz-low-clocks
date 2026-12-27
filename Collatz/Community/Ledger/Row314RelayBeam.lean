import Collatz.Community.Ledger.Row314RelayTag
import Collatz.Community.Ledger.Row314RelaySwitch
import Collatz.Community.Ledger.Row314RelayBeats
import Collatz.Community.Ledger.Row314RelayLattice

/-!
Price directed comparisons on the 20 gate. An odd unit x gives the
successive physical sites x, 6x, 27x, 162x, ... . Each has a unique
base. The selected position uses only lower selected positions.
-/
namespace CollatzConjecture.Row314RelayBeam
open Row314CriticalTransfer (Inv Valid)
open Row314RelayArrows (Plan Arrow All Prior Active Below Cover)
open Row314RelayLattice (F E to_two)
open Row314RelayPositive (B)
open Row314RelaySwitch (Move)
open Row314RelayTag (Sites UnitBase)
open Row314RelayInterval (contact)
open ThreeLowPairRank (Q)
set_option maxRecDepth 42000
set_option maxHeartbeats 11000000

def point (x j : ℕ) := if j%2=0 then 27^(j/2)*x else 6*(27^(j/2)*x)
def price (u : ℕ) := 12052+9663676416*u
def One (P : ℕ → Prop) (s : Bool) (u : ℕ) := Move s (F P u) (F P (6*u))
def Ask (R : Sites) (d : ℕ → Bool) (b : ℕ) (s : Bool) :=
  ∃ x j : ℕ, UnitBase x ∧ R x j ∧ b=price (point x j) ∧ s=d x
def Law (R : Sites) (d : ℕ → Bool) (P : ℕ → Prop) :=
  ∀ x j, UnitBase x → R x j → One P (d x) (point x j)
def Adequate (R : Sites) (d : ℕ → Bool) :=
  ∀ P : ℕ → Prop, Inv P → Law R d P → ∀ b, Valid b → Q P b
def Before (R : Sites) (d : ℕ → Bool) (P : ℕ → Prop) (u : ℕ) :=
  ∀ y k, UnitBase y → R y k → point y k< u → One P (d y) (point y k)

variable {P : ℕ → Prop} {d : ℕ → Bool} {R : Sites} {x y j k b u : ℕ} {s t : Bool}

theorem even (x j : ℕ) : point x (2*j)=27^j*x := by
  rw [point,if_pos (show 2*j%2=0 by omega),show 2*j/2=j by omega]

theorem odd (x j : ℕ) : point x (2*j+1)=6*(27^j*x) := by
  rw [point,if_neg (show (2*j+1)%2≠0 by omega),show (2*j+1)/2=j by omega]

theorem initial (x : ℕ) : point x 0=x := by simp [point]

theorem parity (p : UnitBase x) (j : ℕ) : (27^j*x)%2=1 := by
  induction j with
  | zero => simpa using p.1
  | succ j ih =>
    rw [pow_succ',Nat.mul_assoc]
    omega

theorem canonical (p : UnitBase x) (j : ℕ) : point x j%4≠0 := by
  have v:=parity p (j/2)
  unfold point
  split <;> omega

theorem subset (a : Ask R d b s) : Row314RelayCenters.Ask b := by
  obtain ⟨x,j,p,_,rfl,_⟩:=a
  refine ⟨_,canonical p j,?_⟩
  unfold price B E
  omega

theorem trit_base (p : UnitBase x) (q : UnitBase y) (h : 27^j*x=27^k*y) : x=y := by
  have f:=p.2
  have g:=q.2
  induction j generalizing k with
  | zero =>
    cases k with
    | zero => simpa using h
    | succ k =>
      rw [pow_zero,one_mul,pow_succ',Nat.mul_assoc] at h
      omega
  | succ j ih =>
    cases k with
    | zero =>
      rw [pow_zero,one_mul,pow_succ',Nat.mul_assoc] at h
      omega
    | succ k =>
      rw [pow_succ',pow_succ' (27:ℕ) k,Nat.mul_assoc 27,Nat.mul_assoc 27] at h
      exact ih (k:=k) (by omega)

theorem base (p : UnitBase x) (q : UnitBase y) (h : point x j=point y k) : x=y := by
  have l:=parity p (j/2)
  have r:=parity q (k/2)
  apply trit_base (j:=j/2) (k:=k/2) p q
  unfold point at h
  split_ifs at h <;> omega

theorem unique (a : Ask R d b s) (z : Ask R d b t) : s=t := by
  obtain ⟨x,j,p,_,h,rfl⟩:=a
  obtain ⟨y,k,q,_,e,rfl⟩:=z
  have w:=h.symm.trans e
  unfold price at w
  rw [base (j:=j) (k:=k) p q (by omega)]

theorem physical (i : Inv P) (s : Bool) (u : ℕ) : Arrow P (price u) s ↔ One P s u := by
  have l : P (12052+9663676416*u) ↔ P (1+177147*u) :=
    contact (x:=⟨12052,9663676416⟩) (y:=⟨1,177147⟩) (i:=30) (j:=0) i (by decide +kernel) u
  have h : P (108467+86973087744*u) ↔ P (2+1594323*u) :=
    contact (x:=⟨108467,86973087744⟩) (y:=⟨2,1594323⟩) (i:=30) (j:=0) i (by decide +kernel) u
  have r:=to_two i (3*u)
  rw [show 2*(3*u)=6*u by omega,show 531441*(3*u)=1594323*u by omega] at r
  have a : P (price u) ↔ F P u:=l
  have f : P (9*price u-1) ↔ F P (6*u) := by
    rw [show 9*price u-1=108467+86973087744*u by unfold price;omega]
    exact h.trans r.symm
  cases s <;>
    simp only [Arrow,Row314RelayArrows.left,Row314RelayArrows.right,One,Move,
      Bool.false_eq_true,if_true,if_false,a,f]

theorem law (i : Inv P) : All (Ask R d) P ↔ Law R d P := by
  constructor
  · intro a x j p h
    exact (physical i _ _).mp (a _ _ ⟨x,j,p,h,rfl,rfl⟩)
  rintro a b s ⟨x,j,p,h,rfl,rfl⟩
  exact (physical i _ _).mpr (a _ _ p h)

theorem cover (h : Adequate R d) : Cover (Ask R d) where
  valid := by
    rintro b s ⟨x,j,_,_,rfl,_⟩
    unfold price
    constructor <;> omega
  unique := fun _ _ _ a t => unique a t
  total := fun P i a => h P i ((law i).mp a)

theorem prior (i : Inv P) : Prior (Ask R d) P (price u) ↔ Before R d P u := by
  constructor
  · intro a y k p g l
    apply (physical i _ _).mp
    exact a _ _ ⟨y,k,p,g,rfl,rfl⟩ (by unfold price;omega)
  rintro a b s ⟨y,k,p,g,rfl,rfl⟩ l
  exact (physical i _ _).mpr (a _ _ p g (by unfold price at l;omega))

theorem budget (h : Adequate R d) (i : Inv P) (p : UnitBase x) (g : R x j) :
    Below (Ask R d) P (price (point x j)) (d x) ↔ Before R d P (point x j) :=
  (Row314RelayArrows.budget (cover h) i ⟨x,j,p,g,rfl,rfl⟩).trans (prior i)

def Remaining (R : Sites) (d : ℕ → Bool) (P : ℕ → Prop) :=
  ∀ x j, UnitBase x → R x j → Active (Ask R d) (price (point x j)) (d x) →
    Before R d P (point x j) → One P (d x) (point x j)

theorem open_steps_iff (h : Adequate R d) :
    (NoNontrivialCycle ∧ NoDivergentOrbit) ↔ Remaining R d ReachesOne := by
  rw [Row314RelayArrows.open_steps_iff (cover h)]
  have i:=OneFamilyChainEndToEnd.reachesOne_shortcut_invariant
  constructor
  · intro a x j _ _ q w
    exact (physical i _ _).mp (a _ _ q ((prior i).mpr w))
  intro a b s q w
  obtain ⟨x,j,p,g,rfl,rfl⟩:=Row314RelayArrows.selected (cover h) q
  exact (physical i _ _).mpr (a x j p g q ((prior i).mp w))

#print axioms even
#print axioms odd
#print axioms initial
#print axioms parity
#print axioms canonical
#print axioms subset
#print axioms trit_base
#print axioms base
#print axioms unique
#print axioms physical
#print axioms law
#print axioms cover
#print axioms prior
#print axioms budget
#print axioms open_steps_iff
end CollatzConjecture.Row314RelayBeam

/-!
One trit period in any positive stride, on an entire high level, gives both
directions of the gate at that level. Apply paired merger on odd inputs.
A second pair handles twice an odd input. Multiples of four descend.
-/
namespace CollatzConjecture.Row314RelayStride
open Row314CriticalTransfer (Inv)
open Row314RelayLattice (F AtE exchange to_two four_e)
set_option maxRecDepth 36000
set_option maxHeartbeats 10000000

variable {P : ℕ → Prop} {q k x : ℕ}

def Period (P : ℕ → Prop) (q k : ℕ) :=
  ∀ v, F P (3^q*v) ↔ F P (3^q*(3^k*v))

theorem repeat_at (h : Period P q k) (v j : ℕ) :
    F P (3^q*v) ↔ F P (3^q*(3^(k*j)*v)) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Nat.mul_succ,Nat.add_comm (k*j) k,pow_add,Nat.mul_assoc (3^k)]
    exact ih.trans (h _)

theorem coeff (h : Period P q k) (x r j : ℕ) :
    F P (3^q*(r*x)) ↔ F P (3^q*(r*(3^(k*j)*x))) := by
  rw [Nat.mul_left_comm r (3^(k*j)) x]
  exact repeat_at h _ _

theorem first (q x : ℕ) : F P (3^q*x) ↔ P (1+3^(11+q)*x) := by
  rw [pow_add 3 11,Nat.mul_assoc] <;> rfl

theorem second (i : Inv P) (q x : ℕ) :
    F P (3^q*(2*x)) ↔ P (2+3^(12+q)*x) := by
  rw [Nat.mul_left_comm (3^q) 2 x,pow_add 3 12,Nat.mul_assoc]
  exact to_two i _

theorem third (i : Inv P) (q x : ℕ) :
    F P (3^q*(6*x)) ↔ P (2+3^(13+q)*x) := by
  rw [show 6*x=2*(3*x) by omega]
  apply (second i q (3*x)).trans
  rw [show 13+q=12+q+1 by omega,pow_succ (3:ℕ) (12+q),Nat.mul_assoc]

theorem fourth (i : Inv P) (q x : ℕ) :
    F P (3^q*(12*x)) ↔ P (1+3^(13+q)*x) := by
  rw [show 12*x=4*(3*x) by omega,Nat.mul_left_comm (3^q) 4]
  apply (exchange i _).trans
  rw [Nat.mul_left_comm 3 (3^q)]
  apply (first q (3*(3*x))).trans
  rw [show 13+q=11+q+2 by omega,pow_add 3 (11+q) 2,Nat.mul_assoc (3^(11+q))]
  rw [show (3:ℕ)^2*x=3*(3*x) by ring]

theorem connect {U V : Prop} (i : Inv P) (p : 0< k) (o : x%2=1)
    {u v A B : ℕ}
    (s : ∀ j, U ↔ P (u+3^A*(3^(k*j)*x)))
    (t : ∀ j, V ↔ P (v+3^B*(3^(k*j)*x))) : U ↔ V := by
  obtain ⟨j,w⟩:=Row314RelayBeats.agree i p o u v A B
  exact (s j).trans (w.trans (t j).symm)

theorem odd (i : Inv P) (h : Period P q k) (p : 0< k) (o : x%2=1) :
    AtE P (3^q*x) := by
  unfold AtE
  rw [Nat.mul_left_comm 6 (3^q)]
  apply connect i p o (u:=1) (A:=11+q) (v:=2) (B:=13+q)
  · exact fun j => (repeat_at h x j).trans (first _ _)
  exact fun j => (coeff h x 6 j).trans (third i _ _)

theorem twiceOdd (i : Inv P) (h : Period P q k) (p : 0< k) (o : x%2=1) :
    AtE P (3^q*(2*x)) := by
  unfold AtE
  rw [Nat.mul_left_comm 6 (3^q),show 6*(2*x)=12*x by omega]
  apply connect i p o (u:=2) (A:=12+q) (v:=1) (B:=13+q)
  · exact fun j => (coeff h x 2 j).trans (second i _ _)
  exact fun j => (coeff h x 12 j).trans (fourth i _ _)

theorem every (i : Inv P) (h : Period P q k) (p : 0< k) (v : ℕ) :
    AtE P (3^q*v) := by
  induction v using Nat.strong_induction_on with
  | _ v ih =>
    by_cases a : v%2=1
    · exact odd i h p a
    by_cases b : (v/2)%2=1
    · have e : v=2*(v/2) := by omega
      rw [e]
      exact twiceOdd i h p b
    by_cases z : v=0
    · subst v
      unfold AtE
      simp
    have y:=ih (3*(v/4)) (by omega)
    rw [Nat.mul_left_comm (3^q) 3] at y
    rw [show v=4*(v/4) by omega,Nat.mul_left_comm (3^q) 4]
    exact (four_e i _).mpr y

#print axioms repeat_at
#print axioms coeff
#print axioms first
#print axioms second
#print axioms third
#print axioms fourth
#print axioms connect
#print axioms odd
#print axioms twiceOdd
#print axioms every
end CollatzConjecture.Row314RelayStride

/-!
At the same substituted input 2^155 v the 64th and 74th addresses
of the reverse path already give opposite directions of a five-level
period. No comparison outside that path is used.
-/
namespace CollatzConjecture.Row314RelayHinge
open Row314CriticalTransfer (Inv)
open Row314RelayLattice (F AtE to_two exchange)
open Row314RelaySwitch (Move compose)
open Row314RelayBeam (One point)
open Row314RelayInterval (contact)
open Row314RelayStride (Period)
set_option maxHeartbeats 30000000
set_option maxRecDepth 82000
set_option exponentiation.threshold 8192

variable {P : ℕ → Prop} {s : Bool} {x v j m : ℕ}

theorem transport {U V W Z : Prop} (h : Move s U V) (l : U ↔ W) (r : V ↔ Z) :
    Move s W Z := by
  cases s
  · exact fun p => r.mp (h (l.mpr p))
  exact fun p => l.mp (h (r.mpr p))

theorem up (i : Inv P) (l : ∀ t, One P false (1156987+927712935936*t)) (v : ℕ) :
    Move false (F P (3^94*v)) (F P (3^94*(3^5*v))) := by
  have a : P (204956776090+7505795752550174276580725475432537257639666729463174672527917056*v) ↔ P (1+125236737537878753441860054533045969266612127846243*v) :=
    contact (x:=⟨204956776090,7505795752550174276580725475432537257639666729463174672527917056⟩) (y:=⟨1,125236737537878753441860054533045969266612127846243⟩)
      (i:=190) (j:=0) i (by decide +kernel) v
  have b : P (1844610984803+67552161772951568489226529278892835318757000565168572052751253504*v) ↔ P (1+30432527221704537086371993251530170531786747066637049*v) :=
    contact (x:=⟨1844610984803,67552161772951568489226529278892835318757000565168572052751253504⟩) (y:=⟨1,30432527221704537086371993251530170531786747066637049⟩)
      (i:=190) (j:=0) i (by decide +kernel) v
  let x:=1156987+927712935936*(2^155*v)
  have left : F P x ↔ F P (3^94*v) := by
    unfold F
    rw [show 1+177147*x=204956776090+7505795752550174276580725475432537257639666729463174672527917056*v by unfold x;ring,
        show 177147*(3^94*v)=125236737537878753441860054533045969266612127846243*v by ring]
    exact a
  have right : F P (6*x) ↔ F P (3^94*(3^5*v)) := by
    rw [show 6*x=2*(3*x) by omega]
    apply (to_two i (3*x)).trans
    unfold F
    rw [show 2+531441*(3*x)=1844610984803+67552161772951568489226529278892835318757000565168572052751253504*v by unfold x;ring,
        show 177147*(3^94*(3^5*v))=30432527221704537086371993251530170531786747066637049*v by ring]
    exact b
  exact transport (l (2^155*v)) left right

theorem downward (i : Inv P) (l : ∀ t, One P true (454945800589+364791569817010176*t)) (v : ℕ) :
    Move true (F P (3^94*v)) (F P (3^94*(3^5*v))) := by
  have a : P (80592283736939584+2951398982634769328339966548547680570300039192692591692032737433092096*v) ↔ P (1+125236737537878753441860054533045969266612127846243*v) :=
    contact (x:=⟨80592283736939584,2951398982634769328339966548547680570300039192692591692032737433092096⟩) (y:=⟨1,125236737537878753441860054533045969266612127846243⟩)
      (i:=207) (j:=0) i (by decide +kernel) v
  have b : P (725330553632456249+26562590843712923955059698936929125132700352734233325228294636897828864*v) ↔ P (1+30432527221704537086371993251530170531786747066637049*v) :=
    contact (x:=⟨725330553632456249,26562590843712923955059698936929125132700352734233325228294636897828864⟩) (y:=⟨1,30432527221704537086371993251530170531786747066637049⟩)
      (i:=207) (j:=0) i (by decide +kernel) v
  let x:=454945800589+364791569817010176*(2^155*v)
  have left : F P x ↔ F P (3^94*v) := by
    unfold F
    rw [show 1+177147*x=80592283736939584+2951398982634769328339966548547680570300039192692591692032737433092096*v by unfold x;ring,
        show 177147*(3^94*v)=125236737537878753441860054533045969266612127846243*v by ring]
    exact a
  have right : F P (6*x) ↔ F P (3^94*(3^5*v)) := by
    rw [show 6*x=2*(3*x) by omega]
    apply (to_two i (3*x)).trans
    unfold F
    rw [show 2+531441*(3*x)=725330553632456249+26562590843712923955059698936929125132700352734233325228294636897828864*v by unfold x;ring,
        show 177147*(3^94*(3^5*v))=30432527221704537086371993251530170531786747066637049*v by ring]
    exact b
  exact transport (l (2^155*v)) left right

theorem period (i : Inv P)
    (l : ∀ t, One P false (1156987+927712935936*t))
    (r : ∀ t, One P true (454945800589+364791569817010176*t)) :
    Period P 94 5 :=
  fun v => ⟨up i l v,downward i r v⟩

def Run (P : ℕ → Prop) (s : Bool) (x m : ℕ) :=
  ∀ j, j< m → One P s (point x j)

theorem pair (i : Inv P) (a : One P s v) (b : One P s (6*v)) :
    Move s (F P v) (F P (27*v)) := by
  have e:=exchange i (9*v)
  rw [show 4*(9*v)=6*(6*v) by omega,show 3*(9*v)=27*v by omega] at e
  exact transport (compose a b) Iff.rfl e

theorem chain (i : Inv P) (a : Run P s x (2*m)) :
    Move s (F P x) (F P (27^m*x)) := by
  induction m with
  | zero =>
    rw [pow_zero,one_mul]
    cases s <;> exact fun p => p
  | succ m ih =>
    have p:=a (2*m) (by omega)
    have q:=a (2*m+1) (by omega)
    rw [Row314RelayBeam.even] at p
    rw [Row314RelayBeam.odd] at q
    rw [pow_succ',Nat.mul_assoc]
    exact compose (ih (fun j h => a j (by omega))) (pair i p q)

theorem finish (i : Inv P) (a : Run P s x (2*m+1)) :
    Move s (F P x) (F P (6*(27^m*x))) := by
  have p:=a (2*m) (by omega)
  rw [Row314RelayBeam.even] at p
  exact compose (chain (m:=m) i (fun j h => a j (by omega))) p

#print axioms transport
#print axioms up
#print axioms downward
#print axioms period
#print axioms pair
#print axioms chain
#print axioms finish
end CollatzConjecture.Row314RelayHinge
