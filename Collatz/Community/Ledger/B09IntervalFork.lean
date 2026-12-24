import Collatz.Community.Ledger.B09OneTest

/-! Branch after any earlier-row walk. The two branches can use different
interval exits. Leaves may also finish at the opposite endpoint. The same
single endpoint test suffices throughout the tree. -/
namespace CollatzConjecture.B09IntervalFork
open AdjacentSmoothTransport B09BottomDescent B09RankInterval B09OneTest
set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option maxRecDepth 8000

structure Join where
  a : ℕ
  d : ℕ
  word : ℕ

def allow (p : Join) (c : Form) : Bool :=
  decide ((c.1%144=91 ∧ c.2%144=0 ∨
    (c.1%288=244 ∨ c.1%288=82) ∧ c.2%288=0) ∧
    c.1 < b9 p.a ∧ c.2 ≤ 294912*p.d)

def V (t : ℕ) := 6713+118098*t
def z (t : ℕ) := 8949+157464*t
def H (t : ℕ) := b9 (1+32*t)

structure Exit where
  a : ℕ
  d : ℕ
  w : ℕ
  x : ℕ
  y : ℕ

def place (p : Exit) : Join := ⟨1+32*p.a,32*p.d,0⟩
def price (p : Exit) : Prop :=
  0<p.x ∧ (3*p.x+3<4*(V p.a+1) ∧ 3*p.y≤4*(118098*p.d) ∨
  p.x%3=1 ∧ p.y%3=0 ∧ 2*p.x+1<3*(V p.a+1) ∧ 2*p.y≤3*(118098*p.d) ∨
  p.x%24=15 ∧ p.y%24=0 ∧ p.x≤3*V p.a ∧ p.y≤3*(118098*p.d))

instance (p : Exit) : Decidable (price p) := by unfold price; infer_instance

theorem endLabel {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {p : Exit} (ok : price p) (i : ℕ) (tr : Through P (V (p.a+p.d*i))) :
    P (p.x+p.y*i) ↔ P 1 := by
  rw [show V (p.a+p.d*i)=V p.a+118098*p.d*i by unfold V;ring] at tr
  obtain ⟨pos,a|a|a⟩ := ok
  · have h := Nat.mul_le_mul_right i a.2
    simp only [mul_assoc] at h
    exact B09RankInterval.interval inv tr (by omega) (Or.inl (by simp only [mul_assoc] at *;omega))
  · obtain ⟨q,r,u,v⟩ := a
    have h := Nat.mul_le_mul_right i v
    simp only [mul_assoc] at h
    exact B09RankInterval.interval inv tr (by omega) (Or.inr ⟨test_mod _ _ _ _ _ q r,by simp only [mul_assoc] at *;omega⟩)
  · obtain ⟨q,r,u,v⟩ := a
    have h := Nat.mul_le_mul_right i v
    have t := test_mod _ _ i _ _ q r
    let b := (p.x+p.y*i)/3
    have e : p.x+p.y*i=3*b := by unfold b;omega
    have l : b≤V p.a+118098*p.d*i := by simp only [mul_assoc] at *;omega
    rw [e,tr b (by omega) l]
    exact B09RankInterval.interval inv tr (by omega) (Or.inl (by omega))

theorem fork3 {P : ℕ → Prop} (inv : Stable P) {x : ℕ} (trit : x%3=2) :
    (P x ↔ P (x/3)) ∨ (P x ↔ P (3*x+2)) := by
  let n := 2*(x/3)+1
  have m : P n ↔ P x := odd_label inv (by unfold n;omega) (by unfold n;omega)
  rcases B09RunRank.fork inv (by unfold n;omega : n%2=1) with h|⟨_,h⟩
  · rw [show n/2=x/3 by unfold n;omega] at h
    exact Or.inl (m.symm.trans h)
  exact Or.inr (m.symm.trans (h.trans
    (odd_label inv (by unfold n;omega) (by unfold n;omega))))

inductive Route where
  | stop (w x y : ℕ)
  | meet (w : ℕ)
  | fork (w x y : ℕ) (l r : Route)
structure Ticket where
  a : ℕ
  d : ℕ
  s : ℕ
  route : Route

def left (a d : ℕ) : Form := (3*z a,472392*d)
def short (a d : ℕ) : Form := (13423+236196*a,236196*d)
def right (a d : ℕ) : Form := (9*z a+2,1417176*d)
def run (a d : ℕ) (u : Form) (w : ℕ) (v : Form) : Bool :=
  follow (allow (place ⟨a,d,0,0,0⟩)) u (unpack 256 w) == some v
def check (a d : ℕ) (target : Form) : Route → Form → Bool
  | .stop w x y, u => run a d u w (x,y) && decide (price ⟨a,d,0,x,y⟩)
  | .meet w, u => run a d u w target
  | .fork w x y l r, u => run a d u w (x,y) && x%3==2 && y%3==0 &&
      check a d target l (x/3,y/3) && check a d target r (3*x+2,3*y)
def valid (p : Ticket) : Bool :=
  if p.s=2 then check p.a p.d (left p.a p.d) p.route (right p.a p.d)
  else check p.a p.d (right p.a p.d) p.route
    (if p.s=1 then short p.a p.d else left p.a p.d)

theorem walk {P : ℕ → Prop} {a d w i : ℕ} (inv : Stable P) (paid : Paid P (H (a+d*i)))
    {u v : Form} (ok : run a d u w v=true) : P (value u i) ↔ P (value v i) := by
  let p : Exit := ⟨a,d,0,0,0⟩
  have g (c : Form) (pos : 0<value c i) (_ : value c i%9=1)
      (go : allow (place p) c=true) :
      P (value c i) ↔ P (9*value c i-1) := by
    simp only [allow,decide_eq_true_eq] at go
    apply paid _ pos
    · unfold Bottom value
      rcases go.1 with ⟨l,b⟩ | ⟨l|l,b⟩
      · exact Or.inl (test_mod _ _ _ _ _ l b)
      · exact Or.inr (Or.inl (test_mod _ _ _ _ _ l b))
      · exact Or.inr (Or.inr (test_mod _ _ _ _ _ l b))
    rw [show H (a+d*i)=b9 (place p).a+294912*(place p).d*i by
        unfold H place b9 p;dsimp;ring]
    exact Nat.add_lt_add_of_lt_of_le go.2.1 (Nat.mul_le_mul_right _ go.2.2)
  unfold run at ok
  exact walk_label inv g _ _ _ (beq_iff_eq.mp ok)

theorem sound {P : ℕ → Prop} {a d i : ℕ} (inv : Stable P) (paid : Paid P (H (a+d*i)))
    (through : Through P (V (a+d*i))) {v : Form} (endpt : P (value v i) ↔ P 1)
    {r : Route} {u : Form} (ok : check a d v r u=true) : P (value u i) ↔ P 1 := by
  induction r generalizing u with
  | stop w x y =>
    simp only [check,Bool.and_eq_true,decide_eq_true_eq] at ok
    exact (walk inv paid ok.1).trans (endLabel inv ok.2 i through)
  | meet w => exact (walk inv paid ok).trans endpt
  | fork w x y l r il ir =>
    simp only [check,Bool.and_eq_true,beq_iff_eq] at ok
    obtain ⟨⟨⟨⟨h,bit⟩,tri⟩,hl⟩,hr⟩ := ok
    refine (walk inv paid h).trans ?_
    change P (x+y*i) ↔ P 1
    rcases fork3 inv (test_mod x y i 3 2 bit tri) with low|high
    · refine low.trans ?_
      have e : (x+y*i)/3 = value (x/3,y/3) i := by
        have d3 := congrArg (fun j => j*i) (show y=3*(y/3) by omega)
        dsimp only [value] at *
        rw [Nat.mul_assoc] at d3
        omega
      rw [e]; exact il hl
    refine high.trans ?_
    rw [show 3*(x+y*i)+2 = value (3*x+2,3*y) i by dsimp [value];ring]
    exact ir hr

theorem one {p : Ticket} (ok : valid p=true) (i : ℕ) :
    One (H (p.a+p.d*i)) (V (p.a+p.d*i)) (3*z (p.a+p.d*i)) (9*z (p.a+p.d*i)+2) := by
  have l : value (left p.a p.d) i=3*z (p.a+p.d*i) := by dsimp [value,left,z];ring
  have h : value (right p.a p.d) i=9*z (p.a+p.d*i)+2 := by dsimp [value,right,z];ring
  unfold valid at ok
  split at ok
  · refine ⟨3*z (p.a+p.d*i),?_⟩
    intro P inv paid tr e
    rw [←h]
    exact e.trans (sound inv paid tr (l.symm ▸ e : P (value (left p.a p.d) i) ↔ P 1) ok).symm
  refine ⟨9*z (p.a+p.d*i)+2,?_⟩
  intro P inv paid tr e
  have g := sound inv paid tr (h.symm ▸ e : P (value (right p.a p.d) i) ↔ P 1) ok
  split at g
  · rcases B09RunRank.fork inv (by unfold z;omega : (3*z (p.a+p.d*i))%2=1) with low|⟨_,high⟩
    · rw [show 3*z (p.a+p.d*i)/2=value (short p.a p.d) i by
          dsimp [value,short,z]; simp only [Nat.mul_assoc];omega] at low
      exact low.trans (g.trans e.symm)
    rwa [show 3*(3*z (p.a+p.d*i)+1)-1=9*z (p.a+p.d*i)+2 by omega] at high
  rw [l] at g
  exact g.trans e.symm

#print axioms fork3
#print axioms sound
#print axioms one
end CollatzConjecture.B09IntervalFork
