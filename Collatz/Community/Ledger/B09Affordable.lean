import Collatz.Community.Ledger.B09RankInterval

/-! Price-parametric descent from the three Bottom rows. A path can start
on the upper branch of the forced odd run. At any trit-2 intermediate
value the certificate may supply descents on both branches of fork3.
Reuses B09DescentCore's affine steps and B09DescentClock's induction. -/
namespace CollatzConjecture.B09Affordable
open AdjacentSmoothTransport B09BottomDescent
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 16000
def allow (F a d : ℕ) (c : Form) : Bool :=
  decide ((c.1 % 144 = 91 ∧ c.2 % 144 = 0 ∨
      (c.1 % 288 = 244 ∨ c.1 % 288 = 82) ∧ c.2 % 288 = 0) ∧
    c.1 ≤ F*a ∧ c.2 ≤ F*d)

theorem allow_ok {P : ℕ → Prop} {F B a d t : ℕ}
    (paid : Paid P B) (fee : F*(a+d*t) < B) (c : Form)
    (pos : 0 < value c t) (_ : value c t%9=1) (ok : allow F a d c=true) :
    P (value c t) ↔ P (9*value c t - 1) := by
  simp only [allow,decide_eq_true_eq] at ok
  apply paid _ pos
  · unfold Bottom value
    rcases ok.1 with ⟨h,g⟩ | ⟨h|h,g⟩
    · exact Or.inl (test_mod _ _ _ _ _ h g)
    · exact Or.inr (Or.inl (test_mod _ _ _ _ _ h g))
    · exact Or.inr (Or.inr (test_mod _ _ _ _ _ h g))
  · have u := Nat.mul_le_mul_right t ok.2.2
    rw [Nat.mul_assoc] at u
    have v := ok.2.1
    rw [Nat.mul_add] at fee
    unfold value
    omega


theorem fork3 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {x : ℕ} (trit : x%3=2) :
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
  | fork (w x y : ℕ) (l r : Route)
def run (F a d : ℕ) (u : Form) (w : ℕ) (v : Form) : Bool :=
  follow (allow F a d) u (unpack 1024 w) == some v
def check (F a d : ℕ) : Route → Form → Bool
  | .stop w x y, u => run F a d u w (x,y) && decide (0 < x ∧ x < a ∧ y ≤ d)
  | .fork w x y l r, u => run F a d u w (x,y) && x%3==2 && y%3==0 &&
      check F a d l (x/3,y/3) && check F a d r (3*x+2,3*y)

theorem walk {P : ℕ → Prop} {F B a d w i : ℕ} (inv : ∀ n,P n ↔ P (shortcutStep n))
    (paid : Paid P B) (fee : F*(a+d*i) < B)
    {u v : Form} (ok : run F a d u w v=true) : P (value u i) ↔ P (value v i) := by
  unfold run at ok
  exact walk_label inv (allow_ok paid fee) _ _ _ (beq_iff_eq.mp ok)

theorem route {P : ℕ → Prop} {F B a d i : ℕ} (inv : ∀ n,P n ↔ P (shortcutStep n))
    (paid : Paid P B) (fee : F*(a+d*i) < B)
    {r : Route} {u : Form} (ok : check F a d r u=true) :
    ∃ z, 0 < z ∧ z < a+d*i ∧ (P (value u i) ↔ P z) := by
  induction r generalizing u with
  | stop w x y =>
    simp only [check,Bool.and_eq_true,decide_eq_true_eq] at ok
    have m := Nat.mul_le_mul_right i ok.2.2.2
    refine ⟨value (x,y) i,?_,?_,walk inv paid fee ok.1⟩ <;> dsimp [value] <;> omega
  | fork w x y l r il ir =>
    simp only [check,Bool.and_eq_true,beq_iff_eq] at ok
    obtain ⟨⟨⟨⟨h,bit⟩,tri⟩,hl⟩,hr⟩ := ok
    have seg : P (value u i) ↔ P (x+y*i) := walk inv paid fee h
    rcases fork3 inv (test_mod x y i 3 2 bit tri) with low|high
    · have e : (x+y*i)/3 = value (x/3,y/3) i := by
        have d3 := congrArg (fun j => j*i) (show y=3*(y/3) by omega)
        dsimp only [value] at *
        rw [Nat.mul_assoc] at d3
        omega
      rw [e] at low
      obtain ⟨z,p,q,hz⟩ := il hl
      exact ⟨z,p,q,seg.trans (low.trans hz)⟩
    rw [show 3*(x+y*i)+2 = value (3*x+2,3*y) i by dsimp [value];ring] at high
    obtain ⟨z,p,q,hz⟩ := ir hr
    exact ⟨z,p,q,seg.trans (high.trans hz)⟩

inductive Tree where
  | leaf (boost : Bool) (r : Route)
  | two (x y : Tree)
  | three (x y z : Tree)

def test (F : ℕ) : Tree → ℕ → ℕ → Bool
  | .leaf true r,a,d => a%4==3 && d%4==0 && check F a d r (3*a+2,3*d)
  | .leaf false r,a,d => check F a d r (a,d)
  | .two x y,a,d => test F x a (2*d) && test F y (a+d) (2*d)
  | .three x y z,a,d => test F x a (3*d) && test F y (a+d) (3*d) && test F z (a+2*d) (3*d)

def Desc (P : ℕ → Prop) (F B n : ℕ) := F*n < B → Drop P n

theorem sound {P : ℕ → Prop} (hp : ∀ n,P n ↔ P (shortcutStep n))
    {F B : ℕ} (paid : Paid P B) :
    ∀ (c : Tree) (a d : ℕ), 0 < a → test F c a d=true → ∀ t, Desc P F B (a+d*t)
  | .leaf false r,a,d,_,ok,t => by
    intro fee
    exact route hp paid fee (r:=r) (u:=(a,d)) ok
  | .leaf true r,a,d,_,ok,t => by
    intro fee
    simp only [test,Bool.and_eq_true,beq_iff_eq] at ok
    have h := test_mod a d t 4 3 ok.1.1 ok.1.2
    rcases B09RunRank.fork hp (by omega : (a+d*t)%2=1) with low|⟨_,high⟩
    · exact ⟨(a+d*t)/2,by omega,by omega,low⟩
    obtain ⟨z,p,q,hz⟩ := route hp paid fee ok.2
    rw [show 3*(a+d*t+1)-1=value (3*a+2,3*d) t by
          dsimp [value];rw [Nat.mul_assoc];omega] at high
    exact ⟨z,p,q,high.trans hz⟩
  | .two x y,a,d,ha,ok,t => by
    simp only [test,Bool.and_eq_true] at ok
    rcases Nat.mod_two_eq_zero_or_one t with h|h
    · have eq : t=2*(t/2) := by omega
      rw [eq,←Nat.mul_assoc,mul_comm d]
      exact sound hp paid x _ _ ha ok.1 _
    · have eq : t=1+2*(t/2) := by omega
      rw [eq, Nat.mul_add, mul_one, ←Nat.add_assoc, ←Nat.mul_assoc,mul_comm d 2]
      exact sound hp paid y _ _ (by omega) ok.2 _
  | .three x y z,a,d,ha,ok,t => by
    simp only [test,Bool.and_eq_true] at ok
    rcases (show t%3=0 ∨ t%3=1 ∨ t%3=2 by omega) with h|h|h
    · have eq : t=3*(t/3) := by omega
      rw [eq,←Nat.mul_assoc,mul_comm d]
      exact sound hp paid x _ _ ha ok.1.1 _
    · have eq : t=1+3*(t/3) := by omega
      rw [eq, Nat.mul_add, mul_one, ←Nat.add_assoc, ←Nat.mul_assoc,mul_comm d 3]
      exact sound hp paid y _ _ (by omega) ok.1.2 _
    · have eq : t=2+3*(t/3) := by omega
      rw [eq, Nat.mul_add, mul_comm d 2, ←Nat.add_assoc, ←Nat.mul_assoc,mul_comm d 3]
      exact sound hp paid z _ _ (by omega) ok.2 _


theorem join2 {x y : Tree} {F a d : ℕ} (l : test F x a (2*d)=true)
    (r : test F y (a+d) (2*d)=true) : test F (.two x y) a d=true := by
  simp only [test,Bool.and_eq_true];exact ⟨l,r⟩
theorem join3 {x y z : Tree} {F a d : ℕ} (l : test F x a (3*d)=true)
    (m : test F y (a+d) (3*d)=true) (r : test F z (a+2*d) (3*d)=true) :
    test F (.three x y z) a d=true := by
  simp only [test,Bool.and_eq_true];exact ⟨⟨l,m⟩,r⟩

theorem dropOf {F : ℕ} {root : Tree} (accepted : test F root 3 4=true) {P : ℕ → Prop} (hp : ∀ n,P n ↔ P (shortcutStep n))
    {B n : ℕ} (paid : Paid P B) (h : 1 < n) (budget : F*n < B) :
    Drop P n := by
  by_cases even : n%2=0
  · exact ⟨n/2, by omega, by omega, by simpa [shortcutStep,Nat.even_iff,even] using hp n⟩
  by_cases rise : n%4=3
  · have e : 3+4*(n/4)=n := by omega
    have g := sound hp paid root 3 4 (by decide) accepted (n/4)
    rw [e] at g
    exact g budget
  · have step : shortcutStep n=(3*n+1)/2 := by simp [shortcutStep,Nat.even_iff,even]
    have he : ((3*n+1)/2)%2=0 := by omega
    have two : shortcutStep ((3*n+1)/2)=((3*n+1)/2)/2 :=
      by simp [shortcutStep,Nat.even_iff,he]
    have join := (hp n).trans (hp (shortcutStep n))
    rw [step,two] at join
    exact ⟨((3*n+1)/2)/2,by omega,by omega,join⟩

theorem intervalOf {F : ℕ} {root : Tree} (accepted : test F root 3 4=true) {P : ℕ → Prop} (hp : ∀ n,P n ↔ P (shortcutStep n))
    {B n : ℕ} (paid : Paid P B) (pos : 0<n) (budget : F*n < B) : P n ↔ P 1 := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases e : n=1
    · rw [e]
    obtain ⟨y,p,q,r⟩ := dropOf accepted hp paid (by omega) budget
    exact r.trans (ih y q p (lt_of_le_of_lt (Nat.mul_le_mul_left F q.le) budget))

#print axioms intervalOf
end CollatzConjecture.B09Affordable
