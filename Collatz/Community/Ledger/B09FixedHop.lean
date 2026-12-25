import Collatz.Community.Ledger.B09RankPeel

/-! A deterministic decreasing step, with at most one tripling
comparison. A nonzero second component records the argument of
the comparison. All choices are computed from the input alone. -/
namespace CollatzConjecture.B09FixedHop
open AdjacentSmoothTransport B09BottomDescent B09RankPeel
set_option autoImplicit false
set_option maxHeartbeats 950000
set_option maxRecDepth 5000

/-- Applied to n+1. True selects the longer fork. -/
def flag (t : ℕ) : Bool :=
  if h : 0<t ∧ t%2=0 then !(flag (t/2)) else decide (t%4=3)
termination_by t
decreasing_by omega

theorem flag_spec (d q : ℕ) (odd : q%2=1) :
    flag (2^d*q) = true ↔ 3^d*q%4=3 := by
  induction d with
  | zero => rw [pow_zero,pow_zero,one_mul,flag, dite_eq_right (by omega),decide_eq_true_eq]
  | succ d ih =>
    have a : 0<q := by omega
    have b : 0<2^d*q := by positivity
    have c : 3^d*q%2=1 := by rw [Nat.mul_mod,Nat.pow_mod];simp [odd]
    rw [pow_succ',mul_assoc,pow_succ',mul_assoc,flag,dite_eq_left (by omega),
      show 2*(2^d*q)/2=2^d*q by omega]
    cases e : flag (2^d*q) <;> rw [e] at ih <;> simp at ih ⊢ <;> omega

/-- The multiple-of-three case at 8t+3 passes through m=9t+4. -/
def middle (t : ℕ) : ℕ × ℕ :=
  let m := 9*t+4
  if m%2=0 then (m/2,0)
  else if m%4=1 then ((3*m+1)/4,0)
  else if flag (m+1) then (t,6*t+3)
  else (m/2,0)

def hop (n : ℕ) : ℕ × ℕ :=
  if n%2=0 then (n/2,0)
  else if n%4=1 then ((3*n+1)/4,0)
  else if n%3=2 then ((2*n-1)/3,0)
  else if flag (n+1) then
    if n%3=1 then ((n-1)/6,(2*n+1)/3)
    else if n%8=7 then ((n-3)/12,n/3)
    else middle (n/8)
  else (n/2,0)

def Bounds (n : ℕ) (p : ℕ × ℕ) :=
  0<p.1 ∧ p.1<n ∧ (p.2≠0 → p.2%8=5 ∧ 4*p.2≤3*n+3 ∧ 6*p.1<n)

theorem middle_bounds (t : ℕ) : Bounds (8*t+3) (middle t) := by
  unfold Bounds middle
  dsimp only
  split_ifs <;> dsimp only <;> omega

theorem bounds {n : ℕ} (h : 1<n) : Bounds n (hop n) := by
  unfold hop
  split_ifs
  all_goals try unfold Bounds;dsimp only;omega
  have u := middle_bounds (n/8)
  rw [show 8*(n/8)+3=n by omega] at u
  exact u

variable {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
include inv

theorem fork {n : ℕ} (odd : n%2=1) :
    (flag (n+1)=true → (P n ↔ P (2*n+1))) ∧
    (flag (n+1)=false → (P n ↔ P (n/2))) := by
  obtain ⟨d,q,e,o⟩ := B09RankPeel.split ((n+1)/2) (by omega)
  have f : n+1=2^(d+1)*q := by rw [pow_succ',mul_assoc,←e];omega
  have g := flag_spec (d+1) q o
  rw [←f] at g
  refine ⟨fun a => longer inv f (g.mp a),?_⟩
  intro no
  have m : (3^(d+1)*q)%2=1 := by rw [Nat.mul_mod,Nat.pow_mod];simp [o]
  have neg : ¬ (3^(d+1)*q)%4=3 := by rw [←g,no];simp
  rw [show n/2=(n-1)/2 by omega]
  exact halve inv f (by omega)

theorem short {v : ℕ} (b : v%8=5) : P v ↔ P ((v-1)/4) := by
  let a := (v-1)/4
  have h : v=4*a+1 ∧ a%2=1 := by unfold a;omega
  have l := odd_label inv (x:=v) (y:=2*(3*a+1)) (by omega) (by omega)
  have r := odd_label inv (x:=a) (y:=(3*a+1)/2) (by omega) (by omega)
  exact l.trans ((double_label inv _).trans (by
    rw [show 3*a+1=2*((3*a+1)/2) by omega,double_label inv];exact r.symm))

private theorem half {n : ℕ} (ev : n%2=0) : P n ↔ P (n/2) := by
  simpa only [shortcutStep_of_mod_two_eq_zero ev] using inv n

private theorem down {n : ℕ} (m : n%4=1) : P n ↔ P ((3*n+1)/4) :=
  (odd_label inv (y:=2*((3*n+1)/4)) (by omega) (by omega)).trans (double_label inv _)

def Align (P : ℕ → Prop) (n : ℕ) (p : ℕ × ℕ) :=
  if p.2=0 then (P n ↔ P p.1) else (P n ↔ P (3*p.2)) ∧ (P p.2 ↔ P p.1)

theorem middle_align (t : ℕ) : Align P (8*t+3) (middle t) := by
  have e : P (8*t+3) ↔ P (9*t+4) := by
    rw [odd_label inv (x:=8*t+3) (y:=12*t+5) (by omega) (by omega),
      odd_label inv (x:=12*t+5) (y:=2*(9*t+4)) (by omega) (by omega),double_label inv]
  unfold middle
  dsimp only
  split_ifs with a b c
  · exact e.trans (half inv a)
  · exact e.trans (down inv b)
  · have d := (fork inv (by omega : (9*t+4)%2=1)).1 c
    have s := short inv (v:=6*t+3) (by omega)
    have r := odd_label inv (x:=t) (y:=(6*t+3-1)/4) (by omega) (by omega)
    simp only [Align,ite_eq_right (by omega : 6*t+3≠0)]
    rw [show 3*(6*t+3)=2*(9*t+4)+1 by omega]
    exact ⟨e.trans d,s.trans r.symm⟩
  · exact e.trans ((fork inv (by omega : (9*t+4)%2=1)).2 (by simpa using c))

theorem align {n : ℕ} (h : 1<n) : Align P n (hop n) := by
  unfold hop
  split_ifs with a b c d e f
  · exact half inv a
  · exact down inv b
  · exact (odd_label inv (x:=(2*n-1)/3) (y:=n) (by omega) (by omega)).symm
  · have m := (fork inv (by omega : n%2=1)).1 d
    have s := short inv (v:=(2*n+1)/3) (by omega)
    simp only [Align,ite_eq_right (by omega : (2*n+1)/3≠0)]
    rw [show 3*((2*n+1)/3)=2*n+1 by omega,show (n-1)/6=((2*n+1)/3-1)/4 by omega]
    exact ⟨m,s⟩
  · have s := short inv (v:=n/3) (by omega)
    simp only [Align,ite_eq_right (by omega : n/3≠0)]
    rw [show 3*(n/3)=n by omega,show (n-3)/12=(n/3-1)/4 by omega]
    exact ⟨Iff.rfl,s⟩
  · have eq : 8*(n/8)+3=n := by omega
    have g := middle_align inv (n/8)
    rw [eq] at g
    exact g
  · exact (fork inv (by omega : n%2=1)).2 (by simpa using d)

#print axioms flag_spec
#print axioms middle_bounds
#print axioms bounds
#print axioms fork
#print axioms short
#print axioms middle_align
#print axioms align
end CollatzConjecture.B09FixedHop
