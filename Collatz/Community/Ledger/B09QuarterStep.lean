import Collatz.Community.Ledger.B09AfterHop

namespace CollatzConjecture.B09QuarterStep
open AdjacentSmoothTransport B09BottomDescent
set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option maxRecDepth 14000


open B09FixedHop B09AfterHop

def pot (n : ℕ) :=
  if n%8=7 then 3*(n-1) else if n%3=1 then 4*(n-1) else 6*(n-1)

def choose (n : ℕ) : ℕ × ℕ :=
  let c := (n+1)/4
  let m := 9*(n/8)+4
  if n%2=0 then (n/2,0)
  else if n%4=1 then ((3*n+1)/4,0)
  else if n%3=2 then ((2*n-1)/3,0)
  else if flag (n+1)=false then (n/2,0)
  else if c%4=0 then (c/4,c)
  else if c%2=0 then ((3*(c/2)+1)/4,c)
  else if m%2=0 then (m/2,0)
  else if m%4=1 then ((3*m+1)/4,0)
  else if c%3=2 then ((2*c-1)/3,c)
  else (c,c)

def Fits (n : ℕ) (p : ℕ × ℕ) : Prop :=
  0<p.1 ∧ p.1<n ∧ pot p.1 ≤ pot n ∧
  (p.2≠0 → 4*p.2=n+1 ∧ p.2%3≠0 ∧
    (p.2%2=0 ∨ p.2%8=7) ∧ flag (4*p.2)=true ∧ 8*pot p.1 ≤ pot n)

theorem skip {n : ℕ} (h : flag (n+1)≠false) : n%32≠23 := by
  intro u
  have e := (flag_spec 3 (4*(n/32)+3) (by omega)).mp (by
    rw [show 2^3*(4*(n/32)+3)=n+1 by omega];simpa using h)
  norm_num at e
  omega


theorem limits (n : ℕ) : 3*(n-1) ≤ pot n ∧ pot n ≤ 6*(n-1) := by
  unfold pot;split_ifs <;> omega

private theorem oddWeight {n : ℕ} (h : n%8≠7) : 4*(n-1)≤pot n := by
  unfold pot;split_ifs <;> omega

private theorem unitWeight {n : ℕ} (h : n%3=1) : pot n≤4*(n-1) := by
  unfold pot;split_ifs <;> omega

private theorem free {n y : ℕ} (a : 0<y) (b : y<n)
    (g : pot y ≤ pot n) : Fits n (y,0) :=
  ⟨a,b,g,fun h => False.elim (h rfl)⟩

private theorem pay {n y c : ℕ} (a : 0<y) (b : y<n)
    (d : 4*c=n+1) (e : n%3≠2) (f : c%2=0 ∨ c%8=7) (l : flag (n+1)≠false)
    (g : 8*pot y ≤ pot n) : Fits n (y,c) :=
  ⟨a,b,by dsimp only;omega,fun _ => ⟨d,by dsimp only;omega,f,by dsimp only;rw [d];simpa using l,g⟩⟩

private theorem halfCost {n y : ℕ} (e : 2*y≤n) : pot y ≤ pot n := by
  have := (limits n).1
  have := (limits y).2
  omega

private theorem evenCost {n y : ℕ} (e : 32*(y-1)≤3*(n-1)) (u : y%3=1) :
    8*pot y ≤ pot n := by
  have := (limits n).1
  have := unitWeight u
  omega

private theorem oddCost {n y : ℕ} (a : n%8≠7) (b : y%8=7)
    (e : 6*(y-1)≤n-1 ∨ (n%3≠1 ∧ 4*(y-1)≤n-1)) :
    8*pot y ≤ pot n := by
  rw [pot,ite_eq_left b,pot,ite_eq_right a]
  split_ifs <;> omega

theorem fits {n : ℕ} (h : 1<n) : Fits n (choose n) := by
  unfold choose
  dsimp only
  split_ifs with a b c d e f g i k
  · exact free (by omega) (by omega) (halfCost (by omega))
  · apply free (by omega) (by omega)
    have := oddWeight (by omega : n%8≠7)
    have := unitWeight (by omega : ((3*n+1)/4)%3=1)
    omega
  · apply free (by omega) (by omega)
    by_cases sev : n%8=7
    · rw [pot,ite_eq_left (by omega),pot,ite_eq_left sev];omega
    conv => rhs;rw [pot,ite_eq_right sev,ite_eq_right (by omega)]
    exact (limits _).2.trans (by omega)
  · exact free (by omega) (by omega) (halfCost (by omega))
  · apply pay (by omega) (by omega) (by omega) c (by omega) d
    have := (limits n).1
    have := (limits ((n+1)/4/4)).2
    omega
  · have := skip d
    apply pay (by omega) (by omega) (by omega) c (by omega) d
    exact evenCost (by omega) (by omega)
  · apply free (by omega) (by omega)
    have := oddWeight (by omega : n%8≠7)
    have := (limits ((9*(n/8)+4)/2)).2
    omega
  · apply free (by omega) (by omega)
    have := oddWeight (by omega : n%8≠7)
    have := unitWeight (by omega : ((3*(9*(n/8)+4)+1)/4)%3=1)
    omega
  · apply pay (by omega) (by omega) (by omega) c (by omega) d
    exact oddCost (by omega) (by omega) (by omega)
  · apply pay (by omega) (by omega) (by omega) c (by omega) d
    exact oddCost (by omega) (by omega) (by omega)

variable {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
include inv

theorem quarter {n c : ℕ} (p : 0<n) (eq : 4*c=n+1) : P n ↔ P (9*c-1) :=
  (odd_label inv (y:=6*c-1) (by omega) (by omega)).trans
    (odd_label inv (by omega) (by omega))

def MatchQ (P : ℕ → Prop) (n : ℕ) (p : ℕ × ℕ) :=
  if p.2=0 then (P n ↔ P p.1) else (Q P p.2 ↔ (P n ↔ P p.1))

theorem alignQ {n : ℕ} (h : 1<n) : MatchQ P n (choose n) := by
  let t := (n+1)/4
  have p : t>0 ∨ n=2 := by unfold t;omega
  have reg : ∀ y, 4*t=n+1 → (P t ↔ P y) → MatchQ P n (y,t) := by
    intro y e f
    simp only [MatchQ,ite_eq_right (by omega : t≠0),Q]
    rw [← quarter inv (by omega : 0<n) e,f]
    exact iff_comm
  unfold choose
  dsimp only
  split_ifs with a b c d e f g i k
  · exact half inv a
  · exact down inv b
  · exact (odd_label inv (x:=(2*n-1)/3) (y:=n) (by omega) (by omega)).symm
  · exact (fork inv (by omega : n%2=1)).2 d
  · apply reg _ (by unfold t;omega)
    have z := (half inv (by unfold t;omega : t%2=0)).trans
      (half inv (by unfold t;omega : (t/2)%2=0))
    rw [show t/2/2=t/4 by omega] at z
    exact z
  · have s := skip d
    apply reg _ (by unfold t;omega)
    exact (half inv (by unfold t;omega : t%2=0)).trans
      (down inv (by unfold t;omega : (t/2)%4=1))
  · have l := B09AfterHop.center inv (n/8)
    rw [show 8*(n/8)+3=n by omega] at l
    exact l.trans (half inv g)
  · have l := B09AfterHop.center inv (n/8)
    rw [show 8*(n/8)+3=n by omega] at l
    exact l.trans (down inv i)
  · apply reg _ (by unfold t;omega)
    exact (odd_label inv (x:=(2*t-1)/3) (y:=t) (by unfold t;omega) (by unfold t;omega)).symm
  · exact reg t (by unfold t;omega) Iff.rfl

#print axioms skip
#print axioms limits
#print axioms fits
#print axioms quarter
#print axioms alignQ
end CollatzConjecture.B09QuarterStep
