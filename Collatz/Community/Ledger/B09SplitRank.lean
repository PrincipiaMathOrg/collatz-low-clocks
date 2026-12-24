import Collatz.Community.Ledger.B09LoopKernel

/-! A simultaneous bound for the three children. The low interval and the
two requests are explicit. No hypothesis that all smaller Qs hold. -/
namespace CollatzConjecture.B09SplitRank
open AdjacentSmoothTransport B09BottomDescent B09ThreeSmaller
set_option autoImplicit false
set_option maxRecDepth 6000
set_option maxHeartbeats 1500000

def w (j : ℕ) := 48341+59049*j
def low (j : ℕ) := 203707+248832*j
def high (j : ℕ) := 543214+663552*j
def price (j : ℕ) := 38*((3*w j+2)/8)+1

theorem rows (j : ℕ) :
    b9 j%288=82 ∧ a j%9=4 ∧ c j%9=7 ∧ c j%288=106 ∧
    (a j%288=(211+216*(j%4))%288) ∧ (b j%288=(247+96*(j%3))%288) ∧
    (b j%9=1 ↔ j%3=1) ∧ (b j%9=1 → b j%72=55 ∧ b9 j<152*b j) := by
  unfold a b c b9
  omega

theorem no_direct (V : ℕ → ℕ) (j : ℕ) :
    ¬ (∀ n, (n=a j ∨ n=b j ∨ n=c j) → 0<n ∧ n%9=1 ∧ V n<V (b9 j)) := by
  intro h
  have h1 := (h (c j) (by simp)).2.1
  have h2 := (rows j).2.2.1
  omega

theorem fees (j : ℕ) :
    low j%144=91 ∧ low j<b9 j ∧ high j%144=46 ∧ b9 j<high j ∧
    high j<price j ∧ price j<3*b9 j := by
  unfold price w low high b9
  omega

variable {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
include inv

private theorem nf (k a m x y t : ℕ) (h : (shortcutStep^[k] a, 3^shortcutOddCount k a*m)=(x,y)) :
    P (a+2^k*m*t) ↔ P (x+y*t) := by
  have h₁ : shortcutStep^[k] a=x := (Prod.mk.inj h).1
  have h₂ : 3^shortcutOddCount k a*m=y := (Prod.mk.inj h).2
  exact shortcutLabel_add_mul_of_eq (k:=k) (u:=m) inv h₁ rfl rfl h₂.symm t

theorem left (j : ℕ) : Q P (low j) ↔ (P (w j) ↔ P (3*w j-1)) := by
  unfold Q low w
  rw [show 9*(203707+248832*j)-1=1833362+2^10*2187*j by omega,
      show 3*(48341+59049*j)-1=145022+177147*j by omega,
      show 248832=2^10*243 by decide]
  exact iff_congr (nf inv 10 203707 243 48341 59049 j (by decide +kernel))
    (nf inv 10 1833362 2187 145022 177147 j (by decide +kernel))

theorem right (j : ℕ) : Q P (high j) ↔ (P (w j) ↔ P (3*w j-2)) := by
  unfold Q high w
  rw [show 9*(543214+663552*j)-1=4888925+2^13*729*j by omega,
      show 3*(48341+59049*j)-2=145021+177147*j by omega,
      show 663552=2^13*81 by decide]
  exact iff_congr (nf inv 13 543214 81 48341 59049 j (by decide +kernel))
    (nf inv 13 4888925 729 145021 177147 j (by decide +kernel))

private theorem odd {t : ℕ} (ht : t%2=1) : P (3*t+1) ↔ P t := by
  rw [show 3*t+1=2*((3*t+1)/2) by omega,double_label inv]
  exact (odd_label inv ht (by omega)).symm

private theorem quarter (u : ℕ) :
    (P (3*(4*u)+1) ↔ P (3*(3*u)+1)) ∧ (P (6*(4*u)+1) ↔ P (6*(3*u)+1)) := by
  constructor
  · convert B09LoopKernel.down inv (3*u) using 2; omega
  · convert B09LoopKernel.down inv (6*u) using 2 <;> omega

theorem squeeze (d : ℕ) (pos : 0<d) (link : P (3*d+1) ↔ P (6*d+1)) :
    ∃ z, 0<z ∧ 2*z≤3*d ∧ (P (3*d+1) ↔ P z) := by
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    by_cases o : d%2=1
    · exact ⟨d,pos,by omega,odd inv o⟩
    by_cases t : d%4=2
    · refine ⟨3*(d/2),by omega,by omega,link.trans ?_⟩
      rw [show 6*d+1=4*(3*(d/2))+1 by omega,B09LoopKernel.down inv]
      exact odd inv (by omega)
    obtain ⟨u,rfl⟩ : ∃ u, d=4*u := ⟨d/4,by omega⟩
    obtain ⟨l,r⟩ := quarter inv u
    obtain ⟨z,p,f,h⟩ := ih (3*u) (by omega) (by omega) (l.symm.trans (link.trans r))
    exact ⟨z,p,by omega,l.trans h⟩

private theorem atFour {d : ℕ} (link : P (4*d+1) ↔ P (3*(4*d+1)-1)) :
    P (3*d+1) ↔ P (6*d+1) := by
  rw [B09LoopKernel.down inv,show 3*(4*d+1)-1=2*(6*d+1) by omega,
    double_label inv] at link
  exact link

private theorem powLabel (r t : ℕ) (o : t%2=1)
    (link : P (3*(2^r*t)+1) ↔ P (6*(2^r*t)+1)) :
    P (3*(2^r*t)+1) ↔ P (3^((r+1)/2)*t) := by
  induction r using Nat.strong_induction_on generalizing t with
  | ind r ih =>
    match r with
    | 0 => simpa using odd inv o
    | 1 =>
      refine link.trans ?_
      rw [show 6*(2^1*t)+1=4*(3*t)+1 by omega,B09LoopKernel.down inv]
      exact odd inv (t:=3*t) (by omega)
    | r+2 =>
      rw [show 2^(r+2)*t=4*(2^r*t) by rw [pow_add]; ring] at link ⊢
      obtain ⟨l,h⟩ := quarter inv (2^r*t)
      have re := l.symm.trans (link.trans h)
      rw [show 3*(2^r*t)=2^r*(3*t) by ring] at re l
      refine l.trans ?_
      rw [show (r+2+1)/2=(r+1)/2+1 by omega, pow_succ, mul_assoc]
      exact ih r (by omega) (3*t) (by omega) re

private theorem halvePow (r t : ℕ) : P (2^r*t) ↔ P t := by
  induction r with
  | zero => simp
  | succ r ih => rw [pow_succ',mul_assoc,double_label inv,ih]

theorem oddBranch (j r t : ℕ) (paid : Paid P (b9 j)) (o : t%2=1)
    (shape : w j=4*(2^r*t)+1) :
    Q P (b9 j) ↔ (P t ↔ P (3^((r+1)/2)*t)) := by
  have h := (left inv j).mp (paid (low j) (by unfold low; omega)
    (Or.inl (fees j).1) (fees j).2.1)
  rw [shape] at h
  have l := powLabel inv r t o (atFour inv h)
  rw [nine inv]
  unfold Near
  rw [show 1+(48339+59049*j)=2*(2*(2^r*t)) by unfold w at shape; omega,
      show 2+(48339+59049*j)=4*(2^r*t)+1 by unfold w at shape; omega,
      double_label inv,double_label inv,halvePow inv,B09LoopKernel.down inv,l]

private theorem evenWay {v : ℕ} (big : 2<v) (ev : v%2=0) :
    P (v-1) ↔ P (3*v-2) := by
  rw [odd_label inv (x:=v-1) (y:=(3*v-2)/2) (by omega) (by omega)]
  exact (double_label inv ((3*v-2)/2)).symm.trans (by rw [show 2*((3*v-2)/2)=3*v-2 by omega])

theorem evenBranch (j : ℕ) (ev : w j%2=0) :
    Q P (b9 j) ↔ Q P (high j) := by
  rw [nine inv,right inv]
  unfold Near
  rw [show 1+(48339+59049*j)=w j-1 by unfold w; omega,
      show 2+(48339+59049*j)=w j by unfold w; omega,
      evenWay inv (by unfold w; omega) ev]
  exact iff_comm

/-- A bounded pair of representatives for all admissible W, independent of j. -/
theorem twoLabels (v : ℕ) (big : 2<v) (trit : v%3=2)
    (l : v%2=1 → (P v ↔ P (3*v-1))) (r : v%2=0 → (P v ↔ P (3*v-2)))
    (small : ∀ x, 0<x → 8*x≤3*v+2 → (P x ↔ P 1)) :
    (P (v-1) ↔ P 1) ∧ (P v ↔ P 1) := by
  by_cases ev : v%2=0
  · have eq := (r ev).trans (evenWay inv big ev).symm
    suffices hv : P v ↔ P 1 from ⟨eq.symm.trans hv,hv⟩
    by_cases q : v%4=0
    · rw [show v=2*(2*(v/4)) by omega,double_label inv,double_label inv]
      exact small _ (by omega) (by omega)
    by_cases m : v%8=2
    · rw [show v=2*(v/2) by omega,double_label inv,
          odd_label inv (x:=v/2) (y:=2*((3*v+2)/8)) (by omega) (by omega),double_label inv]
      exact small _ (by omega) (by omega)
    · rw [r ev,show 3*v-2=2*(2*(2*((3*v-2)/8))) by omega,
          double_label inv,double_label inv,double_label inv]
      exact small _ (by omega) (by omega)
  have hl := l (by omega)
  by_cases two : v%4=3
  · have g := hl.trans (B09LoopKernel.pair inv two)
    have a : P (v-1) ↔ P 1 := by
      rw [show v-1=3*((v-2)/3)+1 by omega,odd inv (t:=(v-2)/3) (by omega)]
      exact small _ (by omega) (by omega)
    exact ⟨a,g.trans a⟩
  obtain ⟨d,hd⟩ : ∃ d, v=4*d+1 := ⟨v/4,by omega⟩
  subst v
  obtain ⟨z,p,f,h⟩ := squeeze inv d (by omega) (atFour inv hl)
  rw [show 4*d+1-1=2*(2*d) by omega,double_label inv,double_label inv,B09LoopKernel.down inv]
  exact ⟨small _ (by omega) (by omega),h.trans (small z p (by omega))⟩

theorem together (j : ℕ)
    (l : w j%2=1 → Q P (low j)) (r : w j%2=0 → Q P (high j))
    (small : ∀ x, 0<x → 38*x<price j → (P x ↔ P 1)) :
    Q P (a j) ∧ Q P (b j) ∧ Q P (c j) ∧ Q P (b9 j) := by
  obtain ⟨lm,lw⟩ := twoLabels inv (w j) (by unfold w; omega) (by unfold w;omega)
    (fun e => (left inv j).mp (l e)) (fun e => (right inv j).mp (r e))
    (fun x p h => small x p (by unfold price; omega))
  have x := small (X j) (by unfold X; omega) (by unfold X price w;omega)
  have u := small (U j) (by unfold U; omega) (by unfold U price w;omega)
  rw [show w j-1=48340+59049*j by unfold w;omega] at lm
  have qa := (one inv j).mpr (u.trans lm.symm)
  have qb := (two inv j).mpr (x.trans lw.symm)
  have qc := (three inv j).mpr (x.trans u.symm)
  exact ⟨qa,qb,qc,(B09ThreeSmaller.split inv j).mpr (iff_of_true qb (iff_of_true qa qc))⟩

theorem atBudget (j B : ℕ) (fee : price j ≤ B)
    (rowsBelow : ∀ n, 0<n → n%144=91 ∨ n%144=46 → n<B → Q P n)
    (small : ∀ x, 0<x → 38*x<B → (P x ↔ P 1)) :
    Q P (a j) ∧ Q P (b j) ∧ Q P (c j) ∧ Q P (b9 j) := by
  obtain ⟨g,h,i,k,m,_⟩ := fees j
  exact together inv j (fun _ => rowsBelow _ (by unfold low; omega) (Or.inl g) (by omega))
    (fun _ => rowsBelow _ (by omega) (Or.inr i) (by omega))
    (fun x p f => small x p (by omega))

end CollatzConjecture.B09SplitRank
