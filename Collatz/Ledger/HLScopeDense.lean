import Collatz.Ledger.HLCenterCode

/-!
# Affordable signed charts at synchronized marks

At a chart (a,c), the scaled visitor is 2^a y = 13 x + c - 15.
Durations inside a segment may differ. At its two ends the same
dyadic exponent 4 restores both clocks, recovering HLCenter.Link.
-/

namespace CollatzConjecture.HLScopeDense

open Function HLCenter HLScopeScore

variable {x y z a b c d e f g h k n r t : ℕ}

def value (c x : ℕ) := 13*x+c-15

def Arc (a c b d x y : ℕ) : Prop :=
  ∃ t r k h : ℕ, 0<t ∧ r+a=t+b ∧ Hit x y t k ∧ Valid r k h ∧
    2^t*(13*y+d)+3^k*15=3^k*(13*x+c)+2^a*h+2^t*15

theorem arc (p : Valid t k g) (q : Valid r k h)
    (u : 0 < t) (v : r+a=t+b)
    (bal : 13*g+2^t*d+3^k*15=3^k*c+2^a*h+2^t*15)
    (eq : 2^t*y=3^k*x+g) : Arc a c b d x y := by
  refine ⟨t,r,k,h,u,v,p _ _ eq,q,?_⟩
  nlinarith only [bal,eq]

theorem Arc.join (p : Arc a c b d x y) (q : Arc b d e f y z) : Arc a c e f x z := by
  obtain ⟨t,r,k,h,u,v,hx,w,j⟩ := p
  obtain ⟨t',r',k',h',u',v',hy,w',j'⟩ := q
  refine ⟨t+t',r+r',k+k',_,by omega,by omega,hx.join hy,w.join w',?_⟩
  have l : (2:ℕ)^a*2^r=2^t*2^b := by
    rw [← pow_add,← pow_add,show a+r=t+b by omega]
  rw [pow_add 2 t t',pow_add 3 k k']
  nlinarith only [congrArg (fun n => 3^k'*n) j,congrArg (fun n => 2^t*n) j',
    congrArg (fun n => n*h') l]

def Live (x : ℕ) : Prop := Injective (fun i : ℕ => shortcutStep^[i] x)

theorem Live.high (p : Live x) : 1<x := by
  by_contra! w
  have h : shortcutStep^[2] x=shortcutStep^[0] x := by
    interval_cases x <;> decide
  exact (by decide : (2:ℕ)≠0) (p h)

theorem Arc.live (p : Arc a c b d x y) (l : Live x) : Live y := by
  obtain ⟨t,_,_,_,_,_,⟨u,_⟩,_⟩ := p
  intro i j eq
  have t : i+t=j+t := l (by
    simp only [iterate_add_apply,u]
    exact eq)
  omega

theorem Arc.link (p : Arc a c a d x y) (l : Live x) :
    Link a x y (value c x) (value d y) := by
  have px := l.high
  have py := (p.live l).high
  have ex : value c x+15=13*x+c := by unfold value; omega
  have ey : value d y+15=13*y+d := by unfold value; omega
  obtain ⟨t,r,k,h,u,v,hx,w,j⟩ := p
  rw [show r=t by omega] at w
  apply HLCenter.link u hx w
  rw [← ex,← ey] at j
  nlinarith only [j]

#print axioms arc
#print axioms Arc.join
#print axioms Live.high
#print axioms Arc.live
#print axioms Arc.link

abbrev Stream := ℕ → ℕ

def Paid (x : ℕ) : Prop :=
  ∃ y : ℕ, 0<y ∧ y<x ∧ HasUnboundedOrbit y ∧
    shortcutLimitScore y ≤ (13/16:ℝ) * shortcutLimitScore x

theorem descent {X C : Stream} (u : HasUnboundedOrbit (X 0))
    (cap : ∀ i, C i ≤ 18) (path : ∀ i, Arc 4 (C i) 4 (C (i+1)) (X i) (X (i+1))) :
    Paid (X 0) := by
  have live (i : ℕ) : Live (X i) := by
    induction i with
    | zero => exact injective_shortcutIterates_of_hasUnboundedOrbit u
    | succ i ih => exact (path i).live ih
  have r : Route 4 X (fun i => value (C i) (X i)) :=
    fun i => (path i).link (live i)
  have px := (live 0).high
  have upper (i : ℕ) : value (C i) (X i) ≤ 13*(X i + 1) := by
    have := cap i
    unfold value
    omega
  have cost : value (C 0) (X 0) < 2^4*X 0 := by
    have := cap 0
    unfold value
    omega
  have pos : 0 < value (C 0) (X 0) := by unfold value; omega
  simpa only [show (2:ℝ)^4=16 by norm_num,Nat.cast_ofNat,Paid] using
    r.descent (by omega) u pos cost (by decide : 0 < 13) upper

theorem Paid.exclude (p : Paid x) (r : Least x) : False := by
  obtain ⟨z,h,_,u,l⟩ := p
  exact (r.minimal _ h u).not_gt (l.trans_lt (mul_lt_of_lt_one_left
    r.score_pos (by norm_num)))

#print axioms descent
#print axioms Paid.exclude

end CollatzConjecture.HLScopeDense
