import Collatz.Community.Ledger.PairedPeel

namespace CollatzConjecture.PairedOffDoor
open PairedOrbitCover

private theorem base_at_556 {x : ℕ} (h : shortcutStep^[556] x ≤ 2 ∧ 0 < shortcutStep^[556] x) :
    Same x 1 := by
  rcases h with ⟨u,l⟩
  by_cases b : shortcutStep^[556] x = 1
  · exact ⟨556,0,b⟩
  exact ⟨556,1,by rw [show shortcutStep^[1] 1 = 2 by decide]; omega⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
theorem base {p : ℕ} (z : 0 < p) (h : p ≤ 28) :
    Same (A p) 1 ∧ Same (B p) 1 := by
  have check : ∀ q : Fin 28,
      (shortcutStep^[556] (A (q.val + 1)) ≤ 2 ∧ 0 < shortcutStep^[556] (A (q.val + 1))) ∧
      (shortcutStep^[556] (B (q.val + 1)) ≤ 2 ∧ 0 < shortcutStep^[556] (B (q.val + 1))) := by
    decide +kernel
  obtain ⟨q,rfl⟩ := Nat.exists_eq_succ_of_ne_zero z.ne'
  obtain ⟨l,r⟩ := check ⟨q,by omega⟩
  exact ⟨base_at_556 l,base_at_556 r⟩

#print axioms base
end CollatzConjecture.PairedOffDoor

/-!
# S46. One price suffices to put the second endpoint on a door

The two strict prefixes are rebuilt for the very same cofactor
obstruction predicate. At active primary addresses we pay at least
the grade, hence at least eight times the address. The small inputs
above make the eligibility condition automatic at the new scale.
-/
namespace CollatzConjecture.PairedOffDoor
open PairedOrbitCover PairedGapTransfer PairedPeel
set_option maxHeartbeats 3200000
set_option maxRecDepth 54000

/-- A projection of Row314CriticalTransfer.Link. -/
def Pair (T V : ℕ → ℕ) (d b : ℕ) : Prop :=
  Active T d ∧ Active V b ∧
  (∃ P, Stable P ∧ Below T P d ∧ Below V P b ∧ ¬Q P d) ∧
  (∀ P, Stable P → Below T P d → Below V P b → (Q P d ↔ Q P b))

/-- Use charged and capL, capR, capT at a primary active address. -/
def Rates (T V : ℕ → ℕ) : Prop :=
  (∀ {c}, Active T c → Door c ∧ grade c ≤ T c) ∧
  (∀ {p}, 0<p → Active T (right p) → 36864 * right p ≤ T (right p)) ∧
  (∀ {p}, 0<p → T (left p) = 8 * left p) ∧
  (∀ {P p}, Stable P → 0<p → (Q P (left p) ↔ (P (B p) ↔ P (A p)))) ∧
  (∀ {P p}, Stable P → 0<p → (Q P (turn p) ↔ (P (B (2*p)) ↔ P (A p)))) ∧
  (∀ {x y}, Active V y → Door y → Door x → grade x < grade y → V x < V y)

variable {T V H : ℕ → ℕ} {P : ℕ → Prop} {d b q x m : ℕ}

private theorem band (x : ℕ) : 8*x ≤ grade x := by
  unfold PairedPeel.grade
  split <;> omega

private theorem at_one (i : Stable P) (h : Same x 1) : P x ↔ P 1 := by
  obtain ⟨_,_,e⟩ := h
  exact invariantLabel_of_meet i e

theorem floor_price (r : Rates T V) (a : Active T d) : 2^91 ≤ T d := by
  obtain ⟨w,g⟩ := r.1 a
  have lo := (band d).trans g
  obtain ⟨p,z,e|e|e⟩ := w
  · subst d
    by_cases le : p ≤ 28
    · obtain ⟨_,P,i,_,bad⟩ := a
      exact (bad ((r.2.2.2.1 i z).mpr
        ((at_one i (base z le).2).trans (at_one i (base z le).1).symm))).elim
    unfold left at *
    omega
  · subst d
    have h := r.2.1 z a
    unfold right at *
    omega
  · subst d
    by_cases le : p ≤ 12
    · obtain ⟨_,P,i,_,bad⟩ := a
      exact (bad ((r.2.2.2.2.1 i z).mpr
        ((at_one i (base (p:=2*p) (by omega) (by omega)).2).trans
          (at_one i (base z (by omega)).1).symm))).elim
    unfold turn at *
    omega

private theorem first_bad (i : Stable P) (e : ¬Below T P d) :
    ∃ x, Active T x ∧ T x < T d ∧ Below T P x ∧ ¬Q P x := by
  classical
  have ex : ∃ k, ∃ x, Valid x ∧ ¬Q P x ∧ T x=k ∧ k<T d := by
    by_contra no
    apply e
    intro x p z w
    by_contra h
    exact no ⟨_,x,⟨p,z⟩,h,rfl,w⟩
  obtain ⟨x,z,h,b,w⟩ := Nat.find_spec ex
  have prior : Below T P x := by
    intro y o p l
    by_contra u
    have j := l.trans_eq b
    exact Nat.find_min ex j ⟨y,⟨o,p⟩,u,rfl,j.trans w⟩
  exact ⟨x,⟨z,P,i,prior,h⟩,b.trans_lt w,prior,h⟩

/-- The rank alone certifies both the radius and the eligibility.
    In particular no grade bound, price test or site is an input. -/
theorem offdoor_transfer (v : Secondary V H Door) (r : Rates T V)
    (j : Pair T V d b) (h : T d < 2^48*b) : Door b := by
  by_contra off
  obtain ⟨fd,gd⟩ := r.1 j.1
  have high : 2^43 ≤ b := by have := floor_price r j.1; omega
  have cost : V b ≤ V d := by
    obtain ⟨P,_,_,k,bad⟩ := j.2.2.1
    exact le_of_not_gt fun lt => bad (k _ j.1.1.1 j.1.1.2 lt)
  obtain ⟨R,i,l,s,f⟩ := v.obstruction j.2.1 off high
  have small (c : ℕ) (ac : Active T c) (lt : T c ≤ T d) : Q R c := by
    obtain ⟨fc,gc⟩ := r.1 ac
    exact s _ fc (by have := band c; omega)
  have u : Below T R d := by
    by_contra no
    obtain ⟨c,a,k,_,bad⟩ := first_bad i no
    exact bad (small c a k.le)
  have no : ¬ Below V R b := by
    intro k
    exact f ((j.2.2.2 R i u k).mp (small d j.1 le_rfl))
  obtain ⟨c,a,lt,_,bad⟩ := first_bad i no
  by_cases fc : Door c
  · have large : 2^45*b ≤ c := le_of_not_gt (fun k => bad (s _ fc k))
    have fall : V d < V c := r.2.2.2.2.2 a fc fd (by have := band c;omega)
    exact cost.not_gt (fall.trans lt)
  rcases (v.order fc lt.le).lt_or_eq with e|e
  · exact bad (l _ a.1.1 a.1.2 e)
  have p : Below H R c := fun _ o z g => l _ o z (g.trans_eq e)
  have eq := v.hub (x:=c) (y:=b) ⟨a.1,R,i,p,bad⟩ ⟨j.2.1.1,R,i,l,f⟩ e
  exact lt.ne (congrArg V eq)

/-- The normalized secondary endpoint bounds the first missing positive. -/
theorem normalized (v : Secondary V H Door) (j : Pair T V d b)
    (i : Stable P) (l : Below T P d) (k : Below V P b) (f : ¬Q P d)
    (early : ∀ n, 0 < n → n < m → P n) :
    ∃ t, b = 7570 + 294912*t ∧ m ≤ 1516 + 59049*t := by
  obtain ⟨t,e,p⟩ := v.norm j.2.1
  refine ⟨t,e,?_⟩
  by_contra! late
  exact f ((j.2.2.2 P i l k).mpr ((p P i).mpr
    (iff_of_true (early _ (by omega) (by omega)) (early _ (by omega) (by omega)))))

/-- Every Reverse has 2^40*q ≤ m. Only 59049/2^20 of this is needed.
    The conclusion also applies to a left comparison before its pin. -/
theorem left_door (v : Secondary V H Door) (r : Rates T V)
    (j : Pair T V d b) (i : Stable P) (l : Below T P d) (k : Below V P b)
    (f : ¬Q P d) (early : ∀ n, 0 < n → n < m → P n)
    (z : 0<q) (e : d=left q) (pay : 59049*2^20*q ≤ m) : Door b := by
  obtain ⟨t,g,w⟩ := normalized v j i l k f early
  apply offdoor_transfer v r j
  rw [e,r.2.2.1 z]
  unfold left
  omega

theorem reverse_door (v : Secondary V H Door) (r : Rates T V)
    (j : Pair T V d b) (i : Stable P) (l : Below T P d) (k : Below V P b)
    (f : ¬Q P d) (early : ∀ n, 0 < n → n < m → P n)
    (z : 0<q) (e : d=left q) (price : 2^40*q ≤ m) : Door b :=
  left_door v r j i l k f early z e (by omega)

#print axioms floor_price
#print axioms offdoor_transfer
#print axioms normalized
#print axioms left_door
#print axioms reverse_door
end CollatzConjecture.PairedOffDoor
