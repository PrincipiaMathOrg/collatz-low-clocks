import Collatz.Community.Ledger.Row314CriticalTransfer

namespace CollatzConjecture.Row314MinimumRank
open Row314CriticalTransfer (Valid Inv Active Distinct Link exists_link)
open Row314CommonRank (Below)
open ThreeLowPairRank (Q)
set_option maxRecDepth 30000
set_option maxHeartbeats 31000000

/-- The original order wins ties. -/
def price (U V : ℕ → ℕ) (t d : ℕ) : ℕ :=
  min (2*U d) (2*(t*V d)+1)

def winner (U V : ℕ → ℕ) (t b c : ℕ) : ℕ :=
  if U b ≤ t*V c then b else c

variable {U V : ℕ → ℕ} {b c d e t : ℕ} {P : ℕ → Prop}

theorem plain (eq : price U V t d=2*U d) (h : Below (price U V t) P d) :
    Below U P d := by
  intro x p u l
  apply h x p u
  rw [eq]
  exact (min_le_left (2*U x) (2*(t*V x)+1)).trans_lt (Nat.mul_lt_mul_of_pos_left l (by decide : 0 < (2:ℕ)))

theorem scaled (tp : 0 < t) (eq : price U V t d=2*(t*V d)+1)
    (h : Below (price U V t) P d) : Below V P d := by
  intro x p u l
  have lt := Nat.mul_lt_mul_of_pos_left l tp
  apply h x p u
  rw [eq]
  exact (min_le_right (2*U x) (2*(t*V x)+1)).trans_lt (by omega : 2*(t*V x)+1 < 2*(t*V d)+1)

theorem first (h : Active (price U V t) d) (eq : price U V t d=2*U d) :
    Active U d := by
  obtain ⟨v,F,inv,low,no⟩ := h
  exact ⟨v,F,inv,plain eq low,no⟩

theorem second (tp : 0 < t) (h : Active (price U V t) d)
    (eq : price U V t d=2*(t*V d)+1) : Active V d := by
  obtain ⟨v,F,inv,low,no⟩ := h
  exact ⟨v,F,inv,scaled tp eq low,no⟩

theorem shape (U V : ℕ → ℕ) (t d : ℕ) :
    price U V t d=2*U d ∨ price U V t d=2*(t*V d)+1 := by
  unfold price
  omega

theorem distinct (su : Distinct U) (sv : Distinct V) (tp : 0 < t) :
    Distinct (price U V t) := by
  intro d e a h eq
  rcases shape U V t d with l|l <;> rcases shape U V t e with r|r <;> rw [l,r] at eq
  · exact su (first a l) (first h r) (by omega)
  · omega
  · omega
  exact sv (second tp a l) (second tp h r) (Nat.eq_of_mul_eq_mul_left tp (by omega))

theorem joint (l : Below U P b) (r : Below V P c)
    (le : price U V t d ≤ 2*U b) (lt : price U V t d ≤ 2*(t*V c)+1) :
    Below (price U V t) P d := by
  intro x p u h
  by_cases small : U x < U b
  · exact l _ p u small
  by_cases short : V x < V c
  · exact r _ p u short
  have ge := Nat.mul_le_mul_left t (le_of_not_gt short)
  unfold price at h le lt
  omega

theorem keep (q : Link U b V c) (h : U b ≤ t*V c) :
    price U V t b=2*U b ∧ Link U b (price U V t) b ∧ Link (price U V t) b V c := by
  obtain ⟨F,inv,l,r,no⟩ := q.separated
  have le := h.trans (Nat.mul_le_mul_left t q.flip.first_cost)
  have e : price U V t b=2*U b := by unfold price; omega
  have f := joint l r (d:=b) (t:=t) e.le (by rw [e]; omega)
  refine ⟨e,⟨q.first,q.first,⟨F,inv,l,f,no⟩,.inl ⟨fun _ _ _ _ => Iff.rfl,
    fun _ _ _ _ => Iff.rfl⟩⟩,q.first,q.second,⟨F,inv,f,r,no⟩,?_⟩
  rcases q.matchArms with ⟨x,y⟩|⟨x,y⟩
  · exact .inl ⟨fun _ a w v => x _ a (plain e w) v,fun _ a w v => y _ a (plain e w) v⟩
  exact .inr ⟨fun _ a w v => x _ a (plain e w) v,fun _ a w v => y _ a (plain e w) v⟩

theorem move (tp : 0 < t) (q : Link U b V c) (h : t*V c < U b) :
    price U V t c=2*(t*V c)+1 ∧ Link U b (price U V t) c ∧ Link (price U V t) c V c := by
  obtain ⟨F,inv,l,r,no⟩ := q.separated
  have le := h.trans_le q.first_cost
  have e : price U V t c=2*(t*V c)+1 := by unfold price; omega
  have f := joint l r (d:=c) (t:=t) (by rw [e]; omega) e.le
  have other : ¬Q F c := fun z => no ((q.agreement inv l r).mpr z)
  refine ⟨e,⟨q.first,q.second,⟨F,inv,l,f,no⟩,?_⟩,q.second,q.second,⟨F,inv,f,r,other⟩,
    .inl ⟨fun _ _ _ _ => Iff.rfl,fun _ _ _ _ => Iff.rfl⟩⟩
  rcases q.matchArms with ⟨x,y⟩|⟨x,y⟩
  · exact .inl ⟨fun _ a v w => x _ a v (scaled tp e w),fun _ a v w => y _ a v (scaled tp e w)⟩
  exact .inr ⟨fun _ a v w => x _ a v (scaled tp e w),fun _ a v w => y _ a v (scaled tp e w)⟩

theorem select (tp : 0 < t) (q : Link U b V c) :
    Link U b (price U V t) (winner U V t b c) ∧ Link (price U V t) (winner U V t b c) V c := by
  unfold winner
  split
  next h => exact (keep q h).2
  next h => exact (move tp q (lt_of_not_ge h)).2

theorem resolve (su : Distinct U) (sv : Distinct V) (tp : 0 < t)
    (l : Link U b (price U V t) d) (r : Link (price U V t) d V c) :
    Link U b V c ∧ d=winner U V t b c := by
  obtain ⟨y,q,_⟩ := exists_link l.active sv
  obtain ⟨i,j⟩ := select tp q
  have eq := l.unique i (distinct su sv tp)
  rw [eq] at r
  have f := r.unique j sv
  subst y
  exact ⟨q,eq⟩

theorem active_iff (su : Distinct U) (sv : Distinct V) (tp : 0 < t) :
    Active (price U V t) d ↔ ∃ x y, Link U x V y ∧ d=winner U V t x y := by
  constructor
  · intro a
    obtain ⟨x,l,_⟩ := exists_link a su
    obtain ⟨y,r,_⟩ := exists_link a sv
    exact ⟨x,y,resolve su sv tp l.flip r⟩
  rintro ⟨x,y,q,rfl⟩
  exact (select tp q).2.active

def Paid (R : ℕ → ℕ) (x : ℕ) : Prop := ∀ P, Row314CriticalTransfer.Inv P → Below R P x → Q P x

theorem paid_iff (v : Valid d) : Paid U d ↔ ¬Active U d := by
  constructor
  · rintro p ⟨_,F,inv,l,no⟩
    exact no (p F inv l)
  intro h F inv l
  by_contra no
  exact h ⟨v,F,inv,l,no⟩

theorem replay (tp : 0 < t) (before : Below U P d → Q P d)
    (other : Below V P d → Q P d) (l : Below (price U V t) P d) : Q P d := by
  rcases shape U V t d with e|e
  · exact before (plain e l)
  exact other (scaled tp e l)

theorem retained_iff (su : Distinct U) (sv : Distinct V) (tp : 0 < t)
    (q : Link U b V c) (s : ¬Active V b) :
    Paid (price U V t) b ↔ t*V c < U b := by
  constructor
  · intro pay
    by_contra! h
    exact (paid_iff q.first).mp pay (keep q h).2.2.active
  intro hi
  apply (paid_iff q.first).mpr
  intro a
  obtain ⟨x,y,z,e⟩ := (active_iff su sv tp).mp a
  unfold winner at e
  split at e
  next l =>
    subst x
    have := z.unique q sv
    subst y
    exact (not_le_of_gt hi) l
  next =>
    subst y
    exact s z.flip.active

theorem moved_iff (su : Distinct U) (sv : Distinct V) (tp : 0 < t)
    (q : Link U b V c) (s : ¬Active U c) :
    Active (price U V t) c ↔ t*V c < U b := by
  constructor
  · intro a
    obtain ⟨x,y,z,e⟩ := (active_iff su sv tp).mp a
    unfold winner at e
    split at e
    next =>
      subst x
      exact (s z.active).elim
    next l =>
      subst y
      have := z.flip.unique q.flip su
      subst x
      exact lt_of_not_ge l
  intro h
  exact (move tp q h).2.2.active

/-- With disjoint active sets, paying the old endpoint on the merged
rank is exactly equivalent to exposing its partner there. -/
theorem exchange (su : Distinct U) (sv : Distinct V) (tp : 0 < t)
    (sep : ∀ ⦃x⦄, Active U x → Active V x → False) (q : Link U b V c) :
    Paid (price U V t) b ↔ Active (price U V t) c :=
  (retained_iff su sv tp q (sep q.active)).trans
    (moved_iff su sv tp q (fun a => sep a q.flip.active)).symm

#print axioms distinct
#print axioms keep
#print axioms move
#print axioms select
#print axioms resolve
#print axioms active_iff
#print axioms replay
#print axioms retained_iff
#print axioms moved_iff
#print axioms exchange
end CollatzConjecture.Row314MinimumRank
