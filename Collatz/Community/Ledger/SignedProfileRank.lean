import Collatz.Community.Ledger.SignedProfiles

/-!
# Least extension of the chosen profile prices

Choose one path independently at each odd parameter. On every buyer of
a chosen path keep the specified price V. Strong buyers must prove full
agreement. Other selected buyers owe just the direction used on their path.
Outside the selected set all buyers owe full agreement. We construct a
pointwise least rank above V, keeping selected prices, that pays every
outside obligation from earlier duties for all invariant predicates.
-/
namespace CollatzConjecture.SignedPower.ProfileRank
open Profiles
set_option maxRecDepth 40000
set_option maxHeartbeats 3200000

abbrev Scheme := ℕ → Pick
abbrev Prices := ℕ → ℕ

def Chosen (S : Scheme) (x : ℕ) :=
  ∃ t, t%2=1 ∧ ∃ l∈legs (S t), buy l t=x

def Agree (P : ℕ → Prop) (x : ℕ) := P x ↔ P (9*x-1)

def Signed (S : Scheme) (P : ℕ → Prop) (x : ℕ) :=
  ∀ t, t%2=1 → ∀ l∈legs (S t), buy l t=x → Due P (S t) x

def Duty (S : Scheme) (G P : ℕ → Prop) (x : ℕ) :=
  Signed S P x ∧ (G x → Agree P x)

def Ask (S : Scheme) (G P : ℕ → Prop) (x : ℕ) :=
  (Chosen S x → Duty S G P x) ∧ (¬Chosen S x → Agree P x)

def Credit (S : Scheme) (G : ℕ → Prop) (V : Prices) (P : ℕ → Prop) (m : ℕ) :=
  ∀ x, Chosen S x → V x< m → Duty S G P x

def Earlier (S : Scheme) (G : ℕ → Prop) (W : Prices) (P : ℕ → Prop) (x : ℕ) :=
  ∀ y, 0< y → y%9=1 → W y< W x → Ask S G P y

def Ready (S : Scheme) (G : ℕ → Prop) (V : Prices) (x m : ℕ) :=
  ∀ P, Inv P → Credit S G V P m → Agree P x

variable {S : Scheme} {P G : ℕ → Prop} {V W : Prices} {x y C L m n t : ℕ}
  {l k : Leg}

theorem chosen_valid (e : Chosen S x) : 0< x ∧ x%9=1 := by
  obtain ⟨t,_,l,w,rfl⟩:=e
  exact valid (selected w) t

theorem located (o : t%2=1) (a : l∈legs (S t)) : Chosen S (buy l t) :=
  ⟨t,o,l,a,rfl⟩

theorem exact_charge (o : t%2=1) (a : l∈legs (S t)) :
    Signed S P (buy l t) ↔ Due P (S t) (buy l t) := by
  constructor
  · exact fun h => h t o l a rfl
  intro h u p k b e
  have d:=(Profiles.unique (selected b) (selected a) p o e).2.2
  rwa [d]

theorem by_full (a : Agree P x) : Duty S G P x := by
  refine ⟨fun t _ _ _ _ => ?_,fun _ => a⟩
  unfold Due
  split
  · exact a.mpr
  exact a.mp

theorem ask_full (a : Agree P x) : Ask S G P x :=
  ⟨fun _ => by_full a,fun _ => a⟩

theorem available (o : t%2=1) (h : Credit S G V P m)
    (b : ∀ l∈legs (S t), V (buy l t)< m) : Pays P (S t) t :=
  fun l a => (h _ (located o a) (b l a)).1 t o l a rfl

theorem at_bound (u : Threshold C)
    (b : ∀ y, y≤ maximum*(C*(9*x)) → V y< m) : Ready S G V x m := by
  intro P i h
  by_cases a : x=0
  · subst x
    exact Iff.rfl
  have f : Prior P (C*(9*x)) := by
    intro t o w
    apply payment i o (s:=S t)
    apply available o h
    intro l z
    exact b _ (((amount (selected z) o).2).trans (Nat.mul_le_mul_left _ w.le))
  exact (u P i _ f x (by omega) (Nat.mul_le_mul_left _ (by omega))).trans
    (u P i _ f (9*x-1) (by omega) (Nat.mul_le_mul_left _ (by omega))).symm

theorem linear_fee (u : Threshold C) (h : ∀ y, V y≤ L*y) :
    Ready S G V x (L*(maximum*(C*(9*x)))+1) :=
  at_bound u (fun y b => Nat.lt_succ_of_le ((h y).trans (Nat.mul_le_mul_left L b)))

theorem finite_range (V : Prices) (n : ℕ) : ∃ m, ∀ y, y≤ n → V y< m := by
  induction n with
  | zero =>
    exact ⟨V 0+1,fun y h => by rw [show y=0 by omega];omega⟩
  | succ n ih =>
    obtain ⟨m,h⟩:=ih
    refine ⟨max m (V (n+1)+1),fun y l => ?_⟩
    by_cases a : y=n+1
    · rw [a]; exact (Nat.lt_succ_self _).trans_le (le_max_right ..)
    exact (h y (by omega)).trans_le (le_max_left ..)

theorem exists_ready (S : Scheme) (G : ℕ → Prop) (V : Prices) (x : ℕ) :
    ∃ m, Ready S G V x m := by
  obtain ⟨C,_,u⟩:=linear_bound
  obtain ⟨m,h⟩:=finite_range V (maximum*(C*(9*x)))
  exact ⟨m,at_bound u h⟩

noncomputable def fee (S : Scheme) (G : ℕ → Prop) (V : Prices) (x : ℕ) := by
  classical
  exact Nat.find (exists_ready S G V x)

theorem receipt (S : Scheme) (G : ℕ → Prop) (V : Prices) (x : ℕ) :
    Ready S G V x (fee S G V x) := by
  classical
  exact Nat.find_spec (exists_ready S G V x)

theorem first (a : Ready S G V x m) : fee S G V x≤ m := by
  classical
  exact Nat.find_min' (exists_ready S G V x) a

noncomputable def rank (S : Scheme) (G : ℕ → Prop) (V : Prices) (x : ℕ) : ℕ := by
  classical
  exact if Chosen S x then V x else max (V x) (fee S G V x)

theorem keep (a : Chosen S x) : rank S G V x=V x := by
  rw [rank,ite_eq_left a]

theorem outside (a : ¬Chosen S x) : rank S G V x=max (V x) (fee S G V x) := by
  rw [rank,ite_eq_right a]

theorem floor (S : Scheme) (G : ℕ → Prop) (V : Prices) (x : ℕ) :
    V x≤ rank S G V x := by
  rw [rank]
  split
  · exact le_rfl
  exact le_max_left ..

theorem earlier_credit (h : Earlier S G (rank S G V) P x) :
    Credit S G V P (rank S G V x) := by
  intro y a b
  obtain ⟨p,q⟩:=chosen_valid a
  exact (h y p q (by rwa [keep a])).1 a

theorem earlier_of_credit (i : Inv P) (h : Credit S G V P (rank S G V x)) :
    Earlier S G (rank S G V) P x := by
  intro y _ _ a
  constructor
  · intro b
    exact h y b ((floor S G V y).trans_lt a)
  intro b
  rw [outside b] at a
  exact receipt S G V y P i (fun z c l => h _ c
    (l.trans ((le_max_right ..).trans_lt a)))

theorem budget (i : Inv P) (a : Chosen S x) :
    Earlier S G (rank S G V) P x ↔ Credit S G V P (V x) := by
  have w : Earlier S G (rank S G V) P x ↔ Credit S G V P (rank S G V x) :=
    ⟨earlier_credit,earlier_of_credit i⟩
  rwa [keep a] at w

theorem paid (i : Inv P) (a : ¬Chosen S x)
    (h : Earlier S G (rank S G V) P x) : Agree P x := by
  have e:=earlier_credit h
  rw [outside a] at e
  exact receipt S G V x P i (fun y c l => e y c (l.trans_le (le_max_right ..)))

/- Minimality on the actual domain b positive and b=1 modulo nine. -/
structure Admissible (S : Scheme) (G : ℕ → Prop) (V W : Prices) : Prop where
  lower : ∀ x, 0< x → x%9=1 → V x≤ W x
  fix : ∀ x, Chosen S x → W x=V x
  other : ∀ x, 0< x → x%9=1 → ¬Chosen S x →
    ∀ P, Inv P → Earlier S G W P x → Agree P x

theorem admissible (S : Scheme) (G : ℕ → Prop) (V : Prices) :
    Admissible S G V (rank S G V) :=
  ⟨fun x _ _ => floor S G V x,fun _ a => keep a,
    fun _ _ _ a _ i h => paid i a h⟩

theorem unroll (h : Admissible S G V W) (i : Inv P)
    (c : Credit S G V P m) (x : ℕ) (p : 0< x) (u : x%9=1)
    (d : W x≤ m) (a : ¬Chosen S x) : Agree P x := by
  suffices z : ∀ n, ∀ y, 0< y → y%9=1 → W y=n → n≤ m → ¬Chosen S y → Agree P y from
    z _ _ p u rfl d a
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro y j v f e b
    apply h.other y j v b P i
    intro w l r k
    have q : W w< n := k.trans_eq f
    constructor
    · intro g
      apply c w g
      rw [←h.fix w g]
      exact q.trans_le e
    exact fun g => ih _ q _ l r rfl (q.le.trans e) g

theorem least (h : Admissible S G V W) (p : 0< x) (u : x%9=1) :
    rank S G V x≤ W x := by
  by_cases a : Chosen S x
  · rw [keep a,h.fix x a]
  rw [outside a]
  exact max_le (h.lower x p u)
    (first (fun _ i c => unroll h i c _ p u le_rfl a))

theorem bound (u : Threshold C) (h : ∀ y, V y≤ L*y) :
    rank S G V x≤ max (V x) (L*(maximum*(C*(9*x)))+1) := by
  by_cases a : Chosen S x
  · rw [keep a]
    exact le_max_left ..
  rw [outside a]
  exact max_le_max le_rfl (first (linear_fee u h))

/- Every selected duty already implied at its original price is removed. -/
def Covered (S : Scheme) (G : ℕ → Prop) (V : Prices) (x : ℕ) :=
  ∀ P, Inv P → Credit S G V P (V x) → Duty S G P x

def Left (S : Scheme) (G : ℕ → Prop) (V : Prices) (P : ℕ → Prop) :=
  ∀ x, Chosen S x → ¬Covered S G V x →
    Earlier S G (rank S G V) P x → Duty S G P x

theorem use_left (i : Inv P) (h : Left S G V P) (x : ℕ) (a : Chosen S x)
    (e : Credit S G V P (V x)) : Duty S G P x := by
  by_cases w : Covered S G V x
  · exact w _ i e
  exact h x a w ((budget i a).mpr e)

theorem every_selected (i : Inv P) (h : Left S G V P)
    (x : ℕ) (a : Chosen S x) : Duty S G P x := by
  suffices z : ∀ n, ∀ y, Chosen S y → V y=n → Duty S G P y from z _ _ a rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro y b v
    apply use_left i h y b
    exact fun d c w => ih _ (w.trans_eq v) d c rfl

theorem signed_all (i : Inv P) (h : Left S G V P) : Trip P := by
  intro t o
  apply payment i o (s:=S t)
  exact fun l w => (every_selected i h _ (located o w)).1 t o l w rfl

theorem all_positive (i : Inv P) (h : Left S G V P) (p : 0< x) :
    Agree P x := by
  have d:=signed_all i h
  exact (constant i d x p).trans (constant i d (9*x-1) (by omega)).symm

theorem remaining_steps (S : Scheme) (G : ℕ → Prop) (V : Prices) :
    (NoNontrivialCycle ∧ NoDivergentOrbit) ↔ Left S G V Reach := by
  constructor
  · intro h x a _ _
    have v:=(chosen_valid a).1
    have c:=collatz_of_open_steps h.1 h.2
    exact by_full (iff_of_true (c _ v) (c _ (by omega)))
  exact fun h => open_steps_iff.mpr (signed_all invariant h)

def FullBelow (W : Prices) (P : ℕ → Prop) (x : ℕ) :=
  ∀ y, 0< y → y%9=1 → W y< W x → Agree P y

theorem full (S : Scheme) (W : Prices) (P : ℕ → Prop) (x : ℕ) :
    Earlier S (fun _ => True) W P x ↔ FullBelow W P x := by
  constructor
  · intro h y p u w
    have a:=h y p u w
    by_cases b : Chosen S y
    · exact (a.1 b).2 trivial
    exact a.2 b
  exact fun h y p u w => ask_full (h y p u w)

theorem full_steps (S : Scheme) (V : Prices) :
    (NoNontrivialCycle ∧ NoDivergentOrbit) ↔
    ∀ x, Chosen S x → ¬Covered S (fun _ => True) V x →
      FullBelow (rank S (fun _ => True) V) Reach x → Agree Reach x := by
  rw [remaining_steps S (fun _ => True) V]
  exact ⟨fun h x a n e => (h x a n ((full ..).mpr e)).2 trivial,
    fun h x a n e => by_full (h x a n ((full ..).mp e))⟩


#print axioms chosen_valid
#print axioms located
#print axioms exact_charge
#print axioms by_full
#print axioms ask_full
#print axioms available
#print axioms at_bound
#print axioms linear_fee
#print axioms finite_range
#print axioms exists_ready
#print axioms receipt
#print axioms first
#print axioms keep
#print axioms outside
#print axioms floor
#print axioms earlier_credit
#print axioms earlier_of_credit
#print axioms budget
#print axioms paid
#print axioms admissible
#print axioms unroll
#print axioms least
#print axioms bound
#print axioms use_left
#print axioms every_selected
#print axioms signed_all
#print axioms all_positive
#print axioms remaining_steps
#print axioms full
#print axioms full_steps
end CollatzConjecture.SignedPower.ProfileRank
