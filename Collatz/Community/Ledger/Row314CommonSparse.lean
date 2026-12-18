import Collatz.Community.Ledger.Row314MixedRank
import Collatz.Community.Ledger.Row314FilteredPairs

namespace CollatzConjecture.Row314CommonSparse
open Row314CriticalTransfer (Active Link Distinct Valid Inv)
open Row314CriticalOriginal (old L lp original_buyer two_original original_distinct)
open Row314MixedRank (S W Fast profile)
open Row314CommonRank (Below parent)
open Row314Ray40Price (buyer)
open Row314FilteredPairs (Filtered)
open OneFamilyChainEndToEnd (reachesOne_shortcut_invariant)
open ThreeLowPairRank (Q)

set_option maxRecDepth 65000
set_option maxHeartbeats 40000000
set_option exponentiation.threshold 8192

/-- Replace just the cost of a comparison with a live 1729-table request.
Ordinary and selected terminal prices each retain their old order. -/
noncomputable def cost (d : ℕ) : ℕ := by
  classical
  exact if S d then min (1729*old d) (1917*(L*d)) else 1729*old d

def Paid (d : ℕ) : Prop := ∀ P, Row314CriticalTransfer.Inv P → Below cost P d → Q P d

variable {b d c z : ℕ} {P : ℕ → Prop}

theorem ceiling (d : ℕ) : cost d ≤ 1729*old d := by
  unfold cost
  split
  · exact min_le_left _ _
  exact le_rfl

theorem sparse (s : S d) : cost d ≤ 1917*(L*d) := by
  unfold cost
  rw [if_pos s]
  exact min_le_right _ _

theorem protected_at (p : b%144≠10) : cost b=1729*old b := by
  unfold cost
  exact if_neg (fun h => p (profile h))

theorem earlier (p : cost b=1729*old b) (low : Below cost P b) : Below old P b := by
  intro d dp unit lt
  exact low _ dp unit ((ceiling d).trans_lt (by rw [p]; omega))

/-- Recheck all payments of the common-rank head at their actual caller. -/
theorem replay (p : b%144≠10) (inv : Inv P)
    (known : Below Row314ResidualBuyerRank.rank P b → Q P b)
    (low : Below cost P b) : Q P b :=
  (Row314CriticalHead.step inv b).mpr known (earlier (protected_at p) low)

theorem parent_replay (h : ℕ) (inv : Inv P)
    (known : Below Row314ResidualBuyerRank.rank P (parent h) → Q P (parent h))
    (low : Below cost P (parent h)) : Q P (parent h) :=
  replay (b:=parent h) (by unfold parent; omega) inv known low

/-- A least point which disagrees with 1 forces a failed live request.
The comparison is reached at its actual new price. -/
theorem interval (inv : Inv P) (low : Below cost P b) (pos : 0 < z)
    (cash : 1917*(L*(1729*z)) ≤ cost b) : P z ↔ P 1 := by
  classical
  by_contra miss
  let F : ℕ → Prop := fun y => ¬(P y ↔ P 1)
  have invF : Row314CriticalTransfer.Inv F :=
    fun y => not_congr (iff_congr (inv y) Iff.rfl)
  have ex : ∃ y, 0 < y ∧ F y := ⟨z,pos,miss⟩
  let m := Nat.find ex
  have le : m ≤ z := Nat.find_min' ex ⟨pos,miss⟩
  have pp : 0 < m ∧ F m := Nat.find_spec ex
  have gt : 1 < m := by
    by_contra no
    have e : m=1 := by omega
    exact pp.2 (by rw [e])
  have least (x : ℕ) (xp : 0 < x) (fx : F x) : m ≤ x := Nat.find_min' ex ⟨xp,fx⟩
  obtain ⟨r,_,t,_,s,small,bad⟩ := Row314MixedRank.request invF gt pp.2 least
  let e:=TriplingOneFamilySparseRequests.parent r t
  have pr : e%144=10 := profile s
  have lt : e < 1729*z := lt_of_lt_of_le small (Nat.mul_le_mul_left _ le)
  have fee : cost e < cost b :=
    (sparse s).trans_lt ((Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_pos_left lt lp)
      (by decide : 0 < (1917:ℕ))).trans_le cash)
  have ok := low e (by omega) (by omega) fee
  exact bad (not_congr (iff_congr ok Iff.rfl))

theorem ray_price (t : ℕ) : cost (buyer t)=1729*(L*buyer t) := by
  rw [protected_at (b:=buyer t) (by unfold buyer; omega),original_buyer]

/-- A simultaneous payment for every parameter on original ray 40. -/
theorem ray (t : ℕ) : Paid (buyer t) := by
  intro P inv low
  apply Row314Ray40Prior.pay inv (earlier (protected_at (b:=buyer t) (by unfold buyer; omega)) low)
  intro z p lt
  apply interval inv low p
  rw [ray_price]
  calc
    _ = 1729*(L*(1917*z)) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ lt.le)

theorem sparse_below (inv : Inv P) (low : Below cost P b)
    (at_price : cost b=1917*(L*b)) (s : S b) : Below W P b := by
  classical
  intro x p u lt
  by_contra bad
  have ex : ∃ n, ∃ e, Valid e ∧ W e=n ∧ ¬Q P e := ⟨W x,x,⟨p,u⟩,rfl,bad⟩
  obtain ⟨e,v,eq,miss⟩ := Nat.find_spec ex
  have bound : W e ≤ W x := eq.trans_le (Nat.find_min' ex ⟨x,⟨p,u⟩,rfl,bad⟩)
  have wa : Active W e := by
    refine ⟨v,P,inv,?_,miss⟩
    intro f fp fa fl
    by_contra failed
    exact Nat.find_min ex (fl.trans_eq eq) ⟨f,⟨fp,fa⟩,rfl,failed⟩
  obtain ⟨h,cost_e,_⟩ := Row314MixedRank.active wa
  have cheap := bound.trans_lt lt
  rw [cost_e,Row314MixedRank.inside s] at cheap
  apply miss
  apply low e v.1 v.2
  rw [at_price]
  exact (sparse h).trans_lt (Nat.mul_lt_mul_of_pos_left
    (Nat.mul_lt_mul_of_pos_left cheap lp) (by decide))

structure Moved (d : ℕ) : Prop where
  support : S d
  active : Active W d
  slow : ¬Fast d
  exact_cost : cost d=1917*(L*d)
  lower : cost d < 1729*old d

theorem classify (a : Active cost d) :
    (Active old d ∧ cost d=1729*old d) ∨ Moved d := by
  obtain ⟨v,P,inv,low,miss⟩ := a
  rcases (ceiling d).eq_or_lt with h|h
  · exact .inl ⟨⟨v,P,inv,earlier h low,miss⟩,h⟩
  have yes : S d := by
    by_contra no
    unfold cost at h
    rw [if_neg no] at h
    omega
  have p : cost d=1917*(L*d) := by
    unfold cost at h ⊢
    rw [if_pos yes] at h ⊢
    omega
  have moved : Active W d := ⟨v,P,inv,sparse_below inv low p yes,miss⟩
  exact .inr ⟨yes,moved,(Row314MixedRank.active moved).2.2,p,h⟩

theorem split_prices (a : Active old b) (d : ℕ) :
    1729*old b≠1917*(L*d) := by
  obtain ⟨r,x|x⟩ := two_original a
  · rw [x,show L*d=4*((Row314CostedPointed.K*2^28)*d) by unfold L; ring]
    omega
  rw [x]
  intro eq
  have f : L*(1729*b)=L*(1917*d) := by
    rw [mul_left_comm L 1729,mul_left_comm L 1917]
    exact eq
  have := Nat.eq_of_mul_eq_mul_left lp f
  omega

theorem distinct : Distinct cost := by
  intro b d a f eq
  rcases classify a with ⟨x,xp⟩|x <;> rcases classify f with ⟨y,yp⟩|y
  · rw [xp,yp] at eq
    exact original_distinct x y (by omega)
  · rw [xp,y.exact_cost] at eq
    exact (split_prices x _ eq).elim
  · rw [x.exact_cost,yp] at eq
    exact (split_prices y _ eq.symm).elim
  rw [x.exact_cost,y.exact_cost] at eq
  exact Nat.eq_of_mul_eq_mul_left lp (by omega)

theorem same (h : Active cost d) (p : cost d=1729*old d) : Link cost d old d := by
  obtain ⟨v,P,inv,low,miss⟩ := h
  exact ⟨v,v,⟨P,inv,low,earlier p low,miss⟩,.inl ⟨fun _ _ _ _ => Iff.rfl,
    fun _ _ _ _ => Iff.rfl⟩⟩

theorem forward (a : Active old b) : ∃! d, Link old b cost d :=
  Row314CriticalTransfer.exists_link a distinct

theorem reverse (a : Active cost d) : ∃! b, Link cost d old b :=
  Row314CriticalTransfer.exists_link a original_distinct

theorem strict (link : Link cost d old b) (m : Moved d) :
    1917*d < 1729*b ∧ 100*d < 91*b := by
  have a := link.flip.active
  have orig : old b ≤ L*b := by
    obtain ⟨_,x|x⟩ := two_original a
    · exact x.trans_le (Nat.le_mul_of_pos_left b lp)
    exact x.le
  have cmp := link.first_cost.trans (ceiling b)
  rw [m.exact_cost] at cmp
  have ne := split_prices a d
  have lt : 1917*(L*d) < 1729*old b := lt_of_le_of_ne cmp (Ne.symm ne)
  have f : L*(1917*d) < L*(1729*b) := by
    rw [mul_left_comm L 1917,mul_left_comm L 1729]
    exact lt.trans_le (Nat.mul_le_mul_left _ orig)
  have g : 1917*d < 1729*b := by
    by_contra! no
    exact (not_le_of_gt f) (Nat.mul_le_mul_left _ no)
  exact ⟨g,by omega⟩

theorem shifted (link : Link cost d old b) :
    (d=b ∧ Active old d ∧ ∀ t, d≠buyer t) ∨
    (Moved d ∧ 1917*d < 1729*b ∧ 100*d < 91*b) := by
  rcases classify link.active with ⟨a,eq⟩|m
  · refine .inl ⟨(same link.active eq).unique link original_distinct,a,?_⟩
    intro t e
    have v:=link.active
    rw [e] at v
    obtain ⟨_,P,inv,low,no⟩ := v
    exact no (ray t P inv low)
  exact .inr ⟨m,strict link m⟩

theorem ray_smaller {t : ℕ} (a : Active old (buyer t)) :
    ∃! d, Link old (buyer t) cost d ∧ Moved d ∧ 1917*d < 1729*buyer t ∧
      100*d < 91*buyer t := by
  obtain ⟨d,h,u⟩ := forward a
  rcases shifted h.flip with ⟨eq,_,never⟩|s
  · exact (never t eq).elim
  exact ⟨d,⟨h,s⟩,fun z g => u z g.1⟩

/-- All the original guard tests are repeated at a predecessor price.
The sparse branch is restricted to a matching smaller request. -/
def Guarded (b : ℕ) :=
  ∃ h j c m, b=parent h ∧ Filtered h j c m

theorem guarded (a : Active old b) : Guarded b := by
  obtain ⟨h,rfl,_⟩ := Row314CriticalHead.guards a
  obtain ⟨j,c,m,p,x⟩ := Row314RequestedHead.from_old a
  exact ⟨h,j,c,m,rfl,Row314FilteredPairs.need (Row314PairedFrontier.keep p x) x⟩

def Needed (d : ℕ) :=
  (Guarded d ∧ ∀ t, d≠buyer t) ∨
  (S d ∧ ¬Fast d ∧ cost d < 1729*old d ∧
    ∃ b, Guarded b ∧ Link cost d old b ∧ 1917*d < 1729*b ∧ 100*d < 91*b)

theorem needed (a : Active cost d) : Needed d := by
  obtain ⟨b,l,_⟩ := reverse a
  rcases shifted l with ⟨_,o,f⟩|⟨m,r⟩
  · exact .inl ⟨guarded o,f⟩
  exact .inr ⟨m.support,m.slow,m.lower,b,guarded l.flip.active,l,r⟩

def Remaining (P : ℕ → Prop) : Prop :=
  ∀ d, Valid d → Needed d → Below cost P d → Q P d

theorem all (inv : Inv P) (solve : Remaining P) :
    ∀ b, Valid b → Q P b := by
  have h (k : ℕ) : ∀ d, Valid d → cost d=k → Q P d := by
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro d v eq
      have low : Below cost P d := fun c p u lt => ih _ (lt.trans_eq eq) c ⟨p,u⟩ rfl
      by_contra miss
      exact miss (solve d v (needed ⟨v,P,inv,low,miss⟩) low)
  exact fun d v => h _ d v rfl

theorem open_steps_iff : (NoNontrivialCycle ∧ NoDivergentOrbit) ↔ Remaining ReachesOne := by
  constructor
  · intro done d v _ _
    have ok := collatz_of_open_steps done.1 done.2
    have p := v.1
    exact iff_of_true (ok _ p) (ok (9*d-1) (by omega))
  intro solve
  have inv := reachesOne_shortcut_invariant
  have gates := all inv solve
  apply Row314FilteredPairs.open_steps_iff.mpr
  intro h _ _
  exact gates (parent h) ⟨by unfold parent; omega,by unfold parent; omega⟩

#print axioms ceiling
#print axioms sparse
#print axioms protected_at
#print axioms replay
#print axioms parent_replay
#print axioms interval
#print axioms ray_price
#print axioms ray
#print axioms sparse_below
#print axioms classify
#print axioms distinct
#print axioms forward
#print axioms reverse
#print axioms strict
#print axioms shifted
#print axioms ray_smaller
#print axioms guarded
#print axioms needed
#print axioms all
#print axioms open_steps_iff
end CollatzConjecture.Row314CommonSparse
