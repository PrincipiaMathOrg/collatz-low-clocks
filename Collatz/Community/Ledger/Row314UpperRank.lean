import Collatz.Community.Ledger.Row314UpperAddress

namespace CollatzConjecture.Row314UpperRank

open Row314CriticalTransfer (Inv Valid Active Distinct)
open Row314CommonRank (Below parent Guard)
open Row314CriticalOriginal (old two_original original_distinct)
open Row314UpperAddress (X AtTop HasTop cost_le address labels identifies)
open Row314UnitSingle (Root)
open Row314OrbitSource (Orbit self invariant)
open Row314OrbitRank (Origin Agree single root_agree)
open Row314JointUnit (unit Source source)
open Row314UnitCore (First minimum)
open Row314RepriceLower (DirectImages)
open Row314MinimumRank (Paid)
open ThreeLowPairRank (Q)
open OneFamilyChainEndToEnd (reachesOne_shortcut_invariant)
set_option maxHeartbeats 49000000
set_option maxRecDepth 50000
set_option exponentiation.threshold 4096

noncomputable def cost (d : ℕ) := min (162*old d) (32*unit d+5)
def Before (P : ℕ → Prop) (k : ℕ) := ∀ d, Valid d → cost d < k → Q P d
def Choice (n d : ℕ) := AtTop d n ∨ ¬HasTop n ∧ single.pick n=some d

variable {P : ℕ → Prop} {b d c k n m : ℕ}

/-- The original order has no hidden prior requirement at this scale. -/
theorem cash (inv : Inv P) (a : Agree P n) (v : Valid d)
    (budget : 81*old d ≤ 16*n+2)
    (avoid : 81*old d=16*n+2 → ¬HasTop n) : Q P d := by
  classical
  by_contra no
  have ex : ∃ i, ∃ x, Valid x ∧ old x=i ∧ ¬Q P x := ⟨old d,d,v,rfl,no⟩
  obtain ⟨x,vx,e,bad⟩ := Nat.find_spec ex
  have low : Below old P x := by
    intro y p u l
    by_contra fail
    exact Nat.find_min ex (l.trans_eq e) ⟨y,⟨p,u⟩,rfl,fail⟩
  have ax : Active old x := ⟨vx,P,inv,low,bad⟩
  have le : old x ≤ old d := e.trans_le (Nat.find_min' ex ⟨d,v,rfl,no⟩)
  have hx := cost_le ax
  have row := (two_original ax).1
  obtain ⟨eq,p,u,lt,w,_⟩ := address row
  have small : X x < n := by
    by_contra! ge
    exact avoid (by omega) ⟨x,row,by omega,by omega⟩
  exact bad ((labels inv row).mpr
    ((a _ p u (lt.trans small)).trans (a _ (p.trans lt) w small).symm))

theorem prior (inv : Inv P) (h : Before P (32*n+4)) : Agree P n := by
  intro z p u lt
  by_contra no
  obtain ⟨m,le,f⟩ := minimum p u no
  have r : Root m := ⟨f.large,f.unit,f.clean inv⟩
  obtain ⟨c,pick⟩ := single.total r
  obtain ⟨e,ac⟩ := Row314OrbitRank.at_root r pick
  have l : cost c < 32*n+4 := by
    apply (min_le_right (162*old c) (32*unit c+5)).trans_lt
    change unit c=m at e
    omega
  have lo : Below unit P c := by
    apply (Row314OrbitRank.below_iff single inv c).mpr
    rw [e]
    exact f.prior
  exact f.differs ((Row314OrbitRank.pinned inv r pick lo).mp (h c ac.1 l))

theorem cut (inv : Inv P) :
    Before P (32*n+4) ↔ Agree P n := by
  refine ⟨prior inv,?_⟩
  intro a c v l
  unfold cost at l
  by_cases e : unit c < n
  · exact Row314OrbitRank.earlier single inv a v e
  exact cash inv a v (by omega) (by intro;omega)

theorem cut_plus (inv : Inv P) (h : ¬HasTop n) :
    Before P (32*n+5) ↔ Agree P n := by
  refine ⟨fun low => prior inv (fun d v l => low d v (by omega)),?_⟩
  intro a c v l
  unfold cost at l
  by_cases e : unit c < n
  · exact Row314OrbitRank.earlier single inv a v e
  exact cash inv a v (by omega) (fun _ => h)

theorem valid (s : Choice n d) : Valid d := by
  rcases s with ⟨row,_⟩|⟨_,p⟩
  · exact ⟨by omega,by omega⟩
  exact (single.right p).1.1

theorem label (r : Root n) (s : Choice n d) (inv : Inv P) (a : Agree P n) :
    Q P d ↔ (P n ↔ P 1) := by
  rcases s with top|⟨_,p⟩
  · exact identifies top inv a
  apply Row314OrbitRank.pinned inv r p
  apply (Row314OrbitRank.below_iff single inv d).mpr
  rw [(Row314OrbitRank.at_root r p).1]
  exact a

theorem price_low (r : Root n) (s : Choice n d) : 32*n+4 ≤ cost d := by
  by_contra! l
  have q := (cut (n:=n) (invariant n)).mpr (root_agree r) d (valid s) l
  exact r.2.2 1 (by decide) (by decide) r.1
    (((label r s (invariant n) (root_agree r)).mp q).mp (self n))

theorem price_top (r : Root n) (s : AtTop d n) : cost d=32*n+4 := by
  apply le_antisymm _ (price_low r (.inl s))
  apply (min_le_left (162*old d) (32*unit d+5)).trans
  rw [s.2.1]
  have := s.2.2
  omega

theorem price_unit (r : Root n) (h : ¬HasTop n) (p : single.pick n=some d) :
    cost d=32*n+5 := by
  have e : unit d=n := (Row314OrbitRank.at_root r p).1
  have s : Choice n d := .inr ⟨h,p⟩
  refine le_antisymm ((min_le_right (162*old d) (32*unit d+5)).trans (by rw [e])) ?_
  by_contra! l
  have q := (cut_plus (invariant n) h).mpr (root_agree r) d (valid s) l
  exact r.2.2 1 (by decide) (by decide) r.1
    (((label r s (invariant n) (root_agree r)).mp q).mp (self n))

theorem amount (r : Root n) (s : Choice n d) : 32*n+4 ≤ cost d ∧ cost d ≤ 32*n+5 := by
  refine ⟨price_low r s,?_⟩
  rcases s with t|⟨h,p⟩
  · rw [price_top r t];omega
  exact (price_unit r h p).le

theorem before_iff : Below cost P d ↔ Before P (cost d) :=
  ⟨fun l c v => l c v.1 v.2,fun a c p u => a c ⟨p,u⟩⟩

theorem criterion (r : Root n) (s : Choice n d) (inv : Inv P) :
    Below cost P d ↔ Agree P n := by
  rw [before_iff]
  rcases s with t|⟨h,p⟩
  · rw [price_top r t]
    exact cut inv
  rw [price_unit r h p]
  exact cut_plus inv h

theorem requirement (r : Root n) (s : Choice n d) (inv : Inv P) :
    (Below cost P d → Q P d) ↔ (Agree P n → (P n ↔ P 1)) :=
  ⟨fun t a => (label r s inv a).mp (t ((criterion r s inv).mpr a)),
   fun t lo => (label r s inv ((criterion r s inv).mp lo)).mpr (t ((criterion r s inv).mp lo))⟩

theorem total (r : Root n) : ∃! d, Choice n d := by
  by_cases h : HasTop n
  · obtain ⟨d,t⟩ := h
    refine ⟨d,.inl t,?_⟩
    rintro c (s|⟨f,_⟩)
    · exact Row314UpperAddress.distinct_top s t
    exact (f ⟨d,t⟩).elim
  obtain ⟨d,p⟩ := single.total r
  refine ⟨d,.inr ⟨h,p⟩,?_⟩
  rintro c (s|⟨_,q⟩)
  · exact (h ⟨c,s⟩).elim
  exact Option.some.inj (q.symm.trans p)

theorem activated (r : Root n) (s : Choice n d) : Active cost d := by
  refine ⟨valid s,Orbit n,invariant n,((criterion r s (invariant n)).mpr (root_agree r)),?_⟩
  intro yes
  exact r.2.2 1 (by decide) (by decide) r.1
    (((label r s (invariant n) (root_agree r)).mp yes).mp (self n))

theorem left (h : Below cost P d) (e : cost d=162*old d) :
    Below old P d := by
  intro x p u lt
  apply h x p u
  rw [e]
  exact (min_le_left (162*old x) (32*unit x+5)).trans_lt (by omega)

theorem right (h : Below cost P d) (e : cost d=32*unit d+5) :
    Below unit P d := by
  intro x p u lt
  apply h x p u
  rw [e]
  exact (min_le_right (162*old x) (32*unit x+5)).trans_lt (by omega)

theorem shape (d : ℕ) : cost d=162*old d ∨ cost d=32*unit d+5 := by
  unfold cost
  omega

theorem first (a : Active cost d) (e : cost d=162*old d) : Active old d := by
  obtain ⟨v,F,inv,lo,no⟩ := a
  exact ⟨v,F,inv,left lo e,no⟩

theorem second (a : Active cost d) (e : cost d=32*unit d+5) : Active unit d := by
  obtain ⟨v,F,inv,lo,no⟩ := a
  exact ⟨v,F,inv,right lo e,no⟩

theorem distinct : Distinct cost := by
  intro d c a b e
  rcases shape d with x|x <;> rcases shape c with y|y
  · exact original_distinct (first a x) (first b y) (by omega)
  · omega
  · omega
  have f : unit d=unit c := by omega
  exact Row314OrbitRank.distinct single (second a x) (second b y) f

theorem failed (inv : Inv P) (v : Valid d) (lo : Below cost P d) (bad : ¬Q P d) :
    ∃ n, First P n ∧ Choice n d := by
  have witness : ∃ z, 0 < z ∧ z%3≠0 ∧ ¬(P z ↔ P 1) := by
    obtain ⟨p,u⟩ := v
    by_cases a : P d ↔ P 1
    · exact ⟨9*d-1,by omega,by omega,fun b => bad (a.trans b.symm)⟩
    exact ⟨d,p,by omega,a⟩
  obtain ⟨z,p,u,w⟩ := witness
  obtain ⟨m,_,f⟩ := minimum p u w
  have r : Root m := ⟨f.large,f.unit,f.clean inv⟩
  obtain ⟨c,s,_⟩ := total r
  have vc := valid s
  have no : ¬Q P c := fun y => f.differs ((label r s inv f.prior).mp y)
  have lc := (criterion r s inv).mpr f.prior
  have eq : cost d=cost c := le_antisymm
    (le_of_not_gt (fun l => no (lo c vc.1 vc.2 l)))
    (le_of_not_gt (fun l => bad (lc d v.1 v.2 l)))
  have same : d=c := distinct ⟨v,P,inv,lo,bad⟩ (activated r s) eq
  exact ⟨m,f,same.symm ▸ s⟩

theorem active_iff : Active cost d ↔ ∃ n, Root n ∧ Choice n d := by
  constructor
  · rintro ⟨v,P,inv,low,no⟩
    obtain ⟨n,f,s⟩ := failed inv v low no
    exact ⟨n,⟨f.large,f.unit,f.clean inv⟩,s⟩
  rintro ⟨_,r,s⟩
  exact activated r s

theorem height_one (row : d%72=10) :
    Active cost d ↔ ∃ n, Root n ∧ AtTop d n := by
  constructor
  · intro a
    obtain ⟨n,r,s⟩ := active_iff.mp a
    rcases s with t|⟨_,p⟩
    · exact ⟨n,r,t⟩
    exact ((Row314OrbitRank.required (Row314OrbitRank.at_root r p).2).1 row).elim
  rintro ⟨_,r,s⟩
  exact activated r (.inl s)

theorem replay (v : Valid d) (row : d%72=10) (inv : Inv P)
    (pay : Below Row314ResidualBuyerRank.rank P d → Q P d)
    (low : Below cost P d) : Q P d := by
  rcases shape d with e|e
  · exact (Row314CriticalHead.step inv _).mpr pay (left low e)
  by_contra bad
  exact (Row314OrbitRank.required ⟨v,P,inv,right low e,bad⟩).1 row

theorem replay_head (h : ℕ) (inv : Inv P)
    (pay : Below Row314ResidualBuyerRank.rank P (parent h) → Q P (parent h)) :
    Below cost P (parent h) → Q P (parent h) :=
  replay ⟨by unfold parent;omega,by unfold parent;omega⟩ (by unfold parent;omega) inv pay

theorem direct (h : DirectImages d) : Paid cost d := by
  have row : d%576=82 := by cases h <;> omega
  apply (Row314MinimumRank.paid_iff (show Valid d from ⟨by omega,by omega⟩)).mpr
  intro a
  obtain ⟨_,r,t⟩ := (height_one (d:=d) (by omega)).mp a
  exact Row314UpperAddress.off_direct t r h

theorem moved (v : Valid d) (row : d%72=10) (chg : old d≠d) : Paid cost d := by
  apply (Row314MinimumRank.paid_iff v).mpr
  intro a
  obtain ⟨_,_,s⟩ := (height_one row).mp a
  exact chg s.2.1

theorem remaining (a : Active cost d) (row : d%72=10) :
    old d=d ∧ ¬DirectImages d ∧ Root (X d) ∧
    ∃ h, Guard h ∧ h%8=7 ∧ Row314CostedPointed.terminal h d := by
  obtain ⟨n,r,s⟩ := (height_one row).mp a
  have eq := (address s.1).1
  have e := s.2.2
  have hit : X d=n := by omega
  exact ⟨s.2.1,Row314UpperAddress.off_direct s r,hit.symm ▸ r,Row314UpperAddress.terminal s r⟩

#print axioms cash
#print axioms cut
#print axioms cut_plus
#print axioms criterion
#print axioms requirement
#print axioms total
#print axioms amount
#print axioms distinct
#print axioms failed
#print axioms active_iff
#print axioms height_one
#print axioms replay_head
#print axioms direct
#print axioms moved
#print axioms remaining
end CollatzConjecture.Row314UpperRank
