import Collatz.Community.Ledger.Row314PairedFrontier
import Collatz.Community.Ledger.Row314ComparisonExtension
import Collatz.Community.Ledger.Row314OrbitSource

/-!
Paired colours separate all disjoint positive orbits. Select the
first original price connecting an arbitrary pair, then pass to the
paired obstruction at that exact caller. The least possible block
minimum is precisely the least positive counterexample, if any.
No existence of either is assumed.
-/

namespace CollatzConjecture.Row314PairedSeparation

open Row314CriticalTransfer (Valid Inv Active)
open Row314CriticalOriginal (old original_distinct)
open Row314CommonRank (Below parent)
open Row314ComparisonExtension (Rule Allowed Same Align)
open Row314RequestedHead (Here Colour)
open Row314OrbitSource (Orbit)
open Row314SharperInterval (A)
open ThreeLowPairRank (Q)

set_option maxHeartbeats 12000000
set_option maxRecDepth 40000
set_option exponentiation.threshold 8192

/-- The actual strict lower set at an absolute original price. -/
def edges (t : ℕ) : Rule := fun d z => Valid d ∧ old d<t ∧ z=9*d-1

variable {t b x y n : ℕ} {P : ℕ → Prop}

private theorem permit (inv : Inv P)
    (buy : ∀ d, Valid d → old d<t → Q P d) : Allowed (edges t) P := by
  refine ⟨inv,?_⟩
  rintro d z ⟨v,lt,rfl⟩
  exact buy d v lt

private theorem permitted_below (ok : Allowed (edges t) P) (price : old b=t) : Below old P b :=
  fun d dp du cost => ok.2 d _ ⟨⟨dp,du⟩,cost.trans_eq price,rfl⟩

/-- At the first threshold where an extra layer joins x and y, at
most one comparison at that price can cross components. -/
theorem pivot (apart : ¬Same (edges 0) x y) (join : Same (edges t) x y) :
    ∃ b, old b<t ∧ Active old b ∧ Align (edges (old b)) x y b (9*b-1) := by
  induction t with
  | zero => exact (apart join).elim
  | succ k ih =>
    by_cases early : Same (edges k) x y
    · obtain ⟨b,lt,a,hit⟩ := ih early
      exact ⟨b,lt.trans (Nat.lt_succ_self k),a,hit⟩
    obtain ⟨P,ok,diff⟩ : ∃ P, Allowed (edges k) P ∧ ¬(P x ↔ P y) := by
      by_contra none
      apply early
      intro P ok
      by_contra no
      exact none ⟨P,ok,no⟩
    obtain ⟨b,vb,price,bad⟩ : ∃ b, Valid b ∧ old b=k ∧ ¬Q P b := by
      by_contra none
      apply diff
      apply join P
      apply permit ok.1
      intro d vd fee
      rcases (Nat.lt_succ_iff.mp fee).eq_or_lt with eq | lt
      · by_contra no
        exact none ⟨d,vd,eq,no⟩
      exact ok.2 d _ ⟨vd,lt,rfl⟩
    have active : Active old b := ⟨vb,P,ok.1,permitted_below ok price,bad⟩
    refine ⟨b,lt_of_eq_of_lt price (Nat.lt_succ_self k),active,?_⟩
    rw [price]
    apply Row314ComparisonExtension.align early
    intro R allowed close
    apply join R
    apply permit allowed.1
    intro d vd fee
    rcases (Nat.lt_succ_iff.mp fee).eq_or_lt with eq | lt
    · by_contra no
      have other : Active old d := ⟨vd,R,allowed.1,permitted_below allowed eq,no⟩
      have same : b=d := original_distinct active other (price.trans eq.symm)
      apply no
      rw [← same]
      exact close
    exact allowed.2 d _ ⟨vd,lt,rfl⟩

def Matches (h x y : ℕ) : Prop :=
  Align (edges (old (parent h))) x y (parent h) (9*parent h-1)

/-- One original caller suffices. All joint blocks there separate
x and y, independently of the choice of a side avoiding 1. -/
theorem separate (px : 0<x) (py : 0<y) (dis : ¬Orbit x y) :
    ∃ h, old (parent h) < A*(196609*max x y) ∧
      Matches h x y ∧ (∃ j c m, Here h j c m) ∧
      ∀ j c m, Here h j c m → ¬(Colour h j c m x ↔ Colour h j c m y) := by
  have apart : ¬Same (edges 0) x y := by
    intro eq
    have ok : Allowed (edges 0) (Orbit x) :=
      permit (Row314OrbitSource.invariant x) (fun _ _ lt => (Nat.not_lt_zero _ lt).elim)
    exact dis ((eq _ ok).mp (Row314OrbitSource.self x))
  have join : Same (edges (A*(196609*max x y))) x y := by
    intro P ok
    have upto : ∀ z, 0<z → z ≤ max x y → (P z ↔ P 1) :=
      Row314SharperInterval.interval Row314SharperInterval.old ok.1 le_rfl
        (fun d dp du lt => ok.2 d _ ⟨⟨dp,du⟩,lt,rfl⟩)
    exact (upto x px (le_max_left ..)).trans (upto y py (le_max_right ..)).symm
  obtain ⟨b,lt,a,arms⟩ := pivot apart join
  obtain ⟨h,rfl,_⟩ := Row314CriticalHead.guards a
  obtain ⟨j,c,m,_,first⟩ := Row314RequestedHead.from_old a
  refine ⟨h,lt,arms,⟨j,c,m,first⟩,?_⟩
  intro i d r block eq
  obtain ⟨inv,low,_,_,bad,_⟩ := block.budgets
  have ok : Allowed (edges (old (parent h))) (Colour h i d r) :=
    permit inv (fun z v fee => low z v.1 v.2 fee)
  exact bad ((arms.agree ok).mp eq)

/-- Even when restricted to blocks with m at most the larger input,
the joint colours distinguish precisely the different ordinary orbits. -/
theorem orbit_iff (px : 0<x) (py : 0<y) :
    Orbit x y ↔ ∀ h j c m, Here h j c m → m ≤ max x y →
      (Colour h j c m x ↔ Colour h j c m y) := by
  constructor
  · exact fun hit _ _ _ _ block _ => hit.labels block.budgets.1
  intro all
  by_contra dis
  obtain ⟨h,_,_,⟨j,c,m,block⟩,fail⟩ := separate px py dis
  apply fail j c m block
  by_cases size : m ≤ max x y
  · exact all h j c m block size
  exact iff_of_false
    (fun hx => size ((block.cut.least x px hx).trans (le_max_left ..)))
    (fun hy => size ((block.cut.least y py hy).trans (le_max_right ..)))

private theorem nonreaching {h j c m : ℕ} (block : Here h j c m)
    (hit : Colour h j c m n) : ¬ReachesOne n := by
  intro ok
  obtain ⟨i,eq⟩ := (reachesOne_iff_shortcut n).mp ok
  have stop := (OneFamilyChainEndToEnd.label_iterate block.budgets.1 i n).mp hit
  rw [eq] at stop
  exact Row314JointCut.avoid block.cut stop

/-- Pointwise converse with all the original, requested, and sparse
tests at one block. The witness price here is the original price. -/
theorem away_iff (np : 0<n) :
    ¬ReachesOne n ↔ ∃ h j c m, Here h j c m ∧ Colour h j c m n ∧
      m≤n ∧ old (parent h) < A*(196609*n) ∧ Matches h n 1 := by
  constructor
  · intro away
    have dis : ¬Orbit n 1 := by
      intro orbit
      apply away
      apply (orbit.labels OneFamilyChainEndToEnd.reachesOne_shortcut_invariant).mpr
      exact (reachesOne_iff_shortcut 1).mpr ⟨0,rfl⟩
    obtain ⟨h,lt,arms,⟨j,c,m,block⟩,fail⟩ := separate np Nat.one_pos dis
    have hit : Colour h j c m n := by
      by_contra no
      exact fail j c m block (iff_of_false no (Row314JointCut.avoid block.cut))
    rw [max_eq_left (show 1≤n from np)] at lt
    exact ⟨h,j,c,m,block,hit,block.cut.least n np hit,lt,arms⟩
  · rintro ⟨h,j,c,m,block,hit,_,_⟩
    exact nonreaching block hit

/-- Exact equivalence at each finite cutoff, including the empty one.
The tests on a block still have unbounded quantifiers. -/
theorem prefix_iff (N : ℕ) :
    (∀ n, 0<n → n≤N → ReachesOne n) ↔
    (∀ h j c m, m≤N → ¬Here h j c m) := by
  constructor
  · intro all h j c m le block
    have hit : Colour h j c m m := fun _ _ _ _ => Iff.rfl
    exact nonreaching block hit (all m (by have := block.cut.large; omega) le)
  intro none n np le
  by_contra away
  obtain ⟨h,j,c,m,block,_,lt,_⟩ := (away_iff np).mp away
  exact none h j c m (lt.trans le) block

/-- Re-selecting the comparison for m against 1 can only increase
the original price, even though the new minimum can decrease. -/
theorem reselect {h j c m : ℕ} (block : Here h j c m) :
    ∃ i k d r, Here i k d r ∧ Colour i k d r m ∧ r ≤ m ∧
      old (parent h) ≤ old (parent i) ∧ old (parent i)<A*(196609*m) ∧ Matches i m 1 := by
  have mp : 0 < m := by have := block.cut.large; omega
  have self : Colour h j c m m := fun _ _ _ _ => Iff.rfl
  obtain ⟨i,k,d,r,chosen,hit,sm,cap,arms⟩ :=
    (away_iff mp).mp (nonreaching block self)
  refine ⟨i,k,d,r,chosen,hit,sm,?_,cap,arms⟩
  apply le_of_not_gt
  intro cheap
  obtain ⟨inv,low,_⟩ := block.budgets
  have ok : Allowed (edges (old (parent i))) (Colour h j c m) :=
    permit inv (fun z v fee => low z v.1 v.2 (fee.trans cheap))
  have valid := chosen.old.first
  have paid := low _ valid.1 valid.2 cheap
  unfold Matches at arms
  exact Row314JointCut.avoid block.cut (((arms.agree ok).mpr paid).mp self)

noncomputable def room (h m : ℕ) := A*(196609*m) - old (parent h)

private theorem remaining {a b p q : ℕ} (sm : a≤b) (inc : p<q) (cap : q<b) :
    a-q < b-p := by omega

/-- For an unaligned block, the original price strictly increases.
The remaining budget strictly decreases, even when r=m. -/
theorem descend {h j c m : ℕ} (block : Here h j c m) (unaligned : ¬Matches h m 1) :
    ∃ i k d r, Here i k d r ∧ r ≤ m ∧ old (parent h) < old (parent i) ∧
      room i r < room h m ∧ Matches i m 1 := by
  obtain ⟨i,k,d,r,chosen,_,sm,le,cap,arms⟩ := reselect block
  have inc : old (parent h) < old (parent i) := by
    rcases le.eq_or_lt with eq | lt
    · have same := original_distinct block.old.active chosen.old.active eq
      have hi : h=i := by unfold parent at same; omega
      subst i
      exact (unaligned arms).elim
    exact lt
  exact ⟨i,k,d,r,chosen,sm,inc,
    remaining (Nat.mul_le_mul_left A (Nat.mul_le_mul_left 196609 sm)) inc cap,arms⟩

/-- Every block admits a matched block with no larger minimum and
no lower original price. This uses no assumption on termination. -/
theorem normalize (m : ℕ) : ∀ h j c, Here h j c m →
    ∃ i k d r, Here i k d r ∧ r ≤ m ∧ old (parent h) ≤ old (parent i) ∧ Matches i r 1 := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro h j c block
    obtain ⟨i,k,d,r,chosen,_,sm,le,_,arms⟩ := reselect block
    rcases sm.eq_or_lt with eq | lt
    · subst r
      exact ⟨i,k,d,m,chosen,le_rfl,le,arms⟩
    obtain ⟨a,b,l,s,other,sz,cost,hit⟩ := ih r lt i k d chosen
    exact ⟨a,b,l,s,other,sz.trans lt.le,le.trans cost,hit⟩

/-- Keep only those blocks whose comparison connects their own
minimum to 1 at the original price. Both directions are pointwise
in the cutoff N. -/
theorem matched_iff (N : ℕ) :
    (∀ n, 0<n → n≤N → ReachesOne n) ↔
    (∀ h j c m, m≤N → Here h j c m → ¬Matches h m 1) := by
  rw [prefix_iff]
  constructor
  · exact fun none h j c m le block => (none h j c m le block).elim
  intro none h j c m le block
  obtain ⟨i,k,d,r,chosen,sm,_,arms⟩ := normalize m h j c block
  exact none i k d r (sm.trans le) chosen arms

#print axioms pivot
#print axioms separate
#print axioms orbit_iff
#print axioms away_iff
#print axioms prefix_iff
#print axioms reselect
#print axioms descend
#print axioms normalize
#print axioms matched_iff

end CollatzConjecture.Row314PairedSeparation
