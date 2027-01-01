import Collatz.Community.Ledger.Row314PathRank
import Collatz.Community.Ledger.Row314ClosePair

namespace CollatzConjecture.Row314PathBuyer
open Row314PathLevel (Admits Within time at_time earliest unit_bound)
open Row314PathRank (level rank allowed prior)
open Row314CriticalOriginal (old L lp original_buyer)
open Row314CriticalTransfer (Valid Inv Active Link)
open Row314CommonRank (Below)
open Row314WidePrice (h29 x29 y29 relay29)
open Row314Ray40Price (buyer)
open Row314Ray29Transfer (B)
open Row314Ray40Prior (A D R J)
open Row314Ray40Contacts (X W)
open OneFamilyChainEndToEnd (label_iterate reachesOne_shortcut_invariant)
open ThreeLowPairRank (Q)

set_option maxRecDepth 80000
set_option maxHeartbeats 58000000
set_option exponentiation.threshold 8192

variable {P : ℕ → Prop} {b c d g x y : ℕ}

def Fits (b g : ℕ) : Prop :=
  ∃ x y, 0 < x ∧ 0 < y ∧ g*(time x+2) ≤ 100*b ∧ g*(time y+2) ≤ 100*b ∧
    ∀ P, Row314CriticalTransfer.Inv P → Below old P b → (Q P b ↔ (P x ↔ P y))

theorem contact (p : 0 < y) (h : ∀ P, Row314CriticalTransfer.Inv P → (P x ↔ P y)) : time x ≤ time y :=
  earliest ((h _ (Row314PathLevel.inv _)).mpr (at_time p))

theorem bound (w : Fits b g) (inv : Inv P) (low : Below old P b)
    (less : Below rank P d) (bad : ¬Q P b) : g*(level d+2) ≤ 100*b := by
  obtain ⟨x,y,p,q,l,r,eq⟩ := w
  by_contra! no
  have a : time x < level d := by
    by_contra! ge
    exact (not_le_of_gt no) ((Nat.mul_le_mul_left g (Nat.add_le_add_right ge 2)).trans l)
  have u : time y < level d := by
    by_contra! ge
    exact (not_le_of_gt no) ((Nat.mul_le_mul_left g (Nat.add_le_add_right ge 2)).trans r)
  exact bad ((eq P inv low).mpr ((prior inv less p a).trans (prior inv less q u).symm))

theorem limit (w : Fits b g) (l : Link old b rank d) : g*(level d+2) ≤ 100*b := by
  obtain ⟨_,inv,lo,r,no⟩ := l.separated
  exact bound w inv lo r no

theorem physical (w : Fits b g) (gp : 0 < g) (l : Link old b rank d) : g*d < b := by
  have h := limit w l
  have u := Nat.mul_lt_mul_of_pos_left
    (show 100*d < level d+2 from (allowed l.flip.active).2.trans_lt (by omega)) gp
  rw [mul_left_comm g 100] at u
  omega

open Row314ClosePair (firstD nextD small relay40)

theorem fit29 (t : ℕ) : Fits (B t) 75 := by
  have c := contact (x:=h29 t) (y:=x29 t) (by unfold x29; omega)
    (fun _ inv => (relay29 inv t).2.1)
  have a : Admits (h29 t) := by unfold Admits Valid h29; omega
  have l := Row314PathLevel.right a
  have h := unit_bound (x:=x29 t) (by unfold x29; omega) (by unfold x29; omega)
  have k := unit_bound (x:=y29 t) (by unfold y29; omega) (by unfold y29; omega)
  refine ⟨9*h29 t-1,y29 t,by unfold h29; omega,by unfold y29; omega,?_,?_,?_⟩
  · unfold B h29 x29 at *
    omega
  · unfold B y29 at *
    omega
  intro P inv _
  obtain ⟨f,_,r⟩ := relay29 inv t
  exact iff_congr f r

theorem exact40 (t : ℕ) :
    1024*firstD t+786=buyer t ∧ 2*nextD t=firstD t+1 ∧
    Admits (firstD t) ∧ Admits (nextD t) := by
  unfold Admits Valid firstD nextD buyer
  omega

theorem fit40 (t : ℕ) : Fits (buyer t) 1024 := by
  obtain ⟨p,q,a,b⟩ := exact40 t
  have c := contact (x:=firstD t) (y:=9*nextD t-1) (by unfold nextD; omega)
    (fun _ inv => (relay40 inv t).2.1)
  have e := contact (x:=nextD t) (y:=small t) (by unfold small; omega)
    (fun _ inv => (relay40 inv t).2.2)
  have l := Row314PathLevel.right a
  have r := Row314PathLevel.right b
  have h := unit_bound (x:=small t) (by unfold small; omega) (by unfold small; omega)
  have k := unit_bound (x:=J t) (by unfold J; omega) (by unfold J; omega)
  refine ⟨9*firstD t-1,J t,by unfold firstD; omega,by unfold J; omega,?_,?_,?_⟩
  · unfold buyer firstD nextD small at *
    omega
  · unfold buyer J at *
    omega
  intro P inv low
  obtain ⟨v,w,_,m⟩ := Row314Ray40Prior.contacts inv t
  have f := (relay40 inv t).1
  exact (Row314Ray40Prior.equivalent inv low).trans
    (iff_congr (v.trans f.symm) (w.trans m.symm))

theorem bound29 {t : ℕ} (l : Link old (B t) rank d) :
    75*(level d+2) ≤ 100*B t ∧ 75*d < B t :=
  ⟨limit (fit29 t) l,physical (fit29 t) (by decide) l⟩

theorem bound40 {t : ℕ} (l : Link old (buyer t) rank d) :
    1024*(level d+2) ≤ 100*buyer t ∧ 1024*d < buyer t :=
  ⟨limit (fit40 t) l,physical (fit40 t) (by decide) l⟩

theorem real (v : Admits c) (no : ¬Q ReachesOne c)
    (low : Below rank ReachesOne d) : level d ≤ 100*c := by
  have p := v.1.1
  have u : 0 < 9*c-1 := by omega
  have l := Row314PathLevel.left v
  have r := Row314PathLevel.right v
  have one : time c=0 ∨ time (9*c-1)=0 := by
    by_contra! miss
    exact no (iff_of_false (fun y => miss.1 ((Row314PathRank.reaches_iff p).mp y))
      (fun y => miss.2 ((Row314PathRank.reaches_iff u).mp y)))
  by_contra! gt
  exact no ((prior reachesOne_shortcut_invariant low p (by omega)).trans
    (prior reachesOne_shortcut_invariant low u (by omega)).symm)

/-- If the real label fails at the original caller, the odd donor
tightens the first path comparison further. Its stock price is unused. -/
theorem true40 {t : ℕ} (bad : ¬Q ReachesOne (buyer t))
    (a : Active rank d) (low : Below rank ReachesOne d) :
    d ≤ R t ∧ 1515*d < buyer t := by
  have v : Admits (R t) := by unfold Admits Valid R; omega
  have eq : Q ReachesOne (buyer t) ↔ Q ReachesOne (R t) :=
    Row314Ray40SmallOdd.comparison reachesOne_shortcut_invariant t
  have l := real v (fun u => bad (eq.mpr u)) low
  have h := (allowed a).2
  have c : d ≤ R t := by omega
  exact ⟨c,(Nat.mul_le_mul_left 1515 c).trans_lt (Row314Ray40Prior.gaps t).2.2.2.2.1⟩

#print axioms bound
#print axioms physical
#print axioms fit29
#print axioms exact40
#print axioms fit40
#print axioms bound29
#print axioms bound40
#print axioms true40
end CollatzConjecture.Row314PathBuyer
