import Collatz.Community.Ledger.B09JointPrefix
import Collatz.Community.Ledger.B09LiftMoment

namespace CollatzConjecture.B09LiftCover
open Finset Function AdjacentSmoothTransport B09BottomDescent
set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option maxRecDepth 14000


open B09JointPrefix B09LiftMoment B09AffineMoment B09PrefixSurvival

def first (a b d k C : ℕ) : Finset ℕ :=
  range (max 1 k) ∪ (hits (48340+59049*a) (59049*b) C d k ∪ hits (48341+59049*a) (59049*b) C d k)

def joint (a b d k C D E : ℕ) : Finset ℕ :=
  first a b d k C ∪ (hits (16114+19683*a) (19683*b) D d k ∪ hits (199+243*a) (243*b) E d k)

def Bad (A j : ℕ) := ∃ P : ℕ → Prop, (∀ n, P n ↔ P (shortcutStep n)) ∧ Anchor P A j ∧
  ¬Q P (AdjacentSmoothTransport.b9 j)

theorem add {a b d k i C u v : ℕ} (hi : i<2^k) (f : High C (d+k) (u+v*(a+2^d*b*i))) :
    i ∈ hits (u+v*a) (v*b) C d k := by
  apply mem_filter.mpr
  exact ⟨mem_range.mpr hi, by rwa [show u+v*a+2^d*(v*b)*i=u+v*(a+2^d*b*i) by ring]⟩

theorem both {a b d k i C : ℕ} (hi : i<2^k)
    (f : High C (d+k) (48340+59049*(a+2^d*b*i)) ∨ High C (d+k) (48341+59049*(a+2^d*b*i))) :
    i ∈ first a b d k C :=
  mem_union_right _ (mem_union.mpr (f.imp (add hi) (add hi)))

theorem main {A C D E a b d k i : ℕ} (bill : Fees A C D E) (hb : 0<b) (hi : i<2^k)
    (ex : Bad A (a+2^d*b*i)) : i ∈ first a b d k C := by
  by_cases l : i ∈ range (max 1 k)
  · exact mem_union_left _ l
  obtain ⟨P,inv,anchor,bad⟩ := ex
  apply both hi
  by_contra h
  obtain ⟨p,q⟩ := safe inv anchor bill (mature hb l) h
  apply bad
  rw [AdjacentSmoothTransport.nine inv]
  unfold AdjacentSmoothTransport.Near
  rw [←add_assoc,←add_assoc]
  exact p.trans q.symm

theorem allFour {A C D E a b d k i : ℕ} (bill : Fees A C D E) (hb : 0<b) (hi : i<2^k)
    (ex : Exception A (a+2^d*b*i)) : i ∈ joint a b d k C D E := by
  by_cases l : i ∈ range (max 1 k)
  · exact mem_union_left _ (mem_union_left _ l)
  obtain ⟨P,inv,anchor,bad⟩ := ex
  have f : Alarm C D E (d+k) (a+2^d*b*i) := Classical.byContradiction (fun h => bad (four inv anchor bill (mature hb l) h))
  exact mem_union.mpr (f.imp (both hi) (fun z => mem_union.mpr (z.imp (add hi) (add hi))))

theorem bound {a b C d : ℕ} (k : ℕ) (hb : b%2=1) {r s : ℝ}
    (p : 0 ≤ r) (g : (C:ℝ)*3^shortcutOddCount d (48340+59049*a) ≤ r^2*2^d)
    (q : 0 ≤ s) (h : (C:ℝ)*3^shortcutOddCount d (48341+59049*a) ≤ s^2*2^d) :
    ((first a b d k C).card:ℝ) ≤ (1+r+s)*rho^k := by
  have f := B09HighCount.odd_product (by decide : 59049%2=1) hb
  have z := B09HighCount.union (early k)
    (B09HighCount.union (count (k:=k) f p g) (count (k:=k) f q h))
  exact z.trans (le_of_eq (by ring))

#print axioms add
#print axioms both
#print axioms main
#print axioms allFour
#print axioms bound
end CollatzConjecture.B09LiftCover
