import Collatz.Ledger.PowerOddUnion
import Collatz.Ledger.PowerOddFour

/-!
# Exact first prices at the least indices of the two target classes

For each source, a least equivalent odd index exists. Starting
from ANY route the explicit sequence of finite contractions attains
this same least value after a finite number of links. The threshold
may depend on the input. Two targets need one common finite table.
-/
namespace CollatzConjecture.PowerOddStable
open PowerOddExit (Same)
open PowerOddUnion (stage finite_iff persists)
open PowerOddNormal (normal)
open PowerSixRedirect (Route route)
open PowerOddTargets (Includes At)
open PowerOddRoute (finish)
open PowerOddParents (improve)
open PowerWindowCenter (moved)
open private invariant from Collatz.Community.Ledger.ThreeRow303Closed
set_option maxRecDepth 120000
set_option maxHeartbeats 180000000

variable {R : Route} {H : ℕ → ℕ} {n c s d b v t u a i j p q r w x y z e f : ℕ}

def Least (x : ℕ) := x%2=1 ∧ ∀ y, y%2=1 → Same x y → x≤y

theorem pick (o : x%2=1) : ∃ y, Least y ∧ Same x y := by
  classical
  have a : ∃ y, y%2=1 ∧ Same x y := ⟨x,o,fun _ _ => Iff.rfl⟩
  obtain ⟨d,g⟩:=Nat.find_spec a
  exact ⟨_,⟨d,fun _ b e => Nat.find_min' a ⟨b,fun _ h => (g _ h).trans (e _ h)⟩⟩,g⟩

theorem fixed (l : Least x) (R : Route) : R.Fixed x :=
  ⟨l.1,le_antisymm (R.down l.1)
    (l.2 _ (R.odd l.1) (fun _ i => (R.same i l.1).symm))⟩

theorem distinct (l : Least x) (r : Least y) (m : Same x y) : x=y :=
  le_antisymm (l.2 _ r.1 m) (r.2 _ l.1 (fun _ i => (m _ i).symm))

theorem disjoint (l : Least x) (r : Least y) (d : x≠y) (i j : ℕ) :
    shortcutStep^[i] (6*x+1)≠shortcutStep^[j] (6*y+1) := by
  intro e
  apply d
  apply distinct l r
  intro P h
  have a:=moved h (6*x+1) i
  rw [e] at a
  exact a.trans (moved h _ _).symm

theorem eventual (R : Route) (o : x%2=1) (l : Least y) (m : Same x y) :
    ∃ k, ∀ j≥k, (stage R j).dest x=y := by
  obtain ⟨k,g⟩:=(finite_iff R o l.1).mpr m
  exact ⟨k,fun j b => (persists o l.1 g b).trans (fixed l (stage R j)).2⟩

theorem at_all (o : x%2=1) (l : ∀ k, (stage R k).Fixed x) : Least x := by
  refine ⟨o,?_⟩
  intro y p e
  obtain ⟨k,g⟩:=(finite_iff R o p).mpr e
  rw [(l k).2] at g
  exact g.trans_le ((stage R k).down p)

theorem normal_floor (l : Least x) (p : 0<y)
    (eq : ∀ P, PowerPairTransfer.Inv P → (P (6*x+1) ↔ P y)) (R : Route) :
    x≤R.dest (normal y) :=
  l.2 _ (R.odd (PowerOddNormal.odd p)) (fun _ h =>
    (eq _ h).trans ((PowerOddNormal.same h p).trans (R.same h (PowerOddNormal.odd p)).symm))

theorem test (l : Least x) : PowerOddFour.Pass x ∧
    ∀ G, 1<x → PowerOddTargets.Safe G x := by
  have a:=fixed l (improve route (fun _ => 0) (fun _ _ => 4))
  exact ⟨PowerOddFour.pass a le_rfl,fun G => PowerOddTargets.safe (fixed l (finish G))⟩

theorem same_price (h : PowerPositiveTargets.Required H n c s d b v t u a i j p q r w)
    (m : ¬ReachesOne (6*v+1)) (z : ¬ReachesOne (6*w+1)) (inc : Includes R)
    (k : ℕ) : At (stage R k) b r v ((stage R k).dest t) ((stage R k).dest w) :=
  (PowerOddTargets.exact_both h (PowerOddUnion.includes inc k) m z).1

def Stable (R : Route) (b r v t w e f : ℕ) :=
  ∃ k, ∀ j≥k, (stage R j).dest t=e ∧ (stage R j).dest w=f ∧
    At (stage R j) b r v e f

structure Joint (b r v t w e f : ℕ) : Prop where
  least : Least v ∧ Least e ∧ Least f
  tests : PowerOddFour.Pass v ∧ PowerOddFour.Pass e ∧ PowerOddFour.Pass f
  reached : Same t e ∧ Same w f
  stable : ∀ R, Includes R → Stable R b r v t w e f
  prices : ∀ R, Includes R → ∀ k, At (stage R k) b r v ((stage R k).dest t) ((stage R k).dest w)
  band : 1<v ∧ v≤e ∧ v≤f ∧ 3*e<4*v ∧ f<2*v
  together : v=e ∨ e=f
  separate : v≠f → v<f ∧ ¬Same v f ∧
    ∀ i j : ℕ, shortcutStep^[i] (6*v+1)≠shortcutStep^[j] (6*f+1)

theorem common (h : PowerPositiveTargets.Required H n c s d b v t u a i j p q r w)
    (m : ¬ReachesOne (6*v+1)) (z : ¬ReachesOne (6*w+1)) :
    ∃ e f, Joint b r v t w e f ∧ ¬ReachesOne (6*f+1) := by
  have b':=h.previous.previous.previous.previous
  have ot:=b'.previous.fixed.1
  have ow:=h.targets.fixed.1
  have ov:=b'.previous.ordinary.1.1
  obtain ⟨e,le,me⟩:=pick ot
  obtain ⟨f,lf,mf⟩:=pick ow
  have prices : ∀ R, Includes R → ∀ k, At (stage R k) b r v ((stage R k).dest t)
      ((stage R k).dest w) := fun _ inc k => same_price h m z inc k
  have stable : ∀ R, Includes R → Stable R b r v t w e f := by
    intro R inc
    obtain ⟨k,a⟩:=eventual R ot le me
    obtain ⟨j,c⟩:=eventual R ow lf mf
    refine ⟨max k j,?_⟩
    intro l p
    have w':=a l (by omega)
    have y:=c l (by omega)
    have g:=prices R inc l
    rw [w',y] at g
    exact ⟨w',y,g⟩
  have inc : Includes route := fun _ o => route.stable o
  have lv:=at_all (R:=route) ov (fun k => (prices route inc k).first)
  obtain ⟨k,l⟩:=stable route inc
  have g:=(l k le_rfl).2.2
  have sep : v≠f → v<f ∧ ¬Same v f ∧
      ∀ i j : ℕ, shortcutStep^[i] (6*v+1)≠shortcutStep^[j] (6*f+1) :=
    fun ne => ⟨lt_of_le_of_ne g.band.2.2.1 ne,fun s => ne (distinct lv lf s),
      disjoint lv lf ne⟩
  exact ⟨e,f,⟨⟨lv,le,lf⟩,⟨(test lv).1,(test le).1,(test lf).1⟩,
    ⟨me,mf⟩,stable,prices,g.band,g.together,sep⟩,
    fun a => z ((mf _ invariant).mpr a)⟩

structure Required (H : ℕ → ℕ) (n c s d b v t u a i j p q r w e f : ℕ) : Prop where
  previous : PowerPositiveTargets.Required H n c s d b v t u a i j p q r w
  joint : Joint b r v t w e f

theorem forced (x : ℕ) (pos : 0<x) (no : ¬ReachesOne x) (H : ℕ → ℕ) :
    ∃ n c s d b v t u a i j p q r w e f, Required H n c s d b v t u a i j p q r w e f ∧
      ¬ReachesOne (6*v+1) ∧ ¬ReachesOne (6*f+1) := by
  obtain ⟨n,c,s,d,b,v,t,u,a,i,j,p,q,r,w,h,l,z⟩:=PowerPositiveTargets.forced x pos no H
  obtain ⟨e,f,y,g⟩:=common h l z
  exact ⟨n,c,s,d,b,v,t,u,a,i,j,p,q,r,w,e,f,⟨h,y⟩,l,g⟩

def Solve (H : ℕ → ℕ) := ∀ n c s d b v t u a i j p q r w e f,
    Required H n c s d b v t u a i j p q r w e f →
    ReachesOne (6*v+1) ∨ ReachesOne (6*f+1)

theorem open_steps_iff (H : ℕ → ℕ) : (NoNontrivialCycle ∧ NoDivergentOrbit) ↔ Solve H := by
  constructor
  · intro h _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    exact .inl (collatz_of_open_steps h.1 h.2 _ (by omega))
  intro h
  apply open_steps_of_collatz
  intro x pos
  by_contra no
  obtain ⟨n,c,s,d,b,v,t,u,a,i,j,p,q,r,w,e,f,k,l,z⟩:=forced x pos no H
  exact (h n c s d b v t u a i j p q r w e f k).elim l z

#print axioms pick
#print axioms fixed
#print axioms distinct
#print axioms disjoint
#print axioms eventual
#print axioms at_all
#print axioms normal_floor
#print axioms test
#print axioms same_price
#print axioms common
#print axioms forced
#print axioms open_steps_iff
end CollatzConjecture.PowerOddStable
