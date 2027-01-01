import Collatz.Ledger.PowerPairedSkip

/-!
# Crossings using the reverse middle slot

The outer reverse is priced on the actual column. Buying at the
quarter point can be done at either of two earlier prices, or by
one of the direct trit calls. No exit sign is assumed.
-/
namespace CollatzConjecture.PowerPairedBackstep
open PowerPairedThird (Tree inv minfail early)
open PowerPairedLists (Cross Chosen Goal)
open PowerPairedUnit (edge one_mod)
open PowerSixBand (First)
open PowerShortWitness (Missing)
open PowerBoundaryQuartet (halves)
open PowerAdjacentRules (Slot Prior)
open PowerAdjacentWalk (In ok modulus)
open PowerLeftRay (iterate)
set_option maxHeartbeats 6000000
set_option maxRecDepth 64000
variable {d b a x z m w u c e f y j D q s n H K : ℕ} {t : Slot → ℕ}

def Quarter (m z : ℕ) (t : Slot → ℕ) (D : ℕ) :=
  8*D ≤ m ∨ (8*D-1)/9%9=1 ∨ (8*D-1)/9%27=7 ∨
    (Base m D ∧ ((72*D-8)/4<t (.top,false) ∨ (8*D-1)/9<z))

def Room (m z : ℕ) (t : Slot → ℕ) (D : ℕ) :=
  (288*D-8)/4<t (.middle,false) ∧ Quarter m z t D

theorem earlier (r : Slot) : Prior (Tree d b a x z m t w u c e f) r (t r) :=
  fun _ l g h => .walk h (.step (r:=r) l g (.base .seed) .seed)

theorem inner (F : First (Tree d b a x z m t w u c e f) m)
    (s : D%27=8) (l : D≤edge m w) (p : Tree d b a x z m t w u c e f (8*D))
    (k : 8*D<3*w+1) (fee : (18*D-8)/4<t (.middle,false)) (B : Base m D) :
    Tree d b a x z m t w u c e f (8*D/2-1) := by
  have h:=bottom inv F early (D:=D) (by omega) l k B (earlier _) fee
  have a : Tree d b a x z m t w u c e f (2*D) := by
    rw [show 8*D=2*(2*(2*D)) by omega,halves inv,halves inv] at p
    exact p
  rw [show 8*D/2=2*(2*D) by omega]
  exact jump inv early (by omega) (by omega) a h (by omega)

theorem quarter (F : First (Tree d b a x z m t w u c e f) m)
    (s : D%27=8) (l : D≤edge m w) (p : Tree d b a x z m t w u c e f (8*D))
    (k : 512*D<81*w+73) (r : Room m z t D) : Tree d b a x z m t w u c e f (8*D-1) := by
  obtain ⟨fee,B⟩:=r
  let q:=(8*D-1)/9
  have y : 9*q+1=8*D ∧ q%3=1 := by unfold q;omega
  have odd : q%2=1 := by omega
  rcases B with small|g
  · exact F.earlier _ (by omega) (by omega)
  by_cases h : q%9=1 ∨ q%27=7
  · have a:=one_mod inv F early y.2 (by omega)
    rw [show 8*D-1=9*q by omega]
    exact by_trit inv early odd a (by rwa [y.1]) h (by omega)
  have c₀ : Base m D ∧ ((72*D-8)/4<t (.top,false) ∨ q<z) := by
    change q%9=1 ∨ q%27=7 ∨ _ at g
    exact g.resolve_left (by omega) |>.resolve_left (by omega)
  have v:=inner F s l p (by omega) (by omega) c₀.1
  rcases c₀.2 with t₀|z₀
  · exact reverse inv (by omega) (by omega) v (earlier (.top,false))
      (by omega) (by simp only [In,ok,modulus];omega)
  have o:=paid_half inv (X:=8*D) (by omega) (by omega) v
  rw [show 3*(8*D-1)=27*q by omega] at o
  rw [show 8*D-1=9*q by omega]
  exact .walk o (.base (.down odd (by omega) .seed))

theorem pay (F : First (Tree d b a x z m t w u c e f) m)
    (s : D%27=8) (l : D≤edge m w) (p : Tree d b a x z m t w u c e f (32*D))
    (k : 512*D<81*w+73) (r : Room m z t D) : Tree d b a x z m t w u c e f (32*D-1) := by
  rw [show 32*D=2*(2*(8*D)) by omega,halves inv,halves inv] at p
  have h:=quarter F s l p k r
  have g:=jump inv early (by omega) (by omega) p h (by omega)
  have price:=r.1
  apply middle inv (by omega) (by omega) _ (earlier (.middle,false)) (by omega)
  rwa [show 32*D/2=2*(8*D) by omega]

theorem purchase (hi : 1 < m) (out : Goal x z m y t w u c e f n)
    (h : Tree d b a x z m t w u c e f s)
    (p : shortcutStep^[H] s=shortcutStep^[K] (32*D))
    (q : ∃ l r, shortcutStep^[l] n=shortcutStep^[r] (32*D-1))
    (o : D%27=8) (l : D≤edge m w) (k : 512*D<81*w+73) (r : Room m z t D) :
    Cross d b a y x z m t w u c e f := by
  by_contra no
  have a₀:=(iterate inv H s).mp h
  rw [p] at a₀
  have b₀:=pay (minfail hi no) o l ((iterate inv K _).mpr a₀) k r
  obtain ⟨v,i,g⟩:=q
  apply no
  refine ⟨n,out,(iterate inv v n).mpr ?_⟩
  rw [g]
  exact (iterate inv i _).mp b₀

theorem cross (hi : 1 < m) (o : w%2=1) (r : Chosen w u c e f (32*j+23))
    (s : 2*(32*j+23)<3*w) (g : 54*j+40=32*D) (h : Room m z t D) :
    Cross d b a y x z m t w u c e f := by
  by_contra no
  have f₀:=minfail hi no
  have w₀ : Missing (Tree d b a x z m t w u c e f) w :=
    ⟨o,.start (.inl rfl),fun n => no ⟨_,.inr (.inr ⟨w,.inl rfl,rfl⟩),n⟩,.last (.inl rfl)⟩
  have v : Missing (Tree d b a x z m t w u c e f) (32*j+23) :=
    ⟨by omega,.start r,fun n => no ⟨_,.inr (.inr ⟨_,r,rfl⟩),n⟩,.last r⟩
  obtain ⟨p,q⟩:=(CatalanMiddle.gap_iff inv j).mpr v
  have lim:=PowerPairedThird.bound inv f₀ early w₀
  unfold PowerPairedClearance.Bound at lim
  rw [g] at p
  apply q
  rw [show 54*j+39=32*D-1 by omega]
  exact pay f₀ (by omega) (by unfold edge;omega) p (by omega) h

theorem first (hi : 1 < m) (g : w=32*j+23) (v : 54*j+40=32*D) (h : Room m z t D) :
    Cross d b a y x z m t w u c e f :=
  cross hi (by omega) (.inl g.symm) (by omega) v h

#print axioms earlier
#print axioms inner
#print axioms quarter
#print axioms pay
#print axioms purchase
#print axioms cross
#print axioms first
end CollatzConjecture.PowerPairedBackstep
