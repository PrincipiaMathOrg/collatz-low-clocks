import Collatz.Ledger.PowerSixFiber

/-!
# The two surviving comparisons at fixed indices

Keep the four actual buyers and all previous arithmetic cuts. The two
endpoints requiring payment are now both at fixed indices. In particular
the price witness itself can never be an index 13 modulo 64.
-/
namespace CollatzConjecture.PowerSixRouted
open PowerPairTransfer (Inv)
open PowerSixJoint (Joint)
open PowerSixRedirect (route Clear)
open PowerSixPool (fee charge Lower)
open PowerSixExit (out)
open PowerSixAddress (gate)
open PowerSixOrbit (middle head core)
open PowerSixReturn (high)
open PowerSixTariff (price)
open PowerNineGather (Minimum Gathered outside)
open LinkReachWall (Meets meets_symm meets_trans)
open private invariant from Collatz.Community.Ledger.ThreeRow303Closed
set_option maxRecDepth 85000
set_option maxHeartbeats 130000000
set_option exponentiation.threshold 8192

variable {P : ℕ → Prop} {H : ℕ → ℕ} {n c s d m x v u t : ℕ}

def Ordinary (v : ℕ) :=
  route.Fixed v ∧ v%16≠9 ∧ v%256≠239 ∧
    (head (middle v)%4=1 → v%16=5) ∧
    (v%9=2 → v%54=11 ∧ v < core (high v))

def Tight (v t u : ℕ) :=
  u%96=13 → t=out u ∧ t%162=11 ∧ 8*t < 9*v ∧
    8*t+2=9*gate u ∧ fee route t=6*gate u-1 ∧ fee route t < price t

structure Reduced (P : ℕ → Prop) (H : ℕ → ℕ) (n c s d v t u : ℕ) : Prop where
  previous : Joint P H n c s d v u
  ordinary : Ordinary v
  fixed : route.Fixed t
  index : route.dest u=t
  earlier : Lower route P t
  carried : fee route t=price u
  order : v≤t ∧ t≤u ∧ 3*t < 4*v
  change : v=t ∨ (fee route t < fee route v ∧ fee route t%36=23)
  direct : fee route t=6*t+1 → t%9≠2
  tight : Tight v t u

theorem ordinary (inv : Inv P) (one : P 1) (j : Joint P H n c s d v u)
    (g : ¬P (6*v+1)) : Ordinary v := by
  have l:=j.pair.ordinary
  have o:=j.pair.screened.1
  refine ⟨route.first inv one l o g,PowerSixReturn.nine inv one l g,
    fun q => g (PowerSixReturn.pay_one inv one l q),
    PowerSixReturn.left inv one l g o,?_⟩
  intro h
  have a:=PowerSixReturn.only inv one l g o h
  exact ⟨a,PowerSixReturn.descend inv one l g a⟩

theorem tight (j : Joint P H n c s d v u) (e : route.dest u=t)
    (q : fee route t=price u) : Tight v t u := by
  intro r
  have a:=(j.tagged r).1
  have z:=(j.kept.2 (by omega)).1
  have b:=j.pair.band
  have w:=e.symm.trans (PowerSixFiber.short a z)
  have y:=(PowerSixAddress.tagged r).2.1
  have g:=(PowerSixAddress.tagged r).2.2
  have h:=z.2.2.2.1
  have p:=z.2.2.2.2.2
  exact ⟨w,by omega,by omega,by unfold gate;omega,q.trans y,by rw [q,g,w];exact p⟩

theorem reduce (inv : Inv P) (one : P 1) (j : Joint P H n c s d v u)
    (g : ¬P (6*v+1)) (z : ¬P (6*u+1)) :
    ∃ t, Reduced P H n c s d v t u ∧ ¬P (6*t+1) := by
  have r:=ordinary inv one j g
  have o:=j.pair.primitive.1
  have f:=PowerSixExit.least inv one j.pair.lower z
  have q:=charge inv f o route
  have a:=route.fixed o
  have k:=route.down o
  have b:=j.pair.band
  have y : ¬P (6*route.dest u+1) := fun e => z ((route.same inv o).mp e)
  have h : v ≤ route.dest u := by
    by_contra! w
    exact y (PowerSixFunds.ones inv one j.pair.ordinary (by omega) (by omega))
  have l : Lower route P (route.dest u) :=
    (PowerSixPool.lower_iff inv _ _).mpr (by rw [q];exact f.prior)
  refine ⟨_,⟨j,r,a,rfl,l,q,⟨h,k,by omega⟩,?_,?_,tight j rfl q⟩,y⟩
  · by_cases e : v=route.dest u
    · exact .inl e
    have w : fee route (route.dest u) < fee route v := by
      have d : fee route (route.dest u) ≠ fee route v :=
        fun p => e (PowerSixPool.injective r.1 a p.symm)
      by_contra! p
      have ok:=l v r.1 (lt_of_le_of_ne p (Ne.symm d))
      exact g (ok.mp (PowerSixTriple.source inv one j.pair.ordinary (by have:=r.1.1;omega)))
    have s:=j.pair.change
    right
    exact ⟨w,by omega⟩
  intro e
  rw [← q,e] at f
  exact PowerSixReturn.full inv f

theorem forced (inv : Inv P) (one : P 1) (p : 0 < x) (z : ¬P x) (H : ℕ → ℕ) :
    ∃ n c s d v t u, Reduced P H n c s d v t u ∧ ¬P (6*v+1) ∧ ¬P (6*t+1) := by
  obtain ⟨n,c,s,d,v,u,j,a,b⟩:=PowerSixJoint.forced inv one p z H
  obtain ⟨t,q,w⟩:=reduce inv one j a b
  exact ⟨n,c,s,d,v,t,u,q,a,w⟩

theorem component (a : Minimum m) (H : ℕ → ℕ) :
    ∃ n c s d i j v t u, Gathered m n i j ∧ Reduced (outside m) H n c s d v t u ∧
      Meets m (6*v+1) ∧ Meets m (6*t+1) ∧ Meets (6*v+1) (6*t+1) := by
  obtain ⟨n,c,s,d,i,j,v,u,g,q,l,r,_⟩:=PowerSixJoint.component a H
  have inv : Inv (outside m) := PowerBoundaryBasin.invert (TriplingRankWall.meets_invariant m)
  obtain ⟨t,f,h⟩:=reduce inv (PowerNineGather.inside a).1 q
    (fun e => e l) (fun e => e r)
  have z : Meets m (6*t+1) := not_not.mp h
  exact ⟨n,c,s,d,i,j,v,t,u,g,f,l,z,meets_trans (meets_symm l) z⟩

def Solve (P : ℕ → Prop) (H : ℕ → ℕ) :=
  ∀ n c s d v t u, Reduced P H n c s d v t u → P (6*v+1) ∨ P (6*t+1)

theorem open_steps_iff (H : ℕ → ℕ) : (NoNontrivialCycle ∧ NoDivergentOrbit) ↔
    Solve ReachesOne H := by
  refine ⟨fun a _ _ _ _ _ _ _ _ => .inl (collatz_of_open_steps a.1 a.2 _ (by omega)),?_⟩
  intro h
  apply open_steps_of_collatz
  intro x p
  by_contra z
  obtain ⟨n,c,s,d,v,t,u,j,l,r⟩:=forced invariant ⟨0,rfl⟩ p z H
  exact (h n c s d v t u j).elim l r

#print axioms ordinary
#print axioms tight
#print axioms reduce
#print axioms forced
#print axioms component
#print axioms open_steps_iff
end CollatzConjecture.PowerSixRouted
