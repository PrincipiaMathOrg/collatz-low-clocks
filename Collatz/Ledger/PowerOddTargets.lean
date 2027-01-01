import Collatz.Ledger.PowerOddRoute
import Collatz.Ledger.PowerPositiveTargets

/-!
# Keep both minima while shrinking the odd domain
The unit and positive minima can be attained by different sources.
An extension is allowed to merge their destinations. All smaller
prices at the new destinations still give the exact earlier obligations.
-/
namespace CollatzConjecture.PowerOddTargets
open PowerFirstCover (one)
open PowerSixRedirect (Route route)
open PowerSixPool (fee)
open PowerPositivePool (cost source)
open PowerOddRoute (finish kept retain)
open PowerHeadJoint (Bundle)
open private invariant from Collatz.Community.Ledger.ThreeRow303Closed
set_option maxRecDepth 102000
set_option maxHeartbeats 150000000

variable {G H : ℕ → ℕ} {R : Route} {n c s d b v t u a i j p q r w x y : ℕ}

def Includes (R : Route) :=
  ∀ ⦃x⦄, x%2=1 → R.dest (route.dest x)=R.dest x

theorem prices (inc : Includes R) (h : route.Fixed x) :
    fee R (R.dest x) ≤ fee route x ∧ cost R (R.dest x) ≤ cost route x := by
  obtain ⟨z,o,e,l⟩:=PowerSixPool.issued h
  obtain ⟨z',o',e',l'⟩:=PowerPositivePool.issued h
  exact ⟨PowerSixPool.lowest (R.fixed h.1) ⟨z,o,by rw [←e,inc o],l⟩,
    PowerPositivePool.lowest (R.fixed h.1) ⟨z',o',by rw [←e',inc o'],l'⟩⟩

theorem full (inc : Includes R) (h : R.Fixed x) :
    route.Fixed x ∧ fee R x ≤ fee route x ∧ cost R x ≤ cost route x := by
  have k:=R.down (route.odd h.1)
  rw [inc h.1,h.2] at k
  have l : route.Fixed x:=⟨h.1,le_antisymm (route.down h.1) k⟩
  have y:=prices inc l
  rw [h.2] at y
  exact ⟨l,y⟩

theorem removed (G : ℕ → ℕ) (k : ℕ) :
    route.Fixed (79+384*k) ∧ ¬(finish G).Fixed (79+384*k) := by
  constructor
  · have o : (79+384*k)%2=1 := by omega
    exact ⟨o,(PowerSixRedirect.fixed_iff o).mpr (by unfold PowerSixRedirect.Clear;omega)⟩
  intro y
  have z:=(kept y).2.1
  unfold PowerOddExit.Clear at z
  omega

theorem not_one (o : y%2=1) (m : ¬ReachesOne (6*y+1)) : 1<y := by
  by_contra! k
  exact m (by rw [show 6*y+1=7 by omega];exact PowerOddNormal.seven)

structure At (R : Route) (b r v t w : ℕ) : Prop where
  first : R.Fixed v
  unit : R.Fixed t
  positive : R.Fixed w
  band : 1<v ∧ v≤t ∧ v≤w ∧ 3*t<4*v ∧ w<2*v
  together : v=t ∨ t=w
  unit_value : fee R t=PowerHeadRank.cost b
  positive_value : cost R w=PowerNaturalRank.price r
  unit_paid : ∀ P, PowerPairTransfer.Inv P → PowerSixPool.Lower R P t
  positive_paid : ∀ P, PowerPairTransfer.Inv P → PowerPositivePool.Earlier R P (cost R w)
  change : t≠w → v=t ∧ v<w ∧ fee R t=6*v+1 ∧ fee R t<fee R w ∧ cost R w<cost R t

theorem exact_both (h : PowerPositiveTargets.Required H n c s d b v t u a i j p q r w)
    (inc : Includes R) (l : ¬ReachesOne (6*v+1)) (z : ¬ReachesOne (6*w+1)) :
    At R b r v (R.dest t) (R.dest w) ∧ ¬ReachesOne (6*R.dest w+1) := by
  have k:=h.previous.previous.previous.previous
  have f:=h.previous.firsts
  have g:=h.targets
  have vo:=k.previous.ordinary.1.1
  have uo:=k.previous.previous.pair.primitive.1
  have to':=k.previous.fixed.1
  have wo:=g.fixed.1
  have fv:=R.first invariant one (k.earlier _ invariant) vo l
  have ft:=R.fixed to'
  have fw:=R.fixed wo
  have nt : ¬ReachesOne (6*R.dest t+1) := by
    intro yes
    have eq:=k.previous.carried
    have val:=(PowerSixPool.label invariant k.previous.fixed).mpr ((R.same invariant to').mp yes)
    rw [eq,←k.equal] at val
    exact f.1.differs (iff_of_true val one)
  have nw : ¬ReachesOne (6*R.dest w+1) := fun m => z ((R.same invariant wo).mp m)
  have tv : v≤R.dest t := by
    by_contra! bad
    exact nt (PowerSixFunds.ones invariant one (k.earlier _ invariant) (by have:=ft.1;omega) (by omega))
  have wv : v≤R.dest w := by
    by_contra! bad
    exact nw (PowerSixFunds.ones invariant one (k.earlier _ invariant) (by have:=fw.1;omega) (by omega))
  have uv : fee R (R.dest t)=PowerHeadRank.cost b := by
    have ff:=f.1
    rw [k.equal] at ff
    rw [←k.previous.index,inc uo,k.equal]
    exact PowerSixPool.charge invariant ff uo R
  have pv : cost R (R.dest w)=PowerNaturalRank.price r := by
    rw [←g.dest,inc (PowerPositivePool.source_eq f.2.2).1]
    exact PowerPositivePool.real invariant f.2.1 f.2.2 R
  have up : ∀ P, PowerPairTransfer.Inv P → PowerSixPool.Lower R P (R.dest t) := by
    intro P inv
    rw [PowerSixPool.lower_iff inv,uv]
    exact k.paid P inv
  have pp : ∀ P, PowerPairTransfer.Inv P → PowerPositivePool.Earlier R P (cost R (R.dest w)) := by
    intro P inv
    rw [PowerPositivePool.earlier_iff inv,pv]
    exact h.previous.paid P inv
  have agree : v=R.dest t ∨ R.dest t=R.dest w := by
    rcases g.same with a|a
    · left;rw [←a,fv.2]
    right;rw [a]
  refine ⟨⟨fv,ft,fw,⟨not_one vo l,tv,wv,?_,?_⟩,agree,uv,pv,up,pp,?_⟩,nw⟩
  · have a:=k.previous.previous.pair.band
    have c:=k.previous.order.2.1
    have d:=R.down to'
    omega
  · exact lt_of_le_of_lt (R.down wo) g.band.2
  intro ne
  have m:=g.change (fun e => ne (congrArg R.dest e))
  have eq:=agree.resolve_right ne
  have le : fee R (R.dest t) ≤ fee R (R.dest w) := by
    rw [uv]
    by_contra! bad
    obtain ⟨a,b⟩:=PowerSixPool.unit fw
    exact nw ((PowerSixPool.label invariant fw).mp ((f.1.prior _ a b bad).mpr one))
  have ge : cost R (R.dest w) ≤ cost R (R.dest t) := by
    rw [pv]
    by_contra! bad
    have d:=(PowerPositivePool.bounds ft).1
    have o:=ft.1
    exact nt ((PowerPositivePool.label invariant ft).mp (f.2.1.earlier _ (by omega) bad))
  have val:=m.2.2.2.2.1
  rw [k.previous.carried,←k.equal] at val
  exact ⟨eq,lt_of_le_of_ne wv (fun e => ne (eq.symm.trans e)),uv.trans val,
    lt_of_le_of_ne le (fun e => ne (PowerSixPool.injective ft fw e)),
    lt_of_le_of_ne ge (fun e => ne (PowerPositivePool.injective fw ft e).symm)⟩

def Safe (G : ℕ → ℕ) (x : ℕ) :=
  route.Fixed x ∧ PowerOddExit.Clear x ∧
  ∀ i≤G x, let z:=shortcutStep^[i] (6*x+1)
           x≤PowerOddRoute.view x i ∧ 3*x≤z ∧
             (z%3=1 → 6*x+1≤z) ∧ (z%3=2 → 9*x+1≤2*z)

theorem safe (h : (finish G).Fixed x) (p : 1<x) : Safe G x :=
  ⟨(kept h).1,(kept h).2.1,fun i k => ⟨(kept h).2.2 i k,PowerOddRoute.floor h p i k⟩⟩

structure Required (H G : ℕ → ℕ) (n c s d b v t u a i j p q r w : ℕ) : Prop where
  previous : PowerPositiveTargets.Required H n c s d b v t u a i j p q r w
  here : At (finish G) b r v ((finish G).dest t) ((finish G).dest w)
  pass : Safe G v ∧ Safe G ((finish G).dest t) ∧ Safe G ((finish G).dest w)

theorem forced (x : ℕ) (pos : 0<x) (no : ¬ReachesOne x) (H G : ℕ → ℕ) :
    ∃ n c s d b v t u a i j p q r w, Required H G n c s d b v t u a i j p q r w ∧
      ¬ReachesOne (6*v+1) ∧ ¬ReachesOne (6*(finish G).dest w+1) := by
  obtain ⟨n,c,s,d,b,v,t,u,a,i,j,p,q,r,w,h,l,z⟩:=PowerPositiveTargets.forced x pos no H
  obtain ⟨a',m⟩:=exact_both h (R:=finish G) (fun _ o => retain o G) l z
  obtain ⟨g,e,f,_⟩:=a'.band
  exact ⟨n,c,s,d,b,v,t,u,a,i,j,p,q,r,w,⟨h,a',safe a'.first g,
    safe a'.unit (lt_of_lt_of_le g e),safe a'.positive (lt_of_lt_of_le g f)⟩,l,m⟩

def Solve (H G : ℕ → ℕ) := ∀ n c s d b v t u a i j p q r w,
    Required H G n c s d b v t u a i j p q r w →
    ReachesOne (6*v+1) ∨ ReachesOne (6*(finish G).dest w+1)

theorem open_steps_iff (H G : ℕ → ℕ) : (NoNontrivialCycle ∧ NoDivergentOrbit) ↔ Solve H G := by
  constructor
  · intro h _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    exact .inl (collatz_of_open_steps h.1 h.2 _ (by omega))
  intro h
  apply open_steps_of_collatz
  intro x pos
  by_contra no
  obtain ⟨n,c,s,d,b,v,t,u,a,i,j,p,q,r,w,k,l,z⟩:=forced x pos no H G
  exact (h n c s d b v t u a i j p q r w k).elim l z

#print axioms prices
#print axioms full
#print axioms removed
#print axioms not_one
#print axioms exact_both
#print axioms safe
#print axioms forced
#print axioms open_steps_iff
end CollatzConjecture.PowerOddTargets
