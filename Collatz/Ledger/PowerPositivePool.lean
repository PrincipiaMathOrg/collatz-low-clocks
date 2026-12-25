import Collatz.Ledger.PowerNaturalRank

/-!
# Pool the positive prices at the same fixed indices

On an odd x the high offer is 3x. The extra low offer occurs at
5 modulo 18. Both survive passage to a label-preserving destination.
A route respecting the primitive shift improves or retains every
old pooled price, with an exact formula at every upper unit price.
-/
namespace CollatzConjecture.PowerPositivePool
open PowerPairTransfer (Inv)
open PowerSixRedirect (Route route)
open PowerSixOrbit (head core middle early)
open PowerNaturalRank (price Interval)
open PowerSixBand (First first)
open PowerSixPool (fee)
open PowerFirstCover (one)
open private invariant from Collatz.Community.Ledger.ThreeRow303Closed
set_option maxRecDepth 81000
set_option maxHeartbeats 129000000

variable {P : ℕ → Prop} {R : Route} {b x y u v t z k m : ℕ}

def High (x : ℕ) := x%8=5 ∧ head (middle x)%4=1
instance (x : ℕ) : Decidable (High x) := by unfold High;infer_instance

def raw (x : ℕ) :=
  if High x then 3*x else if x%18=5 then (16*x+1)/3 else 6*x+1

theorem band (x : ℕ) : 3*x≤raw x ∧ raw x≤6*x+1 := by
  unfold raw;split_ifs <;> omega

theorem distinct (o : x%2=1) (d : y%2=1) (h : raw x=raw y) : x=y := by
  unfold raw High at h
  split_ifs at h <;> omega

theorem same (inv : Inv P) (o : x%2=1) : P (raw x) ↔ P (6*x+1) := by
  unfold raw
  split
  · rename_i h
    exact PowerSixOrbit.right inv o h.2
  split
  · rename_i h
    exact PowerSixReturn.return_three inv (by omega)
  exact Iff.rfl

def source (b : ℕ) := if head b%4=1 then (b-1)/3 else (4*b-1)/3

theorem source_eq (h : b%6=4) : (source b)%2=1 ∧ raw (source b)=price b := by
  have o:=PowerSixOrbit.odd (a:=b) (by omega)
  by_cases e : head b%4=1
  · have g : ¬High ((b-1)/3) := by
      intro z
      have w : head b=3*head (middle ((b-1)/3)) := by
        rw [head,dite_eq_left (by omega),show b/2=middle ((b-1)/3) by unfold middle;omega]
      have:=z.2
      omega
    rw [source,ite_eq_left e,raw,ite_eq_right g,price,ite_eq_left e]
    split_ifs <;> omega
  have g : High ((4*b-1)/3) := by
    refine ⟨by omega,?_⟩
    rw [show middle ((4*b-1)/3)=2*b by unfold middle;omega,
      head,dite_eq_left (by omega),show 2*b/2=b by omega]
    omega
  rw [source,ite_eq_right e,raw,ite_eq_left g,price,ite_eq_right e]
  omega

def Offer (R : Route) (t m : ℕ) := ∃ x, x%2=1 ∧ R.dest x=t ∧ raw x=m

theorem exists_offer (a : R.Fixed t) : ∃ m, Offer R t m :=
  ⟨_,t,a.1,a.2,rfl⟩

noncomputable def cost (R : Route) (t : ℕ) : ℕ := by
  classical
  exact if a : R.Fixed t then Nat.find (exists_offer a) else 0

theorem issued (a : R.Fixed t) : Offer R t (cost R t) := by
  classical
  rw [cost,dite_eq_left a]
  exact Nat.find_spec (exists_offer a)

theorem lowest (a : R.Fixed t) (h : Offer R t m) : cost R t ≤ m := by
  classical
  rw [cost,dite_eq_left a]
  exact Nat.find_min' (exists_offer a) h

theorem push (R : Route) (o : x%2=1) : cost R (R.dest x) ≤ raw x :=
  lowest (R.fixed o) ⟨x,o,rfl,rfl⟩

theorem bounds (a : R.Fixed t) : 3*t ≤ cost R t ∧ cost R t ≤ 6*t+1 := by
  have g:=push R a.1
  rw [a.2] at g
  obtain ⟨x,o,e,w⟩:=issued a
  have d:=R.down o
  have f:=band x
  exact ⟨by omega,g.trans (band t).2⟩

theorem bounded (a : R.Fixed t) :
    ∃ x, x%2=1 ∧ t≤x ∧ x<2*t ∧ R.dest x=t ∧ raw x=cost R t := by
  obtain ⟨x,o,e,w⟩:=issued a
  have d:=R.down o
  have f:=band x
  have g:=(bounds a).2
  exact ⟨x,o,by omega,by omega,e,w⟩

theorem injective (a : R.Fixed u) (d : R.Fixed v) (e : cost R u=cost R v) :
    u=v := by
  obtain ⟨x,o,w,h⟩:=issued a
  obtain ⟨y,p,q,k⟩:=issued d
  have l:=distinct o p (h.trans (e.trans k.symm))
  rw [←w,←q,l]

theorem label (inv : Inv P) (a : R.Fixed t) : P (cost R t) ↔ P (6*t+1) := by
  obtain ⟨x,o,e,w⟩:=issued a
  rw [←w,←e]
  exact (same inv o).trans (R.same inv o).symm

theorem real (inv : Inv P) (f : First P (price b)) (r : b%6=4) (R : Route) :
    cost R (R.dest (source b))=price b := by
  obtain ⟨o,p⟩:=source_eq r
  have a:=R.fixed o
  have l:=(push R o).trans_eq p
  apply le_antisymm l
  by_contra! y
  have e:=(label inv a).trans ((R.same inv o).trans (same inv o).symm)
  rw [p] at e
  have h:=(bounds a).1
  have j:=a.1
  exact f.missing (e.mp (f.earlier _ (by omega) y))

theorem exact_cost (inv : Inv P) (f : First P m) (R : Route) :
    ∃! t, R.Fixed t ∧ cost R t=m := by
  obtain ⟨b,⟨r,e⟩,_⟩:=PowerNaturalRank.location inv f
  subst m
  have a:=R.fixed (source_eq r).1
  have y:=real inv f r R
  exact ⟨_,⟨a,y⟩,fun _ w => injective w.1 a (w.2.trans y.symm)⟩

def Earlier (R : Route) (P : ℕ → Prop) (k : ℕ) :=
  ∀ t, R.Fixed t → cost R t < k → (P t ↔ P (6*t+1))

theorem earlier_iff (inv : Inv P) (R : Route) (k : ℕ) :
    Earlier R P k ↔ Interval P k := by
  constructor
  · intro l x p g
    by_contra z
    let A:=fun y => (P y ↔ P 1)
    have i : PowerPairTransfer.Inv A := fun y => iff_congr (inv y) Iff.rfl
    obtain ⟨m,t,f⟩:=first (P:=A) Iff.rfl p z
    obtain ⟨y,⟨a,e⟩,_⟩:=exact_cost i f R
    subst m
    have s:=(bounds a).1
    have d:=a.1
    have h : P y ↔ P 1 := f.earlier y (by omega) (by omega)
    exact f.missing (((label inv a).trans (l y a (by omega)).symm).trans h)
  intro w t a s
  have d:=a.1
  have h:=(bounds a).1
  exact (w t (by omega) (by omega)).trans
    ((w _ (by omega) s).symm.trans (label inv a))

def Respects (R : Route) := ∀ x, R.dest (core x)=R.dest x

theorem respects : Respects route := by
  intro x
  induction x using Nat.strong_induction_on with
  | _ x ih =>
    change PowerSixRedirect.dest (core x)=PowerSixRedirect.dest x
    rw [core]
    split
    · rename_i h
      have r : PowerSixRedirect.step x=16*(x/18)+15 := by
        rw [PowerSixRedirect.step,ite_eq_left h]
      exact (ih _ (by omega)).trans ((congrArg PowerSixRedirect.dest r.symm).trans
        (PowerSixRedirect.one_step x))
    exact rfl

theorem to_high (s : Respects R) (h : High x) :
    fee R (R.dest x) ≤ early x := by
  have o:=PowerSixOrbit.base (u:=x) (by have:=h.1;omega)
  rw [←s x]
  exact (PowerSixPool.push R o.1.1).trans (PowerSixTariff.discount h.1 h.2)

theorem lower (a : R.Fixed t) (s : Respects R) : 2*fee R t ≤ 3*cost R t+1 := by
  obtain ⟨x,o,w,h⟩:=issued a
  rw [←h,←w]
  have g:=(PowerSixPool.push R o).trans (PowerSixTariff.ceiling _)
  unfold raw
  split
  · rename_i y
    have d:=to_high s y
    unfold early at d
    omega
  split <;> omega

theorem improves (a : R.Fixed t) (s : Respects R) :
    cost R t ≤ fee R t ∧ (fee R t%36=23 → 3*cost R t+1=2*fee R t) := by
  have l:=lower a s
  obtain ⟨x,o,w,h⟩:=PowerSixPool.issued a
  have z:=PowerSixTariff.issued x
  rw [h] at z
  rcases z with e|⟨q,y,g⟩
  · have v:=(push R o).trans (band x).2
    rw [w] at v
    exact ⟨by omega,fun _ => by omega⟩
  obtain ⟨d,f⟩:=PowerSixTariff.decode q
  have k:=push R (x:=PowerSixTariff.index (fee R t)) (by omega)
  rw [←s _,g,w,raw,ite_eq_left (show High _ from ⟨d,y⟩)] at k
  unfold early at f
  exact ⟨by omega,fun _ => by omega⟩

theorem strict_upper (a : R.Fixed t) (s : Respects R) (q : fee R t%36=23) :
    cost R t < fee R t := by
  have e:=(improves a s).2 q
  omega

theorem special (a : R.Fixed t) (h : t%18=5) :
    3*cost R t ≤ 16*t+1 ∧ cost R t < 6*t+1 := by
  have w:=push R a.1
  rw [a.2,raw] at w
  split_ifs at w <;> omega

theorem common (j : ℕ) :
    cost route (PowerSixFiber.low j)=3495+4608*j ∧
    cost route (PowerSixFiber.low j) < fee route (PowerSixFiber.low j) := by
  have e:=(PowerSixFiber.strict j).2.2.2.1
  have h:=(improves (PowerSixFiber.landed j) respects).2 (by omega)
  omega

#print axioms band
#print axioms distinct
#print axioms same
#print axioms source_eq
#print axioms exists_offer
#print axioms issued
#print axioms lowest
#print axioms push
#print axioms bounds
#print axioms bounded
#print axioms injective
#print axioms label
#print axioms real
#print axioms exact_cost
#print axioms earlier_iff
#print axioms respects
#print axioms to_high
#print axioms lower
#print axioms improves
#print axioms strict_upper
#print axioms special
#print axioms common
end CollatzConjecture.PowerPositivePool
