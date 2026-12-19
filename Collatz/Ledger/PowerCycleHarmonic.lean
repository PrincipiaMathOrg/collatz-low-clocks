import Collatz.Ledger.PowerHarmonicRule
import Collatz.Ledger.PowerCycleSteps

/-!
# A one-way summability criterion on the odd line and its ninefold multiple

Both open steps follow if the failures of a single implication have
finite reciprocal mass on the indices left after the two valuation cuts.
The parameter in the conclusion still refers to x=991+1458t.
No assertion of summability is made here.
-/
namespace CollatzConjecture.PowerCycleHarmonic
open PowerHarmonic (Image Thin thin_iff)
open PowerHarmonicRule (trace directed step)
open PowerPairTransfer (Inv Test orbit)
open PowerPairDirected (verify)
open PowerNineGuard (Low)
open PowerNineLevel (depth)
open PowerHeightNineReverse (unit Up Down)
open PowerBoundarySummable (label stable)
open PowerBoundaryReciprocal (reciprocal)
open PowerBoundaryInject (keep)
open ThreeHeightSixGateCertificates (Form value)
set_option maxHeartbeats 124000000
set_option maxRecDepth 115000
set_option exponentiation.threshold 8192

def miss (P : ℕ → Prop) (t : ℕ) :=
  0<t ∧ t%256≠179 ∧ t%256≠223 ∧ ¬Up P t

def edge (P : ℕ → Prop) (u : ℕ) := ¬(P (1+729*u) ↔ P (2+729*u))
def line (P : ℕ → Prop) (r m : ℕ) (t : ℕ) := edge P (r+m*t)

variable {P : ℕ → Prop} {r m : ℕ}

private theorem start : 0 < (⟨0,1⟩ : Form).slope := by decide

theorem all_up (inv : Inv P) (s : Thin (miss P)) :
    Thin (fun i => ¬Up P i) := by
  have l : verify PowerNineLevel.Left.plan ⟨0,1⟩ PowerNineLevel.Left.table=true :=
    (Bool.and_eq_true_iff.mp PowerNineLevel.Left.checked).1
  have r : verify PowerNineLevel.Right.plan ⟨0,1⟩ PowerNineLevel.Right.table=true :=
    (Bool.and_eq_true_iff.mp PowerNineLevel.Right.checked).1
  have a:=(trace start (directed (by decide) (by decide) start l) s).push
    (f:=PowerNineLevel.Left.input) (by decide)
  have b:=(trace start (directed (by decide) (by decide) start r) s).push
    (f:=PowerNineLevel.Right.input) (by decide)
  have z : Thin (fun i => i=0) := Thin.zero (by intros;omega)
  apply (z.union (s.union (a.union b))).mono
  intro i h
  by_cases p : i=0
  · exact .inl p
  right
  by_cases u : Low depth i
  · have w:=(PowerNineTwo.residue i).mp u
    exact .inl ⟨by omega,w.1,w.2,h⟩
  right
  obtain ⟨j,v,g⟩:=PowerNineLevel.reduce inv u h
  obtain ⟨pos,_,q⟩:=PowerNineLevel.price v
  have w:=(PowerNineTwo.residue j).mp q
  have bad : miss P j := ⟨pos,w.1,w.2,g⟩
  rcases v with ⟨n,e,c,_⟩|⟨n,e,c,_⟩
  · exact .inl ⟨n,e,j,c,bad⟩
  exact .inr ⟨n,e,j,c,bad⟩

theorem all_down (inv : Inv P) (s : Thin (fun i => ¬Up P i)) :
    Thin (fun i => ¬Down P i) := by
  have g:=directed (by decide) (by decide) start PowerHeightNineReverse.checked
  have a:=(trace start g s).push (f:=⟨1,1⟩) (by decide)
  have z : Thin (fun i => i=0) := Thin.zero (by intros;omega)
  apply (z.union a).mono
  rintro (_|n) h
  · exact .inl rfl
  obtain ⟨j,b,g⟩:=PowerHeightNineReverse.failure inv h
  exact .inr ⟨n,by change n+1=1+1*n;omega,j,b.1,g⟩

theorem final_line (inv : Inv P) (s : Thin (miss P)) : Thin (line P 87 128) := by
  have a:=all_up inv s
  apply (a.union (all_down inv a)).mono
  intro t h
  obtain ⟨l,r⟩:=PowerNineTwo.translate inv t
  change P (1+729*(87+128*t)) ↔ P (unit t) at l
  rw [show PowerNineTwo.left t+1=2+729*(87+128*t) by unfold PowerNineTwo.left;omega] at r
  change ¬(P (1+729*(87+128*t)) ↔ P (2+729*(87+128*t))) at h
  rw [l,r] at h
  by_cases u : Up P t
  · exact .inr fun v => h ⟨u,v⟩
  exact .inl u

theorem halves (a : Thin (line P r (2*m))) (b : Thin (line P (r+m) (2*m))) :
    Thin (line P r m) := by
  have l:=a.push (f:=⟨0,2⟩) (by decide)
  have q:=b.push (f:=⟨1,2⟩) (by decide)
  apply (l.union q).mono
  intro i h
  rcases (show i=2*(i/2) ∨ i=1+2*(i/2) by omega) with e|e
  · left
    refine ⟨i/2,by change i=0+2*(i/2);omega,?_⟩
    unfold line at *
    rwa [show r+2*m*(i/2)=r+m*i by
      calc
        _ = r+m*(2*(i/2)) := by ring
        _ = r+m*i := by rw [←e]]
  right
  refine ⟨i/2,e,?_⟩
  unfold line at *
  rwa [show r+m+2*m*(i/2)=r+m*i by
    calc
      _ = r+m*(1+2*(i/2)) := by ring
      _ = r+m*i := by rw [←e]]

theorem third (inv : Inv P) : Thin (line P 3 8) := by
  apply Thin.zero
  intro i _
  have l:=orbit inv (f:=⟨3,8⟩) (k:=3) (by decide) ⟨1,729⟩ i
  have h:=orbit inv (f:=⟨3,8⟩) (k:=3) (by decide) ⟨2,729⟩ i
  change P (1+729*(3+8*i)) ↔ P (821+2187*i) at l
  change P (2+729*(3+8*i)) ↔ P (821+2187*i) at h
  exact fun z => z (l.trans h.symm)

theorem level1 (inv : Inv P) (s : Thin (line P 1 2)) : Thin (line P 2 4) := by
  have a : Thin (fun i => ¬Test PowerCycleSteps.Level1.second P i) :=
    s.mono (fun i h p => h ((PowerCycleSteps.Level1.target inv i).mpr p))
  have b:=step inv (S:=PowerCycleSteps.Level1.plan) (by decide) (by decide)
    (by decide) PowerCycleSteps.Level1.checked a
  exact b.mono (fun i h p => h ((PowerCycleSteps.Level1.source inv i).mp p))

theorem level2 (inv : Inv P) (s : Thin (line P 3 4)) : Thin (line P 1 4) := by
  have a : Thin (fun i => ¬Test PowerCycleSteps.Level2.second P i) :=
    s.mono (fun i h p => h ((PowerCycleSteps.Level2.target inv i).mpr p))
  have b:=step inv (S:=PowerCycleSteps.Level2.plan) (by decide) (by decide)
    (by decide) PowerCycleSteps.Level2.checked a
  exact b.mono (fun i h p => h ((PowerCycleSteps.Level2.source inv i).mp p))

theorem level4 (inv : Inv P) (s : Thin (line P 7 16)) : Thin (line P 15 16) := by
  have a : Thin (fun i => ¬Test PowerCycleSteps.Level4.second P i) :=
    s.mono (fun i h p => h ((PowerCycleSteps.Level4.target inv i).mpr p))
  have b:=step inv (S:=PowerCycleSteps.Level4.plan) (by decide) (by decide)
    (by decide) PowerCycleSteps.Level4.checked a
  exact b.mono (fun i h p => h ((PowerCycleSteps.Level4.source inv i).mp p))

theorem level5 (inv : Inv P) (s : Thin (line P 23 32)) : Thin (line P 7 32) := by
  have a : Thin (fun i => ¬Test PowerCycleSteps.Level5.second P i) :=
    s.mono (fun i h p => h ((PowerCycleSteps.Level5.target inv i).mpr p))
  have b:=step inv (S:=PowerCycleSteps.Level5.plan) (by decide) (by decide)
    (by decide) PowerCycleSteps.Level5.checked a
  exact b.mono (fun i h p => h ((PowerCycleSteps.Level5.source inv i).mp p))

theorem level6 (inv : Inv P) (s : Thin (line P 23 64)) : Thin (line P 55 64) := by
  have a : Thin (fun i => ¬Test PowerCycleSteps.Level6.second P i) :=
    s.mono (fun i h p => h ((PowerCycleSteps.Level6.target inv i).mpr p))
  have b:=step inv (S:=PowerCycleSteps.Level6.plan) (by decide) (by decide)
    (by decide) PowerCycleSteps.Level6.checked a
  exact b.mono (fun i h p => h ((PowerCycleSteps.Level6.source inv i).mp p))

theorem level7 (inv : Inv P) (s : Thin (line P 87 128)) : Thin (line P 23 128) := by
  have a : Thin (fun i => ¬Test PowerCycleSteps.Level7.second P i) :=
    s.mono (fun i h p => h ((PowerCycleSteps.Level7.target inv i).mpr p))
  have b:=step inv (S:=PowerCycleSteps.Level7.plan) (by decide) (by decide)
    (by decide) PowerCycleSteps.Level7.checked a
  exact b.mono (fun i h p => h ((PowerCycleSteps.Level7.source inv i).mp p))

theorem odd (inv : Inv P) (s : Thin (line P 87 128)) : Thin (line P 1 2) := by
  have a:=halves (r:=23) (m:=64) (level7 inv s) s
  have b:=halves (r:=23) (m:=32) a (level6 inv a)
  have c:=halves (r:=7) (m:=16) (level5 inv b) b
  have d:=halves (r:=7) (m:=8) c (level4 inv c)
  have e:=halves (r:=3) (m:=4) (third inv) d
  exact halves (r:=1) (m:=2) (level2 inv e) e

theorem cover (r : Bool) (s : Thin (miss (label r))) : Thin (keep r) := by
  have a:=odd (stable r) (final_line (stable r) s)
  have b:=level1 (stable r) a
  apply ((a.push (f:=⟨1,2⟩) (by decide)).union (b.push (f:=⟨2,4⟩) (by decide))).mono
  rintro u ⟨⟨_,g⟩,v⟩
  have c : edge (label r) u := fun h => g h.mp
  rcases (show u=1+2*(u/2) ∨ u=2+4*(u/4) by omega) with e|e
  · left
    refine ⟨u/2,e,?_⟩
    unfold line
    rwa [←e]
  right
  refine ⟨u/4,e,?_⟩
  unfold line
  rwa [←e]

theorem open_steps_iff (r : Bool) : (NoNontrivialCycle ∧ NoDivergentOrbit) ↔
    Summable (reciprocal (miss (label r))) := by
  rw [←thin_iff]
  constructor
  · intro ok
    apply Thin.zero
    rintro t _ ⟨_,_,_,g⟩
    have a:=PowerHeightNine.all_of_open ok t
    cases r
    · exact g a.mp
    exact g (fun h b => h (a.mpr b))
  exact fun h => (PowerBoundaryInject.open_steps_iff r).mpr (thin_iff.mp (cover r h))

theorem necessary (r : Bool) {n : ℕ} (h : 0<n) (bad : ¬ReachesOne n) :
    ¬Summable (reciprocal (miss (label r))) := by
  intro s
  obtain ⟨a,b⟩:=(open_steps_iff r).mpr s
  exact bad (collatz_of_open_steps a b n h)

#print axioms all_up
#print axioms all_down
#print axioms final_line
#print axioms halves
#print axioms third
#print axioms odd
#print axioms cover
#print axioms open_steps_iff
#print axioms necessary
end CollatzConjecture.PowerCycleHarmonic
