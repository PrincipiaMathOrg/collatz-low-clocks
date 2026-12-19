import Collatz.Ledger.PowerHubRank
import Collatz.Ledger.PowerCofactorPaths

/-!
# Close the bounded-cost cofactor paths at one successor price

Use only the two signed centres of PowerCofactorJoins. Every off-centre
caller that follows from all the available doors and its old budget can
be paid. In particular two entire normalized cylinders at k=3 and k=2
are removed. In all statements, the comparisons in Demand are open.
-/
namespace CollatzConjecture.PowerCofactorRank
open PowerCofactorJoins (A B C left right turn)
open PowerCofactorPaths (Door Access Supply Fits Paired)
open PowerBoundaryRank (Plan)
open PowerHubPaths (Target)
open PowerHeightFloor (Back)
open Row314CriticalTransfer (Active Inv Valid)
open Row314CommonRank (Below)
open Row314OwnTwoLift (OwnOne)
open ThreeLowPairRank (Q)
set_option maxHeartbeats 400000
set_option maxRecDepth 54000
set_option exponentiation.threshold 8192

variable {v d t u x y : ℕ} {P : ℕ → Prop}
noncomputable abbrev old := PowerHubRank.rank

theorem target (a : Door d) : Target d := by
  obtain ⟨u,p,c⟩:=a
  obtain ⟨z,rfl⟩:=Nat.exists_eq_succ_of_ne_zero p.ne'
  rcases c with rfl|rfl|rfl
  · let f:=PowerHubPaths.line 7 65 0
    have s : PowerHubPaths.Safe f f := by unfold f; decide +kernel
    have e : ThreeHeightSixGateCertificates.value f z = left (z+1) := by
      unfold f ThreeHeightSixGateCertificates.value PowerHubPaths.line left
      dsimp
      omega
    exact e ▸ (PowerHubPaths.safe_at s z).1
  · let f:=PowerHubPaths.line 3 65 0
    have s : PowerHubPaths.Safe f f := by unfold f; decide +kernel
    have e : ThreeHeightSixGateCertificates.value f z = right (z+1) := by
      unfold f ThreeHeightSixGateCertificates.value PowerHubPaths.line right
      dsimp
      omega
    exact e ▸ (PowerHubPaths.safe_at s z).1
  let f:=PowerHubPaths.line 7 63 2
  have s : PowerHubPaths.Safe f f := by unfold f; decide +kernel
  have e : ThreeHeightSixGateCertificates.value f z = turn (z+1) := by
    unfold f ThreeHeightSixGateCertificates.value PowerHubPaths.line turn
    dsimp
    omega
  exact e ▸ (PowerHubPaths.safe_at s z).1

def Eligible (v : ℕ) := 2^43 ≤ v ∧ ¬Door v

def Cut (v : ℕ) := Eligible v ∧ ∀ P : ℕ → Prop, Row314CriticalTransfer.Inv P →
  Below old P v → Supply v P → Q P v

def Leaf (v d : ℕ) := Eligible v ∧ Access v d

noncomputable def plan : Plan where
  prior := PowerHubRank.stage
  cut := Cut
  leaf := Leaf
  terminal := by
    intro v d a
    have x:=(target a.2.1).1
    refine ⟨fun h => h.1.2 a.2.1,by unfold OwnOne; omega,?_,?_⟩
    · change d%294912=7570
      omega
    have l:=a.1.1
    have bound : 2^45≤4*v := by omega
    exact a.2.2.le.trans ((Nat.mul_le_mul_right v bound).trans (by rw [show 4*v*v=(2*v)^2 by ring]))
  solve := fun _ c _ P i l h => c.2 P i l (fun _ a => h _ ⟨c.1,a⟩)

noncomputable abbrev rank := plan.rank

theorem pay (c : Cut v) (valid : Valid v) (i : Inv P) (l : Below rank P v) :
    Q P v := Plan.pay (S:=plan) c valid i l

theorem paired (ok : Eligible v) (a : Paired v) : Cut v :=
  ⟨ok,fun _ i _ all => PowerCofactorPaths.paired i all a⟩

/-- The two starting values may already be at earlier or later points of
their ordinary trajectories. -/
theorem align (i : Inv P) (all : Supply v P) (p : 0<u) (f : Fits v u x) (g : Fits v u y) :
    P x ↔ P y := (PowerCofactorPaths.fit i all p f).trans (PowerCofactorPaths.fit i all p g).symm

def line (t : ℕ) := 7570+294912*t
def X (t : ℕ) := 506+19683*t
def Y (t : ℕ) := 1516+59049*t

theorem normalized (e : Eligible (line t)) (p : 0<u)
    (f : Fits (line t) u (X t)) (g : Fits (line t) u (Y t)) : Cut (line t) := by
  refine ⟨e,?_⟩
  intro P i _ all
  exact (PowerFiveHundredTwelfthRank.normalize i t).mpr (align i all p f g)

/-- These two congruences lie below the earlier depth cutoff at j=0. -/
def Poles (t : ℕ) := 2^63 ∣ X t+1 ∨ 2^67 ∣ X t+5

theorem residues : Poles t ↔
    t % 2^63=6442724286679688695 ∨ t % 2^67=142843008928441549515 := by
  unfold Poles
  apply or_congr
  · constructor
    · rintro ⟨n,h⟩
      unfold X at h
      have e : t + 2^63*(10882*t+281) =
          6442724286679688695 + 2^63*(5099259996192331979*n) := by
        calc
          _ = 6442724286679688695 + 5099259996192331979*(506+19683*t+1) := by ring
          _ = _ := by rw [h]; ring
      have g:=congrArg (fun z : ℕ => z%2^63) e

      rw [Nat.add_mul_mod_self_left,Nat.add_mul_mod_self_left] at g
      exact g
    intro h
    refine ⟨13749+19683*(t/2^63),?_⟩
    have g := Nat.mod_add_div t (2^63)
    rw [h] at g
    unfold X
    omega
  constructor
  · rintro ⟨n,h⟩
    unfold X at h
    have e : t + 2^67*(12982*t+338) =
        142843008928441549515 + 2^67*(97332980364740090059*n) := by
      calc
        _ = 142843008928441549515 + 97332980364740090059*(506+19683*t+5) := by ring
        _ = _ := by rw [h]; ring
    have g:=congrArg (fun z : ℕ => z%2^67) e

    rw [Nat.add_mul_mod_self_left,Nat.add_mul_mod_self_left] at g
    exact g
  intro h
  refine ⟨19052+19683*(t/2^67),?_⟩
  have g := Nat.mod_add_div t (2^67)
  rw [h] at g
  unfold X
  omega

theorem eligible (a : Poles t) : Eligible (line t) := by
  have r:=residues.mp a
  constructor
  · unfold line
    omega
  intro h
  have x:=(target h).1
  unfold line at x
  omega

theorem minusOne (a : 2^63 ∣ X t+1) : Cut (line t) := by
  have e:=eligible (t:=t) (.inl a)
  obtain ⟨u,b⟩:=a
  have p : 0<u := by unfold X at b; omega
  have room : 2^63*u≤line t := by rw [←b]; unfold line X; omega
  have y : 3*(X t+1)=Y t+5 := by unfold X Y; omega
  apply normalized e p
  · refine ⟨23,0,.inl ⟨⟨0,0,?_⟩,?_⟩⟩
    · change X t = A (2^23*(3^0*u))
      unfold A
      rw [pow_zero,one_mul,←Nat.mul_assoc,←pow_add]
      change X t = 2^63*u-1
      rw [←b,Nat.add_sub_cancel]
    rw [←Nat.mul_assoc,←pow_add]
    exact room
  refine ⟨0,1,.inr (.inl ⟨⟨0,0,?_⟩,?_⟩)⟩
  · change Y t = B (2^0*(3^1*u))
    unfold B
    rw [pow_zero,one_mul,pow_one,Nat.mul_left_comm,←b,y,Nat.add_sub_cancel]
  simpa using room

theorem minusFive (a : 2^67 ∣ X t+5) : Cut (line t) := by
  have e:=eligible (t:=t) (.inr a)
  obtain ⟨u,b⟩:=a
  have p : 0<u := by unfold X at b; omega
  have room : 2^67*u≤line t := by rw [←b]; unfold line X; omega
  have y : 3*(X t+5)=Y t+17 := by unfold X Y; omega
  apply normalized e p
  · refine ⟨4,0,.inr (.inl ⟨⟨0,0,?_⟩,?_⟩)⟩
    · change X t = B (2^4*(3^0*u))
      unfold B
      rw [pow_zero,one_mul,←Nat.mul_assoc,←pow_add]
      change X t = 2^67*u-5
      rw [←b,Nat.add_sub_cancel]
    rw [←Nat.mul_assoc,←pow_add]
    exact room
  refine ⟨0,1,.inr (.inr ⟨⟨0,0,?_⟩,?_⟩)⟩
  · change Y t = C (2^0*(3^1*u))
    unfold C
    rw [pow_zero,one_mul,pow_one,Nat.mul_left_comm,←b,y,Nat.add_sub_cancel]
  simpa using room

theorem poles (a : Poles t) : Cut (line t) := a.elim minusOne minusFive

theorem pay_poles (a : Poles t) (i : Inv P) (l : Below rank P (line t)) :
    Q P (line t) := pay (poles a) (by unfold Valid line; constructor <;> omega) i l

theorem back : Back rank old 45 := by
  intro d a P low
  rcases plan.chosen d with e|⟨v,o,e⟩
  · exact ⟨d,Plan.stay (S:=plan) a e,
      Plan.previous (S:=plan) (v:=d) (by omega) low,by omega⟩
  exact ⟨v,o.1,Plan.previous (S:=plan) (v:=v) e.ge low,o.2.2.2.2.le⟩

theorem top : Back rank PowerOwnerRelease.price 783 :=
  PowerHeightFloor.join back PowerHubRank.top

theorem physical {N : ℕ} (inv : Inv P) (a : Active rank d) (low : Below rank P d)
    (room : 2^4897*N ≤ d) (xp : 0<x) (xb : x≤N) (yp : 0<y) (yb : y≤N) : P x ↔ P y := by
  obtain ⟨v,act,p,h⟩:=top a low
  have enough : 2^4096*(196609*N) ≤ PowerOwnerRelease.price v := by
    apply le_trans _ (PowerDirectBid.band act).1
    apply Nat.le_of_mul_le_mul_left _ (show 0 < (2:ℕ)^783 by decide)
    rw [←Nat.mul_assoc,←Nat.mul_assoc]
    exact (Nat.mul_le_mul_right N (show 2^783*2^4096*196609 ≤ (2:ℕ)^4897 by decide +kernel)).trans
      (room.trans h)
  exact Row314GlobalLinearPrice.compare inv (fun _ => PowerHeightFloor.bound _) (by decide) enough p xp xb yp yb

def Moved (d v : ℕ) := plan.Sponsor d v ∧ PowerHubRank.Demand v ∧ Cut v ∧ Access v d

theorem origin (a : Active rank d) : PowerHubRank.Demand d ∨ ∃! v, Moved d v := by
  rcases Plan.source (S:=plan) a with act|⟨v,s,r⟩
  · exact .inl (PowerHubRank.exact_demand.mp act)
  exact .inr ⟨v,⟨s,PowerHubRank.exact_demand.mp s.1.1,s.1.2.1,s.1.2.2.2⟩,
    fun _ h => r _ h.1⟩

theorem original (a : Active rank d) (o : ¬Door d) (low : Below rank P d) :
    PowerHubRank.Demand d ∧ Below old P d := by
  rcases plan.chosen d with e|⟨_,s,_⟩
  · exact ⟨PowerHubRank.exact_demand.mp (Plan.stay (S:=plan) a e),
      Plan.previous (S:=plan) (v:=d) (by omega) low⟩
  exact (o s.2.2.2.1).elim

theorem remaining (a : Active rank d) : PowerHubRank.Remaining d := by
  rcases origin a with h|⟨v,s,_⟩
  · exact h.1
  obtain ⟨w,t⟩:=PowerHubRank.target (target s.2.2.2.1)
  exact ⟨0,1,w,t,by decide⟩

theorem retain (c : PowerHubRank.Cut d) (ok : Valid d) (i : Inv P) (l : Below rank P d) :
    Q P d := by
  by_contra bad
  obtain ⟨j,k,w,⟨_,p,o,e⟩,a⟩:=remaining ⟨ok,P,i,l,bad⟩
  obtain ⟨j',k',w',⟨_,p',o',e'⟩,b⟩:=c
  obtain ⟨rfl,rfl,_⟩:=PowerSignedDepth.unique p o p' o' (e.symm.trans e')
  exact a.not_ge b

/-- A surviving off-door address has a separator even with the whole
local supply added at once. No assumption about independent labels. -/
theorem obstruction (a : Active rank d) (e : Eligible d) :
    ∃ P : ℕ → Prop, Row314CriticalTransfer.Inv P ∧ Below old P d ∧ Supply d P ∧ ¬Q P d := by
  by_contra none
  apply Plan.outside (S:=plan) a
  refine ⟨e,?_⟩
  intro P i low s
  by_contra bad
  exact none ⟨P,i,low,s,bad⟩

theorem no_poles (a : Active rank (line t)) : ¬Poles t :=
  fun h => Plan.outside (S:=plan) a (poles h)

def Demand (d : ℕ) :=
  PowerHubRank.Remaining d ∧ PowerOrbitTail.Keep d ∧ d%(9*2^87)≠7570 ∧
  (∀ t, d=line t → ¬Poles t) ∧ (Eligible d → ¬Paired d) ∧
  (PowerHubRank.Demand d ∨ ∃! v, Moved d v) ∧ plan.Demand d

theorem exact_demand : Active rank d ↔ Demand d := by
  constructor
  · intro a
    obtain ⟨_,_,_,c,_⟩:=remaining a
    have b:=PowerSignedBoundary.keep c
    exact ⟨remaining a,b.1,b.2,fun _ e => no_poles (e ▸ a),
      fun e x => Plan.outside (S:=plan) a (paired e x),origin a,Plan.exact_demand.mp a⟩
  exact fun h => Plan.exact_demand.mpr h.2.2.2.2.2.2

noncomputable def stage : PowerRayState.Stage where
  level := plan.stage.level
  period := 294912
  residue := 7570
  demand := Demand
  at_residue := fun _ a => (exact_demand.mp a).2.1.1
  exact_demand := fun _ => exact_demand

theorem open_steps_iff : (NoNontrivialCycle ∧ NoDivergentOrbit) ↔
    ∀ d, Demand d → Below rank ReachesOne d → Q ReachesOne d := stage.open_steps_iff

#print axioms target
#print axioms paired
#print axioms normalized
#print axioms residues
#print axioms minusOne
#print axioms minusFive
#print axioms pay_poles
#print axioms back
#print axioms top
#print axioms physical
#print axioms origin
#print axioms original
#print axioms retain
#print axioms obstruction
#print axioms exact_demand
#print axioms open_steps_iff
end CollatzConjecture.PowerCofactorRank
