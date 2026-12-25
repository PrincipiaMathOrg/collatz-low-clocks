import Collatz.Community.Ledger.OriginalSharpTowerCofactorChoice
import Collatz.Community.Ledger.OriginalSharedTowerTripleMeeting
import Collatz.Community.Ledger.OriginalSharedTowerSecondRequest

/-! # Two successive ordinary reductions on the same sharp residual pairs

The pair at B is swapped with the pair at C. The pair at C is then
matched in its original order with the still smaller pair at D.
Both comparisons are simultaneous at three displayed clocks, so the
three ordinary meeting questions are equivalent.
-/
namespace CollatzConjecture.OriginalSharpTowerTwoPairDescent

open Function
open OriginalSharpTowerPairDescent (laps)
open OriginalSharedTowerRequestCrossing (Crossing child ray)
open OriginalSharedTowerTripleMeeting (residue)
open OriginalSharedTowerSecondRequest (second Ownership)
open OriginalSharpTowerObservation (Hard)
open OriginalSinglePairReduction (upper Coupled FromOne)
open OriginalParentReturnWords (Meet)
open WidePaidDiophantine (CZRational23)
open TriplingOneFamilySparseRequests (SourceRule RayBounds)
open TriplingMersenneSupport (S paperRequests)
open private node_hard from Collatz.Community.Ledger.OriginalSharpTowerObservation
local notation "T" => shortcutStep
set_option Elab.async false
set_option maxHeartbeats 180000

structure Aligned (B C D k : ℕ) : Prop where
  lower_first : T^[2*k+80] B=T^[2*k+154] (upper C)
  lower_second : T^[2*k+154] (upper C)=T^[2*k+152] (upper D)
  upper_first : T^[2*k+80] (upper B)=T^[2*k+154] C
  upper_second : T^[2*k+154] C=T^[2*k+152] D

theorem Aligned.couplings {B C D k : ℕ} (h : Aligned B C D k) : Coupled B C ∧ Coupled C D :=
  ⟨.inr ⟨⟨2*k+80,2*k+154,h.lower_first⟩,⟨2*k+80,2*k+154,h.upper_first⟩⟩,
   .inl ⟨⟨2*k+154,2*k+152,h.upper_second⟩,⟨2*k+154,2*k+152,h.lower_second⟩⟩⟩

private theorem advance {x y i j l r : ℕ} (d : ℕ) (left : d+i=l) (right : d+j=r)
    (h : T^[i] x=T^[j] y) : T^[l] x=T^[r] y := by
  subst l;subst r
  exact (iterate_add_apply T d i x).trans ((congrArg (T^[d]) h).trans (iterate_add_apply T d j y).symm)

private theorem fork_phase {m w : ℕ} (phase : (3^(laps m)*w)%2^42=residue) : w%4=3 := by
  have q : 3^(laps m)*w ≡ residue [MOD 2^42] := phase
  have gone : 3^(laps m) ≡ 1 [MOD 4] := by
    rw [show laps m=2*(250*m+18) by dsimp only [laps];ring,pow_mul]
    simpa only [one_pow] using (by decide : 3^2 ≡ 1 [MOD 4]).pow (250*m+18)
  have same : 3^(laps m)*w ≡ w [MOD 4] := by simpa only [one_mul] using gone.mul_right w
  exact same.symm.trans (q.of_dvd (by decide : 4∣2^42))

/-- The geometry on every parent with the prescribed normalized cofactor. -/
theorem align {B u t m w : ℕ}
    (ph : OriginalSharedTowerInputs.Physical B) (mass : 8192*B+25=3^50*u)
    (call : TriplingOneFamilySparseRequests.source ray t=OriginalFourthSharedTowerReduction.upperStart 50 u)
    (one : Crossing B (child t)) (addr : OriginalSharpTowerCofactorChoice.Normalized m B w)
    (phase : (3^(laps m)*w)%2^42=residue) : Ownership B t ∧ Aligned B (child t) (second t) (laps m) := by
  have auth:=OriginalSharedTowerSecondRequest.ownership one.sparse mass call
    (OriginalSharedTowerDonorSurvival.physical ph (by decide) mass)
  have cLine:=OriginalSharedTowerRequestCrossing.child_line t
  have dLine:=OriginalSharedTowerSecondRequest.line t
  rw [call] at cLine dLine
  obtain ⟨lower,mid⟩:=OriginalSharedTowerCycleCrossing.centers mass cLine addr
  have last:=(OriginalSharedTowerSecondRequest.centers mass dLine addr).2
  have heads:=OriginalSharedTowerTripleMeeting.positive phase lower mid last
  have tail:=OriginalSharedTowerSecondRequest.negative ph.binary mass dLine addr (fork_phase phase) one.contact
  let k:=laps m
  have first : T^[2*k+154] (child t)=T^[2*k+80] (upper B) :=
    advance (2*k+76) (by ring) (by ring) one.contact
  have next : T^[2*k+154] (child t)=T^[2*k+152] (second t) :=
    advance 40 (by dsimp only [k];ring) (by dsimp only [k];ring) tail
  exact ⟨auth,heads.1,heads.2,first.symm,next⟩

/-- Both strictly decreasing original gates occur at once on arbitrarily
large genuine residual parents with the sharp ordinary incoming delay. -/
theorem cofinal {K : ℕ} (cz : CZRational23) (raw : SourceRule paperRequests) (rows : RayBounds paperRequests K)
    (L : ℕ) : ∃ B>L,∃ t k, Crossing B (child t) ∧ Ownership B t ∧
      3*child t+298=4*second t ∧ Aligned B (child t) (second t) k ∧
      (∀ F≥155670,Hard F B) ∧
      (Meet B (upper B) ↔ Meet (child t) (upper (child t))) ∧
      (Meet (child t) (upper (child t)) ↔ Meet (second t) (upper (second t))) ∧ FromOne B (second t) ∧
      (∀ i ≤ B.log2+1,∀ j ≤ B.log2+1,T^[i] B<T^[j] (upper B)) := by
  obtain ⟨m,_,B,above,u,t,w,node,call,cross,shape,phase⟩:=
    OriginalSharpTowerCofactorChoice.cofinal cz L 42 residue (by decide)
  obtain ⟨own,paths⟩:=align node.fifty.site.physical node.fifty.site.power call cross shape phase
  obtain ⟨a,b⟩:=paths.couplings
  exact ⟨B,above,t,laps m,cross,own,OriginalSharedTowerSecondRequest.child_relation t,paths,
    (fun _ fee=>node_hard node fee raw rows),a.meeting,b.meeting,
    (fun _ inv done=>((a.trans b).agreement inv).mpr done),fun _ i _ j=>node.fifty.site.separated i j⟩

#print axioms align
#print axioms cofinal
end CollatzConjecture.OriginalSharpTowerTwoPairDescent
