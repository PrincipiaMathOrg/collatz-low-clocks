import Collatz.Community.Ledger.OriginalSharedTowerRequestCrossing
import Collatz.Community.Ledger.OriginalSharpTowerObservation
import Collatz.Community.Ledger.OriginalOddTowerSparseGateEntry
import Collatz.Community.Ledger.OriginalSharedTowerGateRemoval

/-! # A short reduction by one earlier sparse pair at the sharp fee boundary -/
namespace CollatzConjecture.OriginalSharpTowerRequestDescent

open Function Filter
open OriginalSharedTowerRequestCrossing (Crossing child ray crossing)
open OriginalSharedTowerInputs (Physical)
open OriginalOddTowerObservationBlock (precision)
open OriginalSharpTowerObservationBlock (Placed origin spec)
open OriginalSharpTowerObservation (Hard Node parent)
open OriginalOddTowerSparseGateEntry (Entry)
open OriginalSinglePairReduction (upper Invariant Q)
open OriginalGateSubstitution (remainingGates)
open TriplingMersenneSupport (S paperRequests)
open TriplingOneFamilySparseRequests (SourceRule RayBounds source)
open OneFamilyChainEndToEnd (V)
open OneFamilyResidual (StepOn)
open TriplingFullHorizonResidual (Residual4)
open WidePaidDiophantine (CZRational23)
open WidePaidEnumeration (count)
open OriginalUpperWindowDensity (Success sites)
open private floor short transfer node_hard from Collatz.Community.Ledger.OriginalSharpTowerObservation
local notation "T" => shortcutStep
set_option Elab.async false
set_option maxHeartbeats 1400000

theorem Placed.cofactor {m B u : ℕ} (p : Placed m B) (mass : 8192*B+25=3^50*u) :
    u%243=218 := by
  have big:=p.scale
  have low:=p.pulse.of_dvd (pow_dvd_pow 3 (show 55≤precision m by dsimp only [precision];omega))
  rw [mass] at low
  have scaled : 3^50*(2^69*u) ≡ 3^50*1048579 [MOD 3^50*243] := by
    rw [show 3^50*(2^69*u)=2^69*(3^50*u) by ring,Nat.mul_comm (3^50) 1048579]
    exact low
  have trim:=Nat.ModEq.mul_left_cancel' (by decide +kernel : 3^50≠0) scaled
  exact Nat.ModEq.cancel_left_of_coprime (by decide +kernel : Nat.Coprime 243 (2^69))
    (trim.trans (by decide +kernel : 1048579 ≡ 2^69*218 [MOD 243]))

/-- At the same site, one earlier original gate supplies a short entry, both
other arms are affordable, and every direct affordable entry has growing delay. -/
structure Funded (m B : ℕ) : Prop where
  witness : ∃ u t, Node m B u ∧ source ray t=OriginalFourthSharedTowerReduction.upperStart 50 u ∧
    Crossing B (child t) ∧ Entry B (child t)

private theorem upgrade : ∀ᶠ m in atTop, ∀ t<count m, Success origin m t → Funded m (parent m t) := by
  filter_upwards [eventually_ge_atTop 200,transfer] with m big old
  intro t ht success
  let B:=parent m t
  obtain ⟨u,node⟩:=old t ht success
  have p : Placed m B := (spec big).points t ht
  have residue:=Placed.cofactor p node.fifty.site.power
  obtain ⟨index,call,route⟩:=crossing p.physical node.fifty.site.power residue
  have bp : 0<B := (by positivity : 0<2^(1000*m)).trans_le p.floor
  have bits : 1000*m≤B.log2 := (Nat.le_log2 bp.ne').mpr p.floor
  change 1000*m≤(parent m t).log2 at bits
  exact ⟨u,index,node,call,route,78,4,by omega,by omega,route.contact⟩

theorem share (cz : CZRational23) :
    Tendsto (fun m=>((sites (fun m t=>Funded m (parent m t)) m).card:ℝ)/(count m:ℝ)) atTop (nhds 1) :=
  OriginalUpperWindowDensity.share cz origin floor short _ upgrade

theorem cofinal {K : ℕ} (cz : CZRational23) (raw : SourceRule paperRequests) (rows : RayBounds paperRequests K)
    (L : ℕ) : ∃ B>L, ∃ C, Crossing B C ∧ Entry B C ∧ (∀ F≥155670, Hard F B) ∧
        (∀ y>0, 155670*y≤B → ¬Entry B y) ∧
        (∀ I : ℕ→Prop, Invariant I → TriplingAgreementBelowWith V I B → Q I B) := by
  obtain ⟨m,_,t,_,above,_,funded⟩:=OriginalUpperWindowDensity.cofinal cz origin floor short _ upgrade L
  obtain ⟨u,i,node,_,route,ent⟩:=funded.witness
  refine ⟨parent m t,above,child i,route,ent,fun _ h=>node_hard node h raw rows,?_,fun I=>route.step (I:=I) node.fifty.site.sparse⟩
  intro y pos price shortHit
  obtain ⟨j,s,scope,delay,hit⟩:=shortHit
  have high:=node.window scope pos price hit
  have count:=shortcutOddCount_le j y
  omega

/-- The fifty-trit class is additional to all previously removable height-51 inputs. -/
def Removed (B : ℕ) : Prop := OriginalSharedTowerGateRemoval.Removed B ∨
  (Physical B ∧ ∃ u, 8192*B+25=3^50*u ∧ u%243=218)

theorem solved (B : ℕ) (remove : Removed B) (I : ℕ→Prop) (inv : Invariant I)
    (below : TriplingAgreementBelowWith V I B) : Q I B := by
  rcases remove with paid|⟨ph,u,mass,ternary⟩
  · exact OriginalSharedTowerGateRemoval.solved B paid I inv below
  · obtain ⟨_,_,w⟩:=crossing ph mass ternary
    exact w.step ph.sparse inv below

/-- The two families can also be deleted from every later list of induction hypotheses. -/
theorem gates_iff : StepOn Residual4 ↔ ∀ I : ℕ→Prop, Invariant I → ∀ B : ℕ, 0<B → S B →
    Residual4 B ∧ ¬Removed B → (∀ C∈remainingGates Removed B,Q I C) → Q I B :=
  OriginalGateSubstitution.reduced_step_iff solved Residual4

#print axioms share
#print axioms cofinal
#print axioms gates_iff
end CollatzConjecture.OriginalSharpTowerRequestDescent
