import Collatz.Community.Ledger.Row314Depth15ReturnCylinders
import Collatz.Community.Ledger.Row314Depth15GeometricGates
import Collatz.Community.Ledger.Row314Depth15DirectCover

set_option maxHeartbeats 50000000

namespace CollatzConjecture.Row314Depth15Residual

open ThreeHeightSixGateCertificates (value)
open ThreeLowPairRank (Q)
open Row314CommonRank (parent Below)
open Row314ResidualBuyerRank (Source Purchased rank)
open Row314Ray40Expanded (caller)
open Row314Ray40ThreeGates (Funded)
open Row314Depth15ExpandingReturns (index)
open Row314Depth15GeometricGates (address no_ray40_caller)

def expCuts : List (ℕ × ℕ) := [(14,762058277331038637664665872848155728337174528),(9894,26307029471956252527666326988893094353806785773568),(416,70152078591883340073776871970381584943484762062848),(2,20109406487242193599378229690266357107445094761293227753472),(5436,988417547660928299796638745735971984545141297707084730538655744),(16558,86774654389985474879265952986422780536198961664270813106274304),(5009,21086241016766470395661626575700735670296347684417807584824655872),(4444,63258723050299411186984879727102207010889043053253422754473967616),(10893,173549308779970949758531905972845561072397923328541626212548608)]

private theorem no_source_of_exp_cut {r : ℕ × ℕ} (mem : r∈expCuts) (z : ℕ) :
    ¬Source (index (r.2*(z+1)-r.1)) := by
  simp only [expCuts,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact Row314Depth15ReturnCylinders.cut1 z
  · exact Row314Depth15ReturnCylinders.cut2 z
  · exact Row314Depth15ReturnCylinders.cut3 z
  · exact Row314Depth15ReturnCylinders.cut4 z
  · exact Row314Depth15ReturnCylinders.cut5 z
  · exact Row314Depth15ReturnCylinders.cut6 z
  · exact Row314Depth15ReturnCylinders.cut7 z
  · exact Row314Depth15ReturnCylinders.cut8 z
  · exact Row314Depth15ReturnCylinders.cut9 z

def Uncovered (v : ℕ) : Prop :=
  (∀ ray∈Row314Depth15DirectCover.rays, v%2^ray.1≠ray.2) ∧
    ∀ r∈expCuts, ∀ z, v≠r.2*(z+1)-r.1

theorem uncovered_of_source {v : ℕ} (source : Source (index v)) : Uncovered v := by
  constructor
  · intro ray mem mod
    exact Row314Depth15DirectCover.no_source_of_mod mem mod source
  · intro ray mem z eq
    apply no_source_of_exp_cut mem z
    rw [←eq]
    exact source

def OnDepth15 (P : ℕ → Prop) : Prop :=
  ∀ t, Source (2^15*t) → ¬Purchased (parent (2^15*t)) →
    (∀ q, parent (2^15*t)=value caller q → ¬Funded q) →
    Below rank P (parent (2^15*t)) → Q P (parent (2^15*t))

def OnUncovered (P : ℕ → Prop) : Prop :=
  ∀ v, Uncovered v → Source (index v) → ¬Purchased (parent (index v)) →
    Below rank P (parent (index v)) → Q P (parent (index v))

private theorem index_address (v : ℕ) :
    (2:ℕ)^15*(13432850137+19591041024*v)=index v := by
  unfold index
  ring

theorem depth15_iff_uncovered {P : ℕ → Prop} : OnDepth15 P ↔ OnUncovered P := by
  constructor
  · intro prior v _ source buy below
    have no_ray : ∀ q, parent (index v)≠value caller q := by
      intro q
      rw [address]
      exact no_ray40_caller v q
    have paid : ∀ q, parent (index v)=value caller q → ¬Funded q :=
      fun q eq => (no_ray q eq).elim
    rw [←index_address v]
    exact prior (13432850137+19591041024*v)
      (by rwa [index_address]) (by rwa [index_address])
      (by rwa [index_address]) (by rwa [index_address])
  · intro remaining t source buy _ below
    obtain ⟨v,rfl⟩ := Row314Depth16BridgeEliminated.source_at_depth15 source
    rw [index_address] at source buy below ⊢
    exact remaining v (uncovered_of_source source) source buy below

#print axioms uncovered_of_source
#print axioms depth15_iff_uncovered
end CollatzConjecture.Row314Depth15Residual
