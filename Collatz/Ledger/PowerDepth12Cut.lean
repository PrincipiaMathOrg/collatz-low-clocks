import Collatz.Ledger.PowerDepth12Narrow
import Collatz.Ledger.PowerDepth12Protocol

/-!
# Twenty-one exact depth-12 cuts without displacement

After the earlier rank changes a demand can be at a different position
from the old source. These exclusions hold independently at both ends.
-/
namespace CollatzConjecture.PowerDepth12Cut
open PowerDepth12Protocol (On narrow wide Full Restriction Remaining)
open Row314CommonRank (parent Below)
open Row314CriticalOriginal (old)
open Row314ResidualBuyerRank (Source rank)
open Row314CriticalTransfer (Active Link Inv)
open Row314CommonSparse (cost)
open PowerOwnerRelease (price)
open PowerReleasedFrontier (Matched)
open PowerThreadPair (Marked)
open Row314TwoFamilyIndependentFootprints (Shield)
open ThreeLowPairRank (Q)
set_option maxRecDepth 64000
set_option maxHeartbeats 62000000
set_option exponentiation.threshold 8192

theorem full : Full narrow := by
  intro r hr
  simp only [narrow,List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact PowerDepth12Narrow.paid0
  · exact PowerDepth12Narrow.paid1
  · exact PowerDepth12Narrow.paid2
  · exact PowerDepth12Narrow.paid3
  · exact PowerDepth12Narrow.paid4
  · exact PowerDepth12Narrow.paid5
  · exact PowerDepth12Narrow.paid6
  · exact PowerDepth12Narrow.paid7
  · exact PowerDepth12Narrow.paid8
  · exact PowerDepth12Narrow.paid9
  · exact PowerDepth12Narrow.paid10
  · exact PowerDepth12Narrow.paid11
  · exact PowerDepth12Narrow.paid12
  · exact PowerDepth12Narrow.paid13
  · exact PowerDepth12Narrow.paid14
  · exact PowerDepth12Narrow.paid15
  · exact PowerDepth12Narrow.paid16
  · exact PowerDepth12Narrow.paid17
  · exact PowerDepth12Narrow.paid18
  · exact PowerDepth12Narrow.paid19
  · exact PowerDepth12Narrow.paid20

variable {b d j h t : ℕ} {P : ℕ → Prop}

theorem paid (hit : On narrow b) : PowerUnmarkedFunding.Paid b :=
  PowerDepth12Protocol.paid full hit

theorem original (hit : On narrow b) (inv : Inv P) : Below old P b → Q P b :=
  PowerUnmarkedFunding.original (paid hit) inv

theorem residual (hit : On narrow b) (inv : Inv P) : Below rank P b → Q P b :=
  PowerUnmarkedFunding.residual (paid hit) inv

theorem sparse (hit : On narrow b) (inv : Inv P) : Below cost P b → Q P b :=
  PowerUnmarkedFunding.sparse (paid hit) inv

theorem released (hit : On narrow b) (inv : Inv P) : Below price P b → Q P b :=
  PowerUnmarkedFunding.released (paid hit) inv

theorem no_match {W : ℕ → ℕ} (hit : On narrow b) : ¬Link W d old b :=
  PowerUnmarkedFunding.no_match (paid hit)

theorem source (src : Source h) : Restriction h := PowerDepth12Protocol.old_guard full src

theorem physical (act : Active price (parent h)) : Restriction h :=
  PowerDepth12Protocol.physical_guard full act

theorem both (rel : Matched j (parent h)) : Restriction j ∧ Restriction h :=
  ⟨source rel.2.1.1,physical rel.1.active⟩

theorem shield_at_source (src : Source (2^12*(2*t+1)))
    (held : Shield (parent (2^12*(2*t+1)))) :
    On wide (parent (2^12*(2*t+1))) := by
  rcases (source src).2 t rfl with m|p
  · exact (PowerDepth12Separation.disjoint t held m).elim
  exact p.2

theorem shield_at_price (act : Active price (parent (2^12*(2*t+1))))
    (held : Shield (parent (2^12*(2*t+1)))) :
    On wide (parent (2^12*(2*t+1))) := by
  rcases (physical act).2 t rfl with m|p
  · exact (PowerDepth12Separation.disjoint t held m).elim
  exact p.2

theorem open_steps_iff : (NoNontrivialCycle ∧ NoDivergentOrbit) ↔ Remaining ReachesOne :=
  PowerDepth12Protocol.reduction full

theorem sparse_iff : (NoNontrivialCycle ∧ NoDivergentOrbit) ↔
    PowerDirectMatch.Remaining (fun h => PowerDepth13Both.Allowed h ∧ Restriction h) :=
  PowerDepth12Protocol.sparse_reduction full

#print axioms full
#print axioms paid
#print axioms original
#print axioms residual
#print axioms sparse
#print axioms released
#print axioms no_match
#print axioms source
#print axioms physical
#print axioms both
#print axioms shield_at_source
#print axioms shield_at_price
#print axioms open_steps_iff
#print axioms sparse_iff
end CollatzConjecture.PowerDepth12Cut
