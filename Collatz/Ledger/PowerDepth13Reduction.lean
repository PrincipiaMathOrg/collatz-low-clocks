import Collatz.Ledger.PowerDepth13Frontier
import Collatz.Ledger.PowerDepth13Payments

/-!
# The depth-13 remainder on both ranks

On the original side the only two possible owner rows retain the
complement of the verified payment sets. On the sparse side the original
input must still have that form. If the match moves, the discount
forces the sparse input to be less than 1/2^358 of the original input.
-/
namespace CollatzConjecture.PowerDepth13Reduction
open PowerDepth13Payments (areaA areaB paidA paidB)
open PowerDepth13Frontier (On Left Off Original)
open Row314ResidualBuyerRank (Source rank)
open Row314CommonRank (parent Below)
open Row314CriticalOriginal (old)
open Row314CommonSparse (cost Moved)
open Row314CriticalOriginal (L)
open Row314CriticalTransfer (Link Inv)
open ThreeLowPairRank (Q)
set_option maxHeartbeats 24000000
set_option maxRecDepth 60000
set_option exponentiation.threshold 8192
variable {h t b d : ℕ} {P : ℕ → Prop}

def Allowed (h : ℕ) := Off areaA areaB h
def Cleared (b : ℕ) := On areaA areaB b

theorem retain (s : Source h) : Allowed h :=
  PowerDepth13Frontier.cut paidA paidB s

theorem exceptions (s : Source (2^13*t)) :
    old (parent (2^13*t))=parent (2^13*t) ∧ Left areaA areaB (parent (2^13*t)) :=
  ⟨PowerDepth13Frontier.at_unit s,PowerDepth13Frontier.narrow paidA paidB s⟩

theorem original_price (hit : Cleared b) (inv : Inv P) : Below old P b → Q P b :=
  PowerDepth13Frontier.paid paidA paidB hit inv

theorem residual (hit : Cleared b) (inv : Inv P) : Below rank P b → Q P b :=
  PowerDepth13Frontier.at_rank paidA paidB hit inv

theorem sparse (hit : Cleared b) (inv : Inv P) : Below cost P b → Q P b :=
  PowerDepth13Frontier.sparse paidA paidB hit inv

theorem no_link (hit : Cleared b) : ¬Link cost d old b :=
  PowerDepth13Frontier.no_link paidA paidB hit

theorem unit_drop (l : Link cost d old b) (u : old b=b) (m : Moved d) :
    1917*(L*d)<1729*b ∧ 2^358*d<b := by
  have p:=l.first_cost.trans (Row314CommonSparse.ceiling b)
  have ne:=Row314CommonSparse.split_prices l.flip.active d
  rw [m.exact_cost,u] at p
  rw [u] at ne
  have strict : 1917*(L*d)<1729*b := lt_of_le_of_ne p (Ne.symm ne)
  refine ⟨strict,?_⟩
  have size : 1729*2^358 ≤ 1917*L := by decide +kernel
  have h := Nat.mul_le_mul_right d size
  rw [Nat.mul_assoc,Nat.mul_assoc] at h
  exact Nat.lt_of_mul_lt_mul_left (h.trans_lt strict)

theorem match_at_depth (l : Link cost d old (parent (2^13*t))) :
    Left areaA areaB (parent (2^13*t)) ∧
    (d=parent (2^13*t) ∨ (Moved d ∧ 1917*(L*d)<1729*parent (2^13*t) ∧
      2^358*d<parent (2^13*t))) := by
  have src := PowerDirectMatch.exact_source.mpr l.flip.active
  obtain ⟨unit,left⟩ := exceptions src
  refine ⟨left,?_⟩
  rcases Row314CommonSparse.shifted l with ⟨eq,_⟩|⟨m,_⟩
  · exact .inl eq
  exact .inr ⟨m,unit_drop l unit m⟩

theorem original_iff : (NoNontrivialCycle ∧ NoDivergentOrbit) ↔
    Original areaA areaB ReachesOne :=
  PowerDepth13Frontier.original paidA paidB

theorem open_steps_iff : (NoNontrivialCycle ∧ NoDivergentOrbit) ↔
    PowerDirectMatch.Remaining Allowed :=
  PowerDepth13Frontier.transfer paidA paidB

#print axioms retain
#print axioms exceptions
#print axioms original_price
#print axioms residual
#print axioms sparse
#print axioms no_link
#print axioms unit_drop
#print axioms match_at_depth
#print axioms original_iff
#print axioms open_steps_iff
end CollatzConjecture.PowerDepth13Reduction
