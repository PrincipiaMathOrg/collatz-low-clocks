import Collatz.Ledger.PowerBidDisplacement
import Collatz.Ledger.PowerBidPaths

/-!
# Exact accounting at the price of the caller

Every nonconstant chain of matches ends at a concrete H5 request.
The caller which generated it already fits inside the old price of the
first buyer. Both the single-link and true-support readings follow.
-/
namespace CollatzConjecture.PowerBidLedger
open PowerOwnerBids (weight key Request)
open PowerBidDisplacement (Only Edge Path Exchange)
open PowerBidGuards (Safe)
open PowerOwnerRelease (price Eligible)
open PowerBidPaths (Checks Owners)
open Row314CostedPointed (K)
open Row314CriticalOriginal (L)
open Row314CriticalTransfer (Active Link)
open Row314CommonRank (parent)
open PowerDirectForest (Outside)
open PowerThreadPair (Marked)
open ThreeHeightSixGateCertificates (value)
open AffineHelperChain (Chain)
set_option maxRecDepth 65000
set_option maxHeartbeats 65000000
set_option exponentiation.threshold 8192

variable {U : ℕ → Prop} {b d x h m : ℕ} {cs : List Chain}

def Receipt (U : ℕ → Prop) (b d : ℕ) :=
  price b < price d ∧ weight U d < weight U b ∧ d<price d ∧
  (Marked d → Eligible d) ∧
    ∃ h, Request U h d ∧ key U d=K*parent h-1 ∧ K*parent h ≤ price b

theorem even (act : Active price b) : price b%2=0 := by
  obtain ⟨r,eq|eq⟩:=PowerOwnerTariff.class_price PowerOwnerRelease.affordable act
  · change price b=b at eq
    omega
  change price b=L*b at eq
  rw [eq,Nat.mul_mod,show b%2=0 by omega,mul_zero,Nat.zero_mod]

theorem receipt (p : Path price (weight U) b d) : Receipt U b d := by
  have high:=p.rise PowerOwnerRelease.distinct
  have small:=p.fall (PowerOwnerBids.distinct U)
  have down := (PowerOwnerBids.to_key small.le).trans (PowerOwnerBids.ceiling U b)
  have drop:=down.trans_lt high
  have ad := p.endpoints.2
  have less : d<price d := (PowerOwnerBids.address ad).2.trans_lt drop
  refine ⟨high,small,less,?_,?_⟩
  · intro mark
    by_contra no
    have off : ¬PowerOwnerTariff.Changed Eligible d := fun e => no e.1
    unfold price at less
    rw [PowerOwnerTariff.kept off,PowerOwnerTariff.unit mark] at less
    exact less.false
  rcases PowerOwnerBids.cases_at ad with ⟨same,_⟩|⟨h,req,bid,_⟩
  · exact (drop.ne same).elim
  refine ⟨h,req,bid,?_⟩
  have same:=even p.endpoints.1
  have eq : (K*parent h)%2=0 := by
    rw [Nat.mul_mod,show parent h%2=0 by unfold parent;omega,mul_zero,Nat.zero_mod]
  omega

theorem match_cost (l : Link (weight U) d price b) :
    d=b ∨ Receipt U b d := by
  by_cases h : d=b
  · exact .inl h
  exact .inr (receipt (.last ⟨l.flip,Ne.symm h⟩))

def Transfer (U : ℕ → Prop) (b d : ℕ) :=
  Exchange price (weight U) b d ∧ Receipt U b d

theorem forward (U : ℕ → Prop) :
    Only price (weight U) b ↔ ∃! d, Transfer U b d := by
  rw [PowerBidDisplacement.forward PowerOwnerRelease.distinct (PowerOwnerBids.distinct U)]
  constructor
  · rintro ⟨d,p,q⟩
    exact ⟨d,⟨p,receipt p.2.2⟩,fun z r => q z r.1⟩
  rintro ⟨d,p,q⟩
  exact ⟨d,p.1,fun z r => q z ⟨r,receipt r.2.2⟩⟩

theorem backward (U : ℕ → Prop) :
    Only (weight U) price d ↔ ∃! b, Transfer U b d := by
  rw [PowerBidDisplacement.backward PowerOwnerRelease.distinct (PowerOwnerBids.distinct U)]
  constructor
  · rintro ⟨b,p,q⟩
    exact ⟨b,⟨p,receipt p.2.2⟩,fun z r => q z r.1⟩
  rintro ⟨b,p,q⟩
  exact ⟨b,p.1,fun z r => q z ⟨r,receipt r.2.2⟩⟩

def Bound (cs : List Chain) (m b d : ℕ) :=
  ∃ h, Request (Owners cs) h d ∧ key (Owners cs) d=K*parent h-1 ∧
    K*parent h ≤ price b ∧ ∃ c∈cs, ∃ n, m*value c.caller n ≤ parent h ∧
      parent h < 2^30*value c.caller n

theorem bound (ok : Checks m cs) (r : Receipt (Owners cs) b d) : Bound cs m b d := by
  obtain ⟨h,req,eq,limit⟩:=r.2.2.2.2
  obtain ⟨c,mem,e,edge,n,address⟩:=req.1.1
  refine ⟨h,req,eq,limit,c,mem,n,?_⟩
  rw [address]
  exact PowerBidPaths.band (PowerBidPaths.numbered (PowerBidPaths.data ok mem) edge) n

theorem price_of_match (ok : Checks m cs) (l : Link (weight (Owners cs)) d price b) :
    d=b ∨ Bound cs m b d :=
  (match_cost l).imp_right (bound ok)

#print axioms even
#print axioms receipt
#print axioms match_cost
#print axioms forward
#print axioms backward
#print axioms bound
#print axioms price_of_match
end CollatzConjecture.PowerBidLedger
