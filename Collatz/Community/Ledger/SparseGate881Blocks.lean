import Collatz.Community.Ledger.SparseGate881Paid
import Collatz.Community.Ledger.SparseReverseClock
namespace CollatzConjecture.SparseGate881Blocks
open SparseGate881 SparseGate881Paid SparseReverseBlocks
open SparseReverseObstruction (blocked)
open SparseReversePaid (Paid)
open Row314ReverseTernary (PairSmall)
open SparseReverseClock (Mixed)
open TriplingMersenneSupport (S)
open TriplingSparseObstruction (oorWitness)
open OneFamilyChainEndToEnd (V)
set_option maxRecDepth 28000
set_option maxHeartbeats 1700000

theorem at_scale {v N : ℕ} (ok : Fits N (k v)) :
    oorWitness (B v) ∧ oorWitness (c v) ∧ S (B v) ∧ S (c v) ∧ V (c v)<V (B v) ∧ Paid (B v) := by
  have w : oorWitness (B v) :=
    (blocked (Nat.zero_le N) (by rw [pow_zero];exact one_dvd _) ok).1
  obtain ⟨l,r,e⟩:=guard w
  have p : Phase v := dvd_trans (show 2^77∣width N from pow_dvd_pow 2 (by omega)) ok.1
  exact ⟨w,preserve w,l,r,e,paid w p⟩

theorem blocks (N : ℕ) (big : 7≤N) :
    ∃ a, ∀ i<3^(N-7), let v:=a+width N*i
      Fits N (k v) ∧ S (B v) ∧ S (c v) ∧ V (c v)<V (B v) ∧ Paid (B v) := by
  obtain ⟨r,h⟩:=impose (by decide : 881<3^7) big
  refine ⟨r,?_⟩
  intro i sm
  have f : Fits N (k (r+width N*i)) := h i sm
  exact ⟨f,(at_scale f).2.2⟩

def Lane (b : ℕ) := ∃ v, b=B v ∧ oorWitness b ∧ Small b ∧ Small (c v)
def Remaining : Prop :=
  ∀ b,0<b → S b → ¬PairSmall 196609 b → ¬Mixed b → ¬Lane b → Paid b

theorem collatz_iff : (∀ n, 0<n → ReachesOne n) ↔ Remaining := by
  rw [SparseReverseClock.collatz_iff]
  constructor
  · exact fun h b bp mem np nm _ => h b bp mem np nm
  intro h b bp mem np nm
  by_cases hit : Lane b
  · obtain ⟨v,rfl,w,l,r⟩:=hit;exact paid_at w l r
  exact h b bp mem np nm hit

#print axioms at_scale
#print axioms blocks
#print axioms collatz_iff
end CollatzConjecture.SparseGate881Blocks
