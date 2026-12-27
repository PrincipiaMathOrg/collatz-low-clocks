import Collatz.Community.Ledger.Row314DyadicPortComparison

namespace CollatzConjecture.Row314M331DyadicPorts
open Row314DyadicPortComparison
set_option maxRecDepth 36000
set_option maxHeartbeats 6000000
set_option exponentiation.threshold 8000

def residue : ℕ := 2^1750+3^880+1
def start : ℕ := 3338908036259+5283615080448*residue
def stride : ℕ := 5283615080448*2^5237

theorem lower : funded (82+576*start) (576*stride)
    (82+576*start) (576*stride) 4829 = true := by decide +kernel
theorem upper : funded (82+576*start) (576*stride)
    (9*(82+576*start)-1) (9*(576*stride)) 5271 = true := by decide +kernel

/-- Every lift in this M331 class is paid by its two actual positive forward paths. -/
theorem all_lifts {P : ℕ → Prop} (inv : Row314CriticalTransfer.Inv P) (t : ℕ)
    (below : Row314CommonRank.Below Row314CriticalOriginal.old P (82+576*(start+stride*t))) :
    ThreeLowPairRank.Q P (82+576*(start+stride*t)) :=
  original inv start stride 4829 5271 lower upper t below

#print axioms lower
#print axioms upper
#print axioms all_lifts
end CollatzConjecture.Row314M331DyadicPorts
