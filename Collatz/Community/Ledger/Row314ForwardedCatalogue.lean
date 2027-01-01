import Collatz.Community.Ledger.Row314Depth1770Charge

namespace CollatzConjecture.Row314ForwardedCatalogue
open Row314CompressedPortRuns (Block Line val paid paid_sound rewind rewind_sound ticks)
open Row314OriginalPeriodicAnchors (At)
open Row314CriticalTransfer (Inv)
open Row314CommonRank (Below)
open Row314CriticalOriginal (old)
open HeightOneJacobiChargeSeries (observed atCharge)

set_option exponentiation.threshold 4096

/-- A raw ternary address and two pairs of genuine shortcut words, stored by runs.
The receiver heads are affine in the unrestricted raw cofactor u. -/
structure Entry where
  depth : ℕ
  residue : ℕ
  lowHead : Line
  upHead : Line
  lowReceiver : List Block
  upReceiver : List Block
  lowSender : List Block
  upSender : List Block
  deriving DecidableEq

private def lift (e : Entry) (x : Line) : Line :=
  (x.1+x.2*e.residue, x.2*3^e.depth)

def verified (e : Entry) : Bool :=
  decide (e.residue < 3^e.depth) &&
  decide (rewind e.lowReceiver (lift e e.lowHead) = some (lift e (82,576))) &&
  decide (rewind e.upReceiver (lift e e.upHead) = some (lift e (737,5184))) &&
  paid (2^1029) (lift e (82,576)) (lift e e.lowHead) e.lowSender &&
  paid (2^1029) (lift e (82,576)) (lift e e.upHead) e.upSender

theorem physical {e : Entry} (ok : verified e=true) (t : ℕ) :
    let b := 82+576*(e.residue+3^e.depth*t)
    At (2^1029) b b ∧ At (2^1029) b (9*b-1) := by
  simp only [verified, Bool.and_eq_true, decide_eq_true_eq] at ok
  have low := rewind_sound e.lowReceiver ok.1.1.1.2 t
  have up := rewind_sound e.upReceiver ok.1.1.2 t
  have wl := paid_sound ok.1.2 t _ _ low
  have wu := paid_sound ok.2 t _ _ up
  have b : val (lift e (82,576)) t = 82+576*(e.residue+3^e.depth*t) := by
    dsimp [val,lift]; ring
  have u : val (lift e (737,5184)) t = 9*(82+576*(e.residue+3^e.depth*t))-1 := by
    have h (v : ℕ) : 9*(82+576*v)-1=737+5184*v := by omega
    rw [h]; dsimp [val,lift]; ring
  rw [b] at wl
  rw [b,u] at wu
  exact ⟨wl,wu⟩

/-- The coefficient is read at the original buyer and the two contacts are paid
for that buyer under its own Below hypothesis. -/
theorem coefficient_original {e : Entry} (ok : verified e=true) {B : ℕ}
    (hit : observed (PowerSeries.coeff B (atCharge (82+576*e.residue))) (2^6*3^(2+e.depth)))
    {P : ℕ → Prop} (inv : Inv P) (below : Below old P B) : ThreeLowPairRank.Q P B := by
  obtain ⟨t,rfl⟩ := (Row314Depth1770Charge.physical_degree e.residue e.depth B).mp hit
  exact Row314OriginalPeriodicAnchors.three inv _ below (physical ok t).1 (physical ok t).2

#print axioms physical
#print axioms coefficient_original
end CollatzConjecture.Row314ForwardedCatalogue
