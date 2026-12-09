import Collatz.Community.Ledger.TriplingClockThreeSixthClassification

namespace CollatzConjecture.TriplingClockThreeCrossDescent
open TriplingAffineRoute TriplingTowerForkRoute
open private walk_label follow from Collatz.Community.Ledger.TriplingTowerForkRoute

private def firstGate : Form := (2758078,26873856)
private def secondGate : Form := (11622520,113246208)
private def buy (c : Form) : Bool := decide (c=firstGate ∨ c=secondGate)
private def word := digits "OOHOOOOOHOOHHHDDDIDDIIIIIDGOHHOHOHOOOHODDIIIDDDDIIDDIIIIDDIIIRHHHOOOOHHHHHHHHHOHHOOH"

private theorem trace : follow buy (408603,3981312) word = some (6061,59049) := by decide +kernel

/-- One comparison at each of the two displayed sites gives the full original progression. -/
theorem comparison {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (k : ℕ)
    (first : P (2758078+26873856*k) ↔ P (9*(2758078+26873856*k)-1))
    (second : P (11622520+113246208*k) ↔ P (9*(11622520+113246208*k)-1)) :
    P (408603+3981312*k) ↔ P (6061+59049*k) := by
  change P (value (408603,3981312) k) ↔ P (value (6061,59049) k)
  apply walk_label hp (afford:=buy) _ word _ _ trace
  intro c _ _ hc
  rcases of_decide_eq_true hc with rfl | rfl
  · exact first
  · exact second

theorem at_prices {P : ℕ → Prop} {W : ℕ → ℕ} {B : ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (k : ℕ)
    (first : W (2758078+26873856*k)<W B) (second : W (11622520+113246208*k)<W B)
    (below : TriplingAgreementBelowWith W P B) :
    P (408603+3981312*k) ↔ P (6061+59049*k) :=
  comparison hp k (below _ (by omega) (by omega) first) (below _ (by omega) (by omega) second)

/-- Sven's 26-class clock-three base plus both clock-two phases at depths four through six
and the six deep clock-three phases proposed by Sven and Erichou. -/
def bans : List (ℕ × ℕ) :=
  [(4608,3520),(4608,2368),(2304,1504),(2304,928),(1152,208),(1152,496),
   (1024,576),(512,352),(512,288),(256,16),(256,176),(128,8)] ++
   TriplingClockThreeSixthClassification.baseBanned

private def safe (x : Form) := bans.all (fun c => TriplingIntervalChargedExcept.avoids x c.1 c.2)
private theorem safe_gates : safe firstGate=true ∧ safe secondGate=true := by decide +kernel

theorem free_gates (k : ℕ) :
    (∀ t ∈ bans, (2758078+26873856*k)%t.1 ≠ t.2) ∧
    (∀ t ∈ bans, (11622520+113246208*k)%t.1 ≠ t.2) := by
  constructor
  · intro t ht
    exact TriplingIntervalChargedExcept.avoids_sound (List.all_eq_true.mp safe_gates.1 t ht) k
  · intro t ht
    exact TriplingIntervalChargedExcept.avoids_sound (List.all_eq_true.mp safe_gates.2 t ht) k

theorem at_budget {P : ℕ → Prop} {W : ℕ → ℕ} {B : ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (k : ℕ)
    (raw : ∀ n, (∀ t ∈ bans, n%t.1 ≠ t.2) → W n ≤ n)
    (room : 38*(408603+3981312*k)≤W B) (below : TriplingAgreementBelowWith W P B) :
    P (408603+3981312*k) ↔ P (6061+59049*k) :=
  at_prices hp k ((raw _ (free_gates k).1).trans_lt (by omega))
    ((raw _ (free_gates k).2).trans_lt (by omega)) below

#print axioms comparison
#print axioms at_prices
#print axioms free_gates
#print axioms at_budget
end CollatzConjecture.TriplingClockThreeCrossDescent
