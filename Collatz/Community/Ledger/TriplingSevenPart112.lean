import Collatz.Community.Ledger.TriplingSevenDepthOneGateFree
namespace CollatzConjecture.TriplingSevenPart112
open TriplingIntervalChargedExcept (Form value checked avoids avoids_sound)
open private checked_sound from Collatz.Community.Ledger.TriplingIntervalChargedExcept
open TriplingClockSixOneThreeIntervalReplay (referenceRule)
open TriplingAffinePriceBank (Rule Prices)
set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

/-- R6 fees restricted to gates outside both charged classes. -/
def rule : Rule := ⟨fun x => referenceRule.permit x && avoids x 4608 3682 && avoids x 72 55,
  referenceRule.fee⟩

theorem retainedPrices {U V : ℕ → ℕ} (h : Prices referenceRule U)
    (off : ∀ n, n%4608 ≠ 3682 → n%72 ≠ 55 → V n ≤ U n) : Prices rule V := by
  intro x k test
  obtain ⟨pair, safe55⟩ := Bool.and_eq_true_iff.mp test
  obtain ⟨allowed, safe7⟩ := Bool.and_eq_true_iff.mp pair
  exact (off _ (avoids_sound safe7 k) (avoids_sound safe55 k)).trans (h x k allowed)

private def word (r : ℕ) : List ℕ :=
  match r%9 with
  | 0 => [2,2,2,2,1,2,0,0,3,3,3,3,0,4,2,1,1,2,1,1,1,1,2,0,0,0,0,3,0,3,3,0,3,0,0,3,0,0,3,5,1,2,5,1,1] -- OOOOHODDIIIIDGOHHOHHHHODDDDIDIIDIDDIDDIRHORHH
  | 3 => [2,0,0,3,3,0,0,0,0,0,3,5,1,2,2,1,1,2,1,1] -- ODDIIDDDDDIRHOOHHOHH
  | 6 => [2,0,0,3,3,0,0,0,3,0,3,3,4,1,2,1,2,1,1,2,1,2,1,1,1,1,5] -- ODDIIDDDIDIIGHOHOHHOHOHHHHR
  | 1 => [2,2,2,2,1,2,0,0,3,3,3,3,0,4,2,1,1,2,1,1,1,1,2,0,0,0,0,3,0,3,3,0,3,0,0,3,0,0,3,5,1,2,5,1,1] -- OOOOHODDIIIIDGOHHOHHHHODDDDIDIIDIDDIDDIRHORHH
  | 4 => [2,2,2,2,1,2,0,0,3,3,0,0,0,0,0,0,3,3,0,3,3,0,3,5,1,2,1,1,1,1,1] -- OOOOHODDIIDDDDDDIIDIIDIRHOHHHHH
  | 7 => [2,0,0,3,0,0,3,3,0,0,4,2,2,1,2,1,2,1,1,2,1,1,3,0,3,0,3,0,0,3,0,0,0,3,3,3,5,1,1,1,3,3,3] -- ODDIDDIIDDGOOHOHOHHOHHIDIDIDDIDDDIIIRHHHIII
  | 5 => [2,2,2,2,1,2,0,0,3,3,3,3,0,4,2,1,1,2,1,1,1,1,2,0,0,0,0,3,0,3,3,0,3,0,0,3,0,0,3,5,1,2,5,1,1] -- OOOOHODDIIIIDGOHHOHHHHODDDDIDIIDIDDIDDIRHORHH
  | 8 => [2,2,2,2,1,2,0,0,3,3,3,3,0,4,2,1,1,2,1,1,1,1,2,0,0,0,0,3,0,3,3,0,3,0,0,3,0,0,3,5,1,2,5,1,1] -- OOOOHODDIIIIDGOHHOHHHHODDDDIDIIDIDDIDDIRHORHH
  | _ => match r with
    | 2 => [2,2,2,2,1,2,0,0,3,3,3,3,0,4,2,1,1,3,0,3,3,0,0,0,3,5,1,2,0,0,0,0,3,0,3,5,1,2,1,2,1,1,1] -- OOOOHODDIIIIDGOHHIDIIDDDIRHODDDDIDIRHOHOHHH
    | 11 => [2,0,0,3,3,0,0,0,3,0,3,0,0,3,3,4,1,2,1,1,1,2,1,2,2,2,1,1,1,1,1,1,5] -- ODDIIDDDIDIDDIIGHOHHHOHOOOHHHHHHR
    | _ => [2,2,2,2,1,2,0,0,3,3,3,3,0,4,2,1,1,2,1,1,1,1,2,0,0,0,0,3,0,3,3,0,3,0,0,3,0,0,3,5,1,2,5,1,1] -- OOOOHODDIIIIDGOHHOHHHHODDDDIDIIDIDDIDDIRHORHH

private def affordable (a s : ℕ) (x : Form) :=
  rule.permit x && decide (rule.fee x*x.1 < 38*a ∧ rule.fee x*x.2 ≤ 38*s)

/-- Includes positive, strictly smaller endpoints for all parameters. -/
theorem certificates : ∀ r : Fin 27,
    checked (affordable (3823+62208*r.val) 1679616) (3823+62208*r.val) 1679616 (word r.val) = true := by decide

/-- All cofactors, using only smaller purchases at the original parent. -/
theorem descent {P : ℕ → Prop} {V : ℕ → ℕ} (hp : ∀ n, P n ↔ P (shortcutStep n))
    (prices : Prices rule V) {B : ℕ} (below : TriplingAgreementBelowWith V P B)
    (j : ℕ) (budget : 38*(3823+62208*j) ≤ V B) :
    ∃ y, 0 < y ∧ y < 3823+62208*j ∧ (P (3823+62208*j) ↔ P y) := by
  let r : Fin 27 := ⟨j%27, Nat.mod_lt _ (by decide)⟩
  let k := j/27
  let a := 3823+62208*r.val
  have shape : 3823+62208*j = a+1679616*k := by
    dsimp [a,r,k]
    omega
  rw [shape] at budget ⊢
  apply checked_sound hp _ (certificates r)
  intro x pos adm ok
  obtain ⟨permit, bounds⟩ := Bool.and_eq_true_iff.mp ok
  have bound : rule.fee x*x.1 < 38*a ∧ rule.fee x*x.2 ≤ 38*1679616 :=
    of_decide_eq_true bounds
  apply below _ pos adm ((prices x k permit).trans_lt ?_)
  change rule.fee x * (x.1+x.2*k) < V B
  nlinarith only [bound.1, Nat.mul_le_mul_right k bound.2, budget]

end CollatzConjecture.TriplingSevenPart112
