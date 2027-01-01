import Collatz.Community.Ledger.Row224FiveMoreRoots
import Collatz.Community.Ledger.Row224TransferredOffsets

namespace CollatzConjecture.Row224FiveMoreRootsIntegration

open Function TriplingNineStackedThree Row224IndependentIntervalWalks
set_option maxRecDepth 100000
set_option maxHeartbeats 16000000

def newRoots19 : List ℕ := [30298933, 55008181, 16351669]
def newRoots21 : List ℕ := [5819233255, 865301479]

private def gap19 (r n : ℕ) : Prop :=
  n % 75497472 = r ∧ n % 2 = 1 ∧ (3^10*n+1) % 4 = 2 ∧
    Row224TransferredOffsets.paid19 n = false

private def gap21 (r n : ℕ) : Prop :=
  n % 9663676416 = r ∧ n % 2 = 1 ∧ (3^11*n+1) % 4 = 2 ∧
    Row224TransferredOffsets.paid21 n = false

private instance (r n : ℕ) : Decidable (gap19 r n) := by
  unfold gap19
  infer_instance

private instance (r n : ℕ) : Decidable (gap21 r n) := by
  unfold gap21
  infer_instance

theorem new19_had_gap (r : ℕ) (hr : r ∈ newRoots19) :
    ∃ n : ℕ, n % 75497472 = r ∧ n % 2 = 1 ∧ (3^10*n+1) % 4 = 2 ∧
      Row224TransferredOffsets.paid19 n = false := by
  simp [newRoots19] at hr
  rcases hr with rfl | rfl | rfl
  · exact ⟨157140538165, show gap19 _ _ by decide +kernel⟩
  · exact ⟨147728063413, show gap19 _ _ by decide +kernel⟩
  · exact ⟨1903788469, show gap19 _ _ by decide +kernel⟩

theorem new21_had_gap (r : ℕ) (hr : r ∈ newRoots21) :
    ∃ n : ℕ, n % 9663676416 = r ∧ n % 2 = 1 ∧ (3^11*n+1) % 4 = 2 ∧
      Row224TransferredOffsets.paid21 n = false := by
  simp [newRoots21] at hr
  rcases hr with rfl | rfl
  · exact ⟨1329742902247, show gap21 _ _ by decide +kernel⟩
  · exact ⟨4446156452839, show gap21 _ _ by decide +kernel⟩

def previousRoots19 : List ℕ :=
  (Row224PaidCofactorClasses.slices19.map Whole.residue).filter
    (fun r => !(Row224TransferredOffsets.complete19.contains r))

def previousRoots21 : List ℕ :=
  (Row224PaidCofactorClasses.slices21.map Whole.residue).filter
    (fun r => !(Row224TransferredOffsets.complete21.contains r))

def remainingRoots19 : List ℕ := previousRoots19.filter (fun r => !(newRoots19.contains r))
def remainingRoots21 : List ℕ := previousRoots21.filter (fun r => !(newRoots21.contains r))

theorem root_counts19 : (previousRoots19.length, remainingRoots19.length) = (170, 167) := by
  decide +kernel

theorem root_counts21 : (previousRoots21.length, remainingRoots21.length) = (63, 61) := by
  decide +kernel

def New19 (b : ℕ) : Prop :=
  ∃ k n, b = 244+288*k ∧ 56+72*k = 2^19*n ∧ n % 75497472 ∈ newRoots19

def New21 (b : ℕ) : Prop :=
  ∃ k n, b = 244+288*k ∧ 56+72*k = 2^21*n ∧ n % 9663676416 ∈ newRoots21

/-- The parameter selects certified row-303 odd cofactors by their own height. -/
def Extra303 (paid303 : ℕ → ℕ → Prop) (b : ℕ) : Prop :=
  ∃ i a n, b = 91+144*i ∧ 272+432*i = 2^a*n ∧ n % 2 = 1 ∧ paid303 a n

def Remaining (paid303 : ℕ → ℕ → Prop) (b : ℕ) : Prop :=
  Row224TransferredOffsets.Remaining b ∧ ¬ New19 b ∧ ¬ New21 b ∧ ¬ Extra303 paid303 b

theorem collatz_of_remaining (paid303 : ℕ → ℕ → Prop)
    (pay303 : ∀ i a n, 272+432*i = 2^a*n → n % 2 = 1 → paid303 a n →
      TriplingAgreementBelowWith rank ReachesOne (91+144*i) →
      (ReachesOne (91+144*i) ↔ ReachesOne (9*(91+144*i)-1)))
    (cb : ∀ b, Remaining paid303 b → TriplingAgreementBelowWith rank ReachesOne b →
      (ReachesOne b ↔ ReachesOne (9*b-1))) :
    ∀ n > 0, ∃ m : ℕ, collatzStep^[m] n = 1 := by
  classical
  have hp (x : ℕ) : ReachesOne x ↔ ReachesOne (shortcutStep x) :=
    (reachesOne_iff_shortcut x).trans
      ((shortcutReachesOne_step_iff x).symm.trans (reachesOne_iff_shortcut (shortcutStep x)).symm)
  apply Row224TransferredOffsets.collatz_of_remaining
  intro b old below
  by_cases h19 : New19 b
  · obtain ⟨k, n, rfl, height, root⟩ := h19
    exact Row224FiveMoreRoots.callback19 hp k n height root below
  by_cases h21 : New21 b
  · obtain ⟨k, n, rfl, height, root⟩ := h21
    exact Row224FiveMoreRoots.callback21 hp k n height root below
  by_cases h303 : Extra303 paid303 b
  · obtain ⟨i, a, n, rfl, height, odd, paid⟩ := h303
    exact pay303 i a n height odd paid below
  exact cb b ⟨old, h19, h21, h303⟩ below

#print axioms new19_had_gap
#print axioms new21_had_gap
#print axioms root_counts19
#print axioms root_counts21
#print axioms collatz_of_remaining

end CollatzConjecture.Row224FiveMoreRootsIntegration
