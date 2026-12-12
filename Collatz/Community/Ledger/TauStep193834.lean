import Collatz.Community.Ledger.TauStep193834Block0
import Collatz.Community.Ledger.TauStep193834Block1
import Collatz.Community.Ledger.TauStep193834Block2
import Collatz.Community.Ledger.TauStep193834Block3
import Collatz.Community.Ledger.TauStep193834Block4

/-! # Step at `Vτ` on the sparse progression `B = 193834 + 995328 t` (part lean-211833f6048d)

Findings n-9f3df898e8, section 3. `paper_sep` assembles the five block checks of the ray test.
* `source_of_parent`: every request ray of `paperRequests` with parent `193834 + 995328 t` has
  source `4 B - 1` (only `(615, 576, 154, 144)` can hit).
* `tau_eq`: at sparse such `B`, `tau B = 4 B - 1`.
* `step_193834`: under `TriplingAgreementBelowWith (Vtau fuel paperRequests) P B`, `Q P B`, for every
  shortcut-invariant `P` and every `fuel` (via `TauRankReduction.step_tau_meeting` and the meeting
  `T^12 (4B - 1) = T^4 (735963 + 3779136 t)`).
That the progression has infinitely many sparse members, and its share of `S`, are not proved here.
-/

namespace CollatzConjecture.TauStep193834

open TriplingOneFamilySparseRequests TriplingMersenneSupport TauRankReduction LeastLiveSourceRank
  TauStep193834Defs

theorem paper_sep : paperRequests.all sepOK = true := by
  apply sep_of_all
  intro i hi
  rcases Nat.lt_or_ge i 59 with h0 | h0
  · exact TauStep193834Block0.block i (by omega) h0
  rcases Nat.lt_or_ge i 118 with h1 | h1
  · exact TauStep193834Block1.block i h0 h1
  rcases Nat.lt_or_ge i 177 with h2 | h2
  · exact TauStep193834Block2.block i h1 h2
  rcases Nat.lt_or_ge i 236 with h3 | h3
  · exact TauStep193834Block3.block i h2 h3
  · exact TauStep193834Block4.block i h3 hi

theorem source_of_parent {r : RequestRay} (mem : r ∈ paperRequests) {u t : ℕ}
    (h : parent r u = 193834 + 995328 * t) : source r u = 4 * (193834 + 995328 * t) - 1 :=
  source_of_parent_of paper_sep mem h

theorem tau_eq {fuel : ℕ → ℕ} {t : ℕ}
    (hit : sparse fuel paperRequests (193834 + 995328 * t) = true) :
    tau fuel paperRequests (193834 + 995328 * t) = 4 * (193834 + 995328 * t) - 1 :=
  tau_eq_of paper_sep hit

theorem step_193834 {fuel : ℕ → ℕ} {P : ℕ → Prop} (hp : ∀ x, P x ↔ P (shortcutStep x)) (t : ℕ)
    (hit : sparse fuel paperRequests (193834 + 995328 * t) = true)
    (below : TriplingAgreementBelowWith (Vtau fuel paperRequests) P (193834 + 995328 * t)) :
    Q P (193834 + 995328 * t) :=
  step_193834_of paper_sep hp t hit below

#print axioms source_of_parent
#print axioms tau_eq
#print axioms step_193834

end CollatzConjecture.TauStep193834
