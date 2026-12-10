import Collatz.Community.Ledger.DeepSlicePredCover
import Collatz.Community.Ledger.DeepSlicePredLow
import Collatz.Community.Ledger.DeepSlicePredChunk0
import Collatz.Community.Ledger.DeepSlicePredChunk1
import Collatz.Community.Ledger.DeepSlicePredChunk2
import Collatz.Community.Ledger.DeepSlicePredChunk3

/-! The orbit census of the all-depth predecessor cover obstruction, assembled
from the landed base scan and the four landed chunk scans. Composition only:
every kernel evaluation lives in the imported files. -/

namespace CollatzConjecture.DeepSlicePredAvoid

open DeepSliceOrbitChecker DeepSlicePredWitness

/-- The landed base scan certifies the terminal interval of the predecessor
checker: every input at most one avoids the target list outright. -/
theorem base_avoids : ∀ n ≤ 1, Avoids predBad n :=
  avoids_at_base (by decide) (by decide) (by decide)

theorem low_check {n : ℕ} (hn : n < 4097) : check predBad 1 500 n = true := by
  have h := scan_sound 4097 0 DeepSlicePredLow.lowScan n hn
  simpa using h

/-- The terminal interval of the chunk scans, at cut 4096. -/
theorem low_avoids : ∀ n ≤ 4096, Avoids predBad n := fun n hn =>
  check_sound base_avoids 500 n (low_check (by omega))

private theorem from_scan {start len : ℕ}
    (hs : scan predBad 4096 500 20479 31104 start len = true)
    {j : ℕ} (hlo : start ≤ j) (hhi : j < start + len) :
    check predBad 4096 500 (20479 + 31104 * j) = true := by
  have h := scan_sound len start hs (j - start) (by omega)
  rw [show start + (j - start) = j by omega] at h
  exact h

/-- The four landed chunks tile the candidate range j = 0 to 43266 exactly:
the starts and lengths are 0 and 11000, 11000 and 11000, 22000 and 11000,
33000 and 10267. -/
theorem chunk_check {j : ℕ} (hj : j < 43267) :
    check predBad 4096 500 (20479 + 31104 * j) = true := by
  rcases Nat.lt_or_ge j 11000 with h | h
  · exact from_scan DeepSlicePredChunk0.checked (by omega) (by omega)
  rcases Nat.lt_or_ge j 22000 with h2 | h2
  · exact from_scan DeepSlicePredChunk1.checked (by omega) (by omega)
  rcases Nat.lt_or_ge j 33000 with h3 | h3
  · exact from_scan DeepSlicePredChunk2.checked (by omega) (by omega)
  · exact from_scan DeepSlicePredChunk3.checked (by omega) (by omega)

/-- Every candidate target under the affine price cap avoids the target list
along its whole forward orbit. -/
theorem avoids_target {m : ℕ} (hm : m % 31104 = 20479) (hcap : m ≤ 1345779292) :
    Avoids predBad m := by
  obtain ⟨j, hj, rfl⟩ : ∃ j, j < 43267 ∧ m = 20479 + 31104 * j :=
    ⟨m / 31104, by omega, by omega⟩
  exact check_sound low_avoids 500 _ (chunk_check hj)

/-- The orbit input of the predecessor cover obstruction, discharged from the
landed scans. -/
theorem avoid : ∀ m, m % 31104 = 20479 → m ≤ 1345779292 →
    ∀ i, bad (T^[i] m) = false := by
  intro m hm hcap i
  have h := avoids_target hm hcap i
  rwa [predBad_eq] at h

/-- The all-depth predecessor cover obstruction with no orbit hypothesis left.
At every depth E at least seven, no finite menu of predecessor words meets the
affine price, the ternary target and the dyadic target at once. -/
theorem no_finite_menu_unconditional
    (E threshold : ℕ) (hE : 7 ≤ E) (ws : List (List Letter)) :
    ¬ (∀ z : ℕ, threshold < z → z % 3 ≠ 0 →
      ∃ w ∈ ws, DeepSlicePredCover.affordable w ∧ ∃ m : ℕ, m % 243 = 67 ∧
        (m + 1) % (2 ^ E) = 0 ∧
        run (1024 * (z : ℤ)) w = some (1024 * (m : ℤ))) :=
  DeepSlicePredCover.no_finite_menu avoid E threshold hE ws

#print axioms avoid
#print axioms no_finite_menu_unconditional

end CollatzConjecture.DeepSlicePredAvoid
