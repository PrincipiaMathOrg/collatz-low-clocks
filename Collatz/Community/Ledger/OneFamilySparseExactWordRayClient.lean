import Collatz.Community.Ledger.OneFamilySparseExactWordRays

namespace CollatzConjecture.OneFamilySparseExactWordRayClient
open OneFamilySparse2828PairedCentres (slope offset Valid)
open OneFamilySparseExactWordRays

/-- Least positive buyer satisfying both strict affine endpoint inequalities. -/
def start (l u : List Bool) : ℕ :=
  max 1 (max (offset (true::l) / 2^(true::l).length)
    (offset (true::u) / (9*2^(true::u).length)+1))

theorem start_le (l u : List Bool) {B : ℕ} (ok : Retained l u B) : start l u ≤ B := by
  obtain ⟨pos,lo,hi⟩ := ok
  have hL := lo.1
  have hU := hi.1
  rw [show 9*B-1+1=9*B by omega] at hU
  have dl : 0<(2:ℕ)^(true::l).length := by positivity
  have du : 0<9*(2:ℕ)^(true::u).length := by positivity
  have ll := (Nat.div_lt_iff_lt_mul dl).mpr (by simpa [Nat.mul_comm] using hL)
  have uu := (Nat.div_lt_iff_lt_mul du).mpr
    (by simpa only [Nat.mul_left_comm,Nat.mul_comm,Nat.mul_assoc] using hU)
  unfold start
  omega

/-- A valid residue representative less than one period above the cutoff
is already the first. No earlier buyer has to be enumerated. -/
theorem checked_first (l u : List Bool) {r : ℕ} (ok : Retained l u r)
    (short : r < start l u + period l u) :
    Nat.find (show ∃ b, Retained l u b from ⟨r,ok⟩)=r := by
  let ex : ∃ b, Retained l u b := ⟨r,ok⟩
  let b := Nat.find ex
  have base : Retained l u b := Nat.find_spec ex
  have lower := start_le l u base
  have ble : b ≤ r := Nat.find_min' ex ok
  have rd : period l u ∣ r-b := (offset_iff l u base (r-b)).mp (by simpa [Nat.add_sub_of_le ble] using ok)
  by_cases e : b=r
  · exact e
  · have pos : 0<r-b := by omega
    have large := Nat.le_of_dvd pos rd
    omega

theorem checked_reading (l u : List Bool) {r : ℕ} (ok : Retained l u r)
    (short : r < start l u + period l u) (B : ℕ) :
    Reading l u r B ↔ Retained l u B := by
  rw [←checked_first l u ok short]
  exact coefficient_support l u _ B

theorem checked_original (l u : List Bool) {r B : ℕ} (ok : Retained l u r)
    (short : r < start l u + period l u) (tag : Reading l u r B) {P : ℕ → Prop}
    (inv : ∀ x, P x ↔ P (shortcutStep x))
    (below : TriplingAgreementBelowWith OneFamilyChainEndToEnd.V P B) :
    TriplingOneFamilySparseRequests.Q P B :=
  original l u ((checked_reading l u ok short B).mp tag) inv below

#print axioms checked_first
#print axioms checked_reading
#print axioms checked_original
end CollatzConjecture.OneFamilySparseExactWordRayClient
