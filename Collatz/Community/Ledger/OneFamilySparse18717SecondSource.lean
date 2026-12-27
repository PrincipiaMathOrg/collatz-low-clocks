import Collatz.Community.Ledger.OneFamilySparseMaximumIssuers
import Collatz.Community.Ledger.TriplingBinarySurvivalRays

namespace CollatzConjecture.OneFamilySparse18717SecondSource
open Function TriplingMersenneSupport TriplingOneFamilySparseRequests TriplingPaperOccupancyCensus
open OneFamilyChainEndToEnd OneFamilySparseDeadCylinder TriplingBinarySurvivalRays
open private row move from Collatz.Community.Ledger.OneFamilySparseFourShellsPaths
open private price from Collatz.Community.Ledger.OneFamilySparseMaximumIssuers

abbrev B (j : ℕ) := 3277119124946314+5410421842378752*j
abbrev C (j : ℕ) := 213595018570+352638738432*j
abbrev A (j : ℕ) := 20024532991+33059881728*j

theorem native_buyer (j : ℕ) :
    B j=22412235390346+21134460321792*(154+256*j) := by dsimp [B];omega

/-- The previous request-1 contacts buy its upper port at the outer original wallet. -/
theorem same_buyer (j : ℕ) {P : ℕ→Prop} (inv : ∀ x, P x ↔ P (shortcutStep x))
    (below : TriplingAgreementBelowWith V P (B j)) : Q P (B j) ↔ Q P (C j) := by
  have low : P (B j) ↔ P 1 := by
    exact (move inv ((row 3277119124946314 5410421842378752 29 13349688661 22039921152 j (by decide) (by decide +kernel)).trans
      (row 13349688661 22039921152 0 13349688661 22039921152 j (by decide) (by decide +kernel)).symm)).trans
      (price inv below (by omega) (by dsimp [B];omega))
  have cu : P (9*C j-1) ↔ P 1 := by
    rw [show 9*C j-1=1922355167129+3173748645888*j by dsimp [C];omega]
    exact (move inv ((row 1922355167129 3173748645888 13 19007662175 31381059609 j (by decide) (by decide +kernel)).trans
      (row 2503066623 4132485216 5 19007662175 31381059609 j (by decide) (by decide +kernel)).symm)).trans
      (price inv below (by omega) (by dsimp [B];omega))
  have bc : P (9*B j-1) ↔ P (C j) := by
    rw [show 9*B j-1=29494072124516825+48693796581408768*j by dsimp [B];omega]
    exact move inv ((row 29494072124516825 48693796581408768 31 30036799487 49589822592 j (by decide) (by decide +kernel)).trans
      (row 213595018570 352638738432 6 30036799487 49589822592 j (by decide) (by decide +kernel)).symm)
  change (P (B j) ↔ P (9*B j-1)) ↔ (P (C j) ↔ P (9*C j-1))
  exact ⟨fun h => ((bc.symm.trans h.symm).trans low).trans cu.symm,
         fun h => (low.trans (h.trans cu).symm).trans bc.symm⟩

theorem original_of_issued (j : ℕ) {P : ℕ→Prop} (inv : ∀ x, P x ↔ P (shortcutStep x))
    (below : TriplingAgreementBelowWith V P (B j)) (issued : S (C j)) : Q P (B j) := by
  apply (same_buyer j inv below).mpr
  apply OneFamilySparseSourcePrice.comparison (by dsimp [C];omega) (by dsimp [C];omega)
    (by dsimp [B,C];omega) (fun _ => issued) below

private def donor : RequestRay := ⟨12799,6912,136522,73728⟩
private theorem registration : donor∈paperRequests := by
  rw [original_numeric_rows]
  exact List.mem_append_left _ (by decide +kernel : donor∈initialRequests)

private theorem no_drop (n f x : ℕ)
    (bound : ∀ i ≤ f, n ≤ shortcutStep^[i] x) : drops n f x=false := by
  induction f generalizing x with
  | zero =>
    have lo : n ≤ x := by simpa using bound 0 (by omega)
    simp [drops,Nat.not_lt.mpr lo]
  | succ f ih =>
    have lo : n ≤ x := by simpa using bound 0 (by omega)
    have next : drops n f (shortcutStep x)=false := ih _ (by
      intro i hi
      simpa only [iterate_succ_apply] using bound (i+1) (by omega))
    simp [drops,Nat.not_lt.mpr lo,next]

theorem issued_of_retained (j : ℕ) (ok : Survives (A j)) : S (C j) := by
  have c : C j=parent donor (2897066+4782969*j) := by dsimp [C,donor,parent];omega
  have a : source donor (2897066+4782969*j)=A j := by dsimp [A,donor,source];omega
  rw [c]
  apply sparse_of_request registration (by decide) (by dsimp [donor,parent];omega)
  rw [a]
  exact no_drop _ _ _ ok

/-- The displayed sharp all-unit buffer suffices at the genuine secondary source. -/
theorem original_of_powers (j h u d : ℕ) (pos : 0<u) (factor : A j+1=2^h*u)
    (bits : u≤2^d) (buffer : 2^(h+d)≤3^h)
    {P : ℕ→Prop} (inv : ∀ x, P x ↔ P (shortcutStep x))
    (below : TriplingAgreementBelowWith V P (B j)) : Q P (B j) := by
  apply original_of_issued j inv below
  apply issued_of_retained
  apply survives_crest (m:=0) (h:=h) (d:=d) (q:=u) pos
  · intro i hi
    have : i=0 := by omega
    simp [this]
  · simpa only [iterate_zero_apply] using (show A j=2^h*u-1 by omega)
  · have bound := Nat.mul_le_mul_left (2^h) bits
    rw [pow_add]
    omega
  · have bound : 2^d*(A j+1) ≤ 3^h*u := by
      calc
        _ = 2^(h+d)*u := by rw [factor,pow_add];ring
        _ ≤ _ := Nat.mul_le_mul_right u buffer
    rw [Nat.mul_add,Nat.mul_one] at bound
    have posD : 0<(2:ℕ)^d := by positivity
    omega

/-- A fixed positive unit passes the actual buyer for every compatible sufficiently large exponent. -/
theorem all_large (j h u : ℕ) (pos : 0<u) (factor : A j+1=2^h*u) (large : 2*u.size≤h)
    {P : ℕ→Prop} (inv : ∀ x, P x ↔ P (shortcutStep x))
    (below : TriplingAgreementBelowWith V P (B j)) : Q P (B j) := by
  apply original_of_powers j h u u.size pos factor
    (Nat.le_of_lt (Nat.size_le.mp (le_refl u.size))) _ inv below
  have base : (2:ℕ)^(2*u.size)*2^u.size ≤ 3^(2*u.size) := by
    rw [pow_mul (2:ℕ) 2 u.size,pow_mul (3:ℕ) 2 u.size,←mul_pow]
    exact Nat.pow_le_pow_left (by decide) _
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le large
  rw [show 2*u.size+k+u.size=2*u.size+u.size+k by omega,pow_add (2:ℕ) _ k,
      pow_add (2:ℕ) (2*u.size) u.size,pow_add (3:ℕ) (2*u.size) k]
  exact Nat.mul_le_mul base (Nat.pow_le_pow_left (by decide) k)

#print axioms same_buyer
#print axioms original_of_issued
#print axioms original_of_powers
#print axioms all_large
end CollatzConjecture.OneFamilySparse18717SecondSource
