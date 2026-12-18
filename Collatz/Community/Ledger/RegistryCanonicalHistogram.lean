import Collatz.Community.Ledger.RegistryHistogramComposition
import Collatz.Community.Ledger.RegistryChunkRange000
import Collatz.Community.Ledger.RegistryChunkRange050
import Collatz.Community.Ledger.RegistryChunkRange100
import Collatz.Community.Ledger.RegistryChunkRange150
import Collatz.Community.Ledger.RegistryChunkRange200
import Collatz.Community.Ledger.RegistryChunkRange250

namespace CollatzConjecture.RegistryChunkCertificates

theorem range_000_295 (i : ℕ) (lo : 0 ≤ i) (hi : i < 295) : RegistryChunkData.chunkOK i = true := by
  by_cases h0 : i < 50
  · exact range_000_050 i lo h0
  by_cases h1 : i < 100
  · exact range_050_100 i (by omega) h1
  by_cases h2 : i < 150
  · exact range_100_150 i (by omega) h2
  by_cases h3 : i < 200
  · exact range_150_200 i (by omega) h3
  by_cases h4 : i < 250
  · exact range_200_250 i (by omega) h4
  exact range_250_295 i (by omega) hi

end CollatzConjecture.RegistryChunkCertificates

/-! The complete non-row-zero histogram against the original 18,822 request registry.
The separate literal row zero is the one removed by List.tail. -/
namespace CollatzConjecture.RegistryCanonicalHistogram
open RegistrySignatureAPI RegistryWeightTable RegistryHistogramComposition
open TriplingMersenneSupport TriplingOneFamilySparseRequests RegistryChunkData

attribute [local irreducible] paperRequests

private theorem allChecked : Checked := fun i hi =>
  RegistryChunkCertificates.range_000_295 i (Nat.zero_le _) hi

theorem registry_perm : (paperRequests.tail.filterMap tag).Perm expanded :=
  histogram_of_checked allChecked

private theorem expanded_len (es : List Entry) :
    (es.flatMap fun e=>List.replicate e.mult (entryTag e)).length=(es.map Entry.mult).sum := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    simp only [List.flatMap_cons,List.length_append,List.length_replicate,ih,List.map_cons,List.sum_cons]

theorem accepted_nonzero_count : (paperRequests.tail.filterMap tag).length=18811 :=
  registry_perm.length_eq.trans ((expanded_len entries).trans RegistryWeightTable.multiplicities)

theorem row_valid {r : RequestRay} (hr : r∈paperRequests.tail) : valid r=true :=
  valid_of_checked allChecked hr

theorem odd_cofactor {r : RequestRay} (hr : r∈paperRequests.tail) :
    ∃ u, r.sourceStride=2^(dyadic r)*u ∧ Odd u ∧ u.Coprime 2 := by
  have hv := row_valid hr
  unfold valid at hv
  have pos : 0<r.sourceStride := (of_decide_eq_true hv).1
  let u := r.sourceStride/2^(dyadic r)
  have no : ¬2 ∣ u := Nat.not_dvd_ordCompl Nat.prime_two pos.ne'
  have cop : u.Coprime 2 := (Nat.coprime_ordCompl Nat.prime_two pos.ne').symm
  refine ⟨u,?_,⟨u/2,by omega⟩,cop⟩
  exact (Nat.mul_div_cancel' (Nat.ordProj_dvd r.sourceStride 2)).symm

theorem sum_weights (f : ℕ → ℕ) :
    ((paperRequests.tail.filterMap tag).map f).sum =
      (entries.map fun e=>e.mult*f (entryTag e)).sum :=
  histogram_of_perm registry_perm f

/-- Apply a price directly to the dyadic order, parent band, and odd-step count. -/
theorem sum_signature_weights (f : ℕ → ℕ → ℕ → ℕ) :
    ((paperRequests.tail.filterMap tag).map (fun k => f (k/4096) (k/64%64) (k%64))).sum =
      (entries.map fun e => e.mult * f e.a e.b e.o).sum := by
  rw [sum_weights]
  apply congrArg List.sum
  apply List.map_congr_left
  intro e he
  have digits : entries.all (fun v => decide (v.b<64 ∧ v.o<64))=true := by decide +kernel
  have bounds : e.b<64 ∧ e.o<64 := of_decide_eq_true (List.all_eq_true.mp digits e he)
  have a : entryTag e / 4096=e.a := by unfold entryTag pack; omega
  have b : entryTag e / 64 % 64=e.b := by unfold entryTag pack; omega
  have o : entryTag e % 64=e.o := by unfold entryTag pack; omega
  simp only [a,b,o]

theorem candidates20 : (paperRequests.tail.map fun r => candidate r 20).sum=1584 :=
  (small_of_checked allChecked 20 (by decide)).trans small20

theorem candidates21 : (paperRequests.tail.map fun r => candidate r 21).sum=3345 :=
  (small_of_checked allChecked 21 (by decide)).trans small21

end CollatzConjecture.RegistryCanonicalHistogram
