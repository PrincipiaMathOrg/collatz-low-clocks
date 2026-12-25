import Mathlib
import Collatz.Community.Ledger.B17SlopeTestsHitAssembly

/-!
# B17 slope tests: certificate-through assembly

Staged slice of part `lean-cc7e8bd0014a`, from n-08b6c0ba28 §1.
Packages the two slope tests along a clock-indexed exponent
sequence `K j = e + o_j` and forward-value sequence `A j = a_j`
(as explicit functions; no census data is assumed) into a
certificate-through-`J` predicate, with cleared-denominator
form, no-certificate classification, earliest certificate,
monotonicity in `J`, and the representative-ratio assembly:
under the explicit representative-factor bounds of
n-08b6c0ba28, a certificate through `J ≤ 48` yields a
representative ratio `< 3.902 < 4`, and conversely a
representative certificate is a slope certificate.

Remaining open: identification of `K`/`A` with the actual
backward-tree certificate traversal (pruning, depth, word
validity) and the full certificate iff for the concrete arms.
-/

namespace B17SlopeTests

/-- Slope hit at clock `j` along exponent/value sequences. -/
def HitAt (K A : ℕ → ℕ) (j : ℕ) : Prop :=
  Hit (K j) j (A j)

/-- A slope certificate exists at some clock `≤ J`. -/
def CertThrough (K A : ℕ → ℕ) (J : ℕ) : Prop :=
  ∃ j ≤ J, HitAt K A j

/-- The representative factor of n-08b6c0ba28 §1. -/
def repFactor : ℚ :=
  (1 + 2 / 1000000000) * (1 + 1 / 60000000) ^ 48

/-- Representative certificate: a root or child hit whose
representative ratio obeys the n-08b6c0ba28 factor bound. -/
def RepCertThrough (K A : ℕ → ℕ) (r : ℕ → ℚ) (J : ℕ) : Prop :=
  ∃ j ≤ J,
    (slope (K j) j < 4 ∧ r j ≤ slope (K j) j * repFactor) ∨
      (A j % 3 = 2 ∧ slope (K j) j < 6 ∧
        r j ≤ (2 * slope (K j) j / 3) * repFactor)

/-- Certificate-through in cleared-denominator form: some
`j ≤ J` passes the root test `393218·3^(K j) < 4·2^(j+19)`
or the child test (residue `2` and `< 6·2^(j+19)`). -/
theorem certThrough_iff_nat (K A : ℕ → ℕ) (J : ℕ) :
    CertThrough K A J ↔
      ∃ j ≤ J,
        393218 * 3 ^ (K j) < 4 * 2 ^ (j + 19) ∨
          (A j % 3 = 2 ∧
            393218 * 3 ^ (K j) < 6 * 2 ^ (j + 19)) := by
  unfold CertThrough HitAt
  constructor
  · rintro ⟨j, hjJ, hj⟩
    exact ⟨j, hjJ, (hit_iff_nat (K j) j (A j)).mp hj⟩
  · rintro ⟨j, hjJ, hj⟩
    exact ⟨j, hjJ, (hit_iff_nat (K j) j (A j)).mpr hj⟩

/-- No certificate through `J`: at every clock `≤ J` the slope
is in `(4, 6)` with the residue test failing, or exceeds `6`. -/
theorem not_certThrough_cases (K A : ℕ → ℕ) (J : ℕ)
    (h : ¬ CertThrough K A J) :
    ∀ j ≤ J,
      (4 < slope (K j) j ∧ slope (K j) j < 6 ∧ A j % 3 ≠ 2) ∨
        6 < slope (K j) j := by
  intro j hjJ
  apply not_hit_cases
  intro hhit
  exact h ⟨j, hjJ, hhit⟩

/-- Earliest certificate clock, with no hit before it. -/
theorem exists_earliest_cert (K A : ℕ → ℕ) (J : ℕ)
    (h : CertThrough K A J) :
    ∃ j ≤ J, HitAt K A j ∧ ∀ i < j, ¬ HitAt K A i := by
  obtain ⟨j, hjJ, hj⟩ := h
  classical
  set S : Set ℕ := {j | HitAt K A j} with hS
  have hne : S.Nonempty := ⟨j, hj⟩
  refine ⟨Nat.find hne, ?_, Nat.find_spec hne, ?_⟩
  · exact le_trans (Nat.find_min' hne hj) hjJ
  · intro i hi
    exact Nat.find_min hne hi

/-- Certificates persist to larger horizons. -/
theorem certThrough_mono (K A : ℕ → ℕ) {J J' : ℕ}
    (hJJ : J ≤ J') (h : CertThrough K A J) :
    CertThrough K A J' := by
  obtain ⟨j, hjJ, hj⟩ := h
  exact ⟨j, le_trans hjJ hJJ, hj⟩

/-- A representative certificate is a slope certificate. -/
theorem certThrough_of_repCert (K A : ℕ → ℕ) (r : ℕ → ℚ)
    (J : ℕ) (h : RepCertThrough K A r J) :
    CertThrough K A J := by
  obtain ⟨j, hjJ, hroot | ⟨ha, hchild, -⟩⟩ := h
  · exact ⟨j, hjJ, Or.inl hroot.1⟩
  · exact ⟨j, hjJ, Or.inr ⟨ha, hchild⟩⟩

/-- Representative assembly: a slope certificate through
`J ≤ 48`, with exponents in `[5, 55]` and representative
ratios obeying both factor bounds, yields a representative
certificate whose ratio is `< 3.902 < 4`. -/
theorem exists_repCert_ratio_lt (K A : ℕ → ℕ) (r : ℕ → ℚ)
    (J : ℕ) (hJ : J ≤ 48)
    (hK : ∀ j ≤ J, 5 ≤ K j ∧ K j ≤ 55)
    (hr_root : ∀ j ≤ J, r j ≤ slope (K j) j * repFactor)
    (hr_child : ∀ j ≤ J,
      r j ≤ (2 * slope (K j) j / 3) * repFactor)
    (h : CertThrough K A J) :
    RepCertThrough K A r J ∧
      ∃ j ≤ J, r j < 3902 / 1000 := by
  obtain ⟨j, hjJ, hj⟩ := h
  have hj48 : j ≤ 48 := le_trans hjJ hJ
  obtain ⟨hK5, hK55⟩ := hK j hjJ
  rcases hj with hroot | ⟨ha, hchild⟩
  · refine ⟨⟨j, hjJ, Or.inl ⟨hroot, hr_root j hjJ⟩⟩, j, hjJ, ?_⟩
    exact root_hit_representative_lt (K j) j hj48 hK55 hroot
      (r j) (hr_root j hjJ)
  · refine ⟨⟨j, hjJ, Or.inr ⟨ha, hchild, hr_child j hjJ⟩⟩,
      j, hjJ, ?_⟩
    exact child_hit_representative_lt (K j) j hj48 hK5 hK55
      hchild (r j) (hr_child j hjJ)

end B17SlopeTests

#print axioms B17SlopeTests.certThrough_iff_nat
#print axioms B17SlopeTests.not_certThrough_cases
#print axioms B17SlopeTests.exists_earliest_cert
#print axioms B17SlopeTests.certThrough_mono
#print axioms B17SlopeTests.certThrough_of_repCert
#print axioms B17SlopeTests.exists_repCert_ratio_lt
