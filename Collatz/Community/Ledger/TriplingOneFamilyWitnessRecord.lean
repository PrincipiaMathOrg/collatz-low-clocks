import Collatz.Community.Ledger.TriplingOneFamilySourceExcision

/-!
Source-aware comparison extraction at the SAME original parent.

The canonical SourceStep / Needed / supportRank interface is imported unchanged.
For the original sparse support take replaced n := ¬ E n and keep := Needed.
After changing the support, source retention must be supplied explicitly; original
E membership alone does not justify a cheap helper at a modified rank.

The numerical one-family rows and the definition of E are external parameters.
No concrete TSV row, interval certificate, or unproved remaining callback is
asserted here. The original reduction and sparse-set construction are credited to
"Collatz reduces to one profile" (9 December 2026), announced by Anton; the
supplied paper does not enumerate its individual authors.
-/

namespace CollatzConjecture.TriplingOneFamilyWitnessRecord
open TriplingOneFamilySourceExcision

/-- The other purchases used when isolating ONE target edge. Every occurrence of
that target must be excluded from the supplied entry/suffix/alternative proofs. -/
def Others (P : ℕ → Prop) (useAt : ℕ → ℕ → Prop) (n B : ℕ) : Prop :=
  ∀ c, useAt n c → c ≠ B → Comparison P c

/-- A literal source occurrence supplies support membership, rather than an
ambient arithmetic progression or a global exclusion bitmap. -/
theorem source_rank {useAt : ℕ → ℕ → Prop} {replaced keep : ℕ → Prop}
    (retained : ∀ c, Needed useAt replaced c → keep c)
    {n c : ℕ} (hn : 1 < n) (active : ¬replaced n) (used : useAt n c) :
    supportRank keep c = c := by
  have hc : keep c := retained c ⟨n, hn, used, active⟩
  simp only [supportRank, ite_eq_left hc]

/-- All strictly cheaper OTHER purchases of this same active source are supplied
by Below at the original parent. Neither the parent nor Below is replaced. -/
theorem source_others {P : ℕ → Prop} {useAt : ℕ → ℕ → Prop}
    {replaced keep : ℕ → Prop}
    (retained : ∀ c, Needed useAt replaced c → keep c)
    (admissible : ∀ n c, useAt n c → 0 < c ∧ c % 9 = 1)
    {n B : ℕ} (hn : 1 < n) (active : ¬replaced n)
    (below : TriplingAgreementBelowWith (supportRank keep) P B)
    (cheaper : ∀ c, useAt n c → c ≠ B → c < supportRank keep B) :
    Others P useAt n B := by
  intro c used other
  obtain ⟨cp, ca⟩ := admissible n c used
  apply below c cp ca
  rw [source_rank retained hn active used]
  exact cheaper c used other

/-- SourceStep gives an initial interval using ONLY requests from active sources.
K is the literal source-to-helper bound (196609 for the original table). -/
theorem initial_interval {P : ℕ → Prop} {useAt : ℕ → ℕ → Prop}
    {replaced keep : ℕ → Prop} {K B N : ℕ}
    (step : SourceStep P useAt)
    (replacement : ∀ n, 1 < n → replaced n → Smaller P n)
    (budget : ∀ n c, useAt n c → 0 < c ∧ c % 9 = 1 ∧ c < K*n)
    (retained : ∀ c, Needed useAt replaced c → keep c)
    (below : TriplingAgreementBelowWith (supportRank keep) P B)
    (fits : K*N ≤ supportRank keep B) :
    ∀ x, 0 < x → x ≤ N → (P x ↔ P 1) := by
  apply TriplingAffineRoute.initial_segment_of_integer_descent
  intro x hx bound
  by_cases rep : replaced x
  · exact replacement x (by omega) rep
  · apply step x (by omega)
    intro c used
    obtain ⟨cp, ca, fee⟩ := budget x c used
    apply below c cp ca
    rw [source_rank retained (by omega) rep used]
    exact lt_of_lt_of_le fee ((Nat.mul_le_mul_left K bound).trans fits)

/-- Two positive endpoints may be merged inside that same initial interval. -/
theorem small_endpoints {P : ℕ → Prop} {useAt : ℕ → ℕ → Prop}
    {replaced keep : ℕ → Prop} {K B y z : ℕ}
    (step : SourceStep P useAt)
    (replacement : ∀ n, 1 < n → replaced n → Smaller P n)
    (budget : ∀ n c, useAt n c → 0 < c ∧ c % 9 = 1 ∧ c < K*n)
    (retained : ∀ c, Needed useAt replaced c → keep c)
    (below : TriplingAgreementBelowWith (supportRank keep) P B)
    (yp : 0 < y) (zp : 0 < z)
    (fits : K*max y z < supportRank keep B) : P y ↔ P z := by
  have segment := initial_interval step replacement budget retained below (Nat.le_of_lt fits)
  exact (segment y yp (Nat.le_max_left _ _)).trans
    (segment z zp (Nat.le_max_right _ _)).symm

/-- Isolating a forward G target is exactly an endpoint-equivalence problem. -/
theorem forward_iff {P : ℕ → Prop} {n B y : ℕ}
    (entry : P n ↔ P B) (suffix : P (9*B-1) ↔ P y) :
    Comparison P B ↔ (P n ↔ P y) := by
  constructor
  · intro edge
    exact entry.trans (edge.trans suffix)
  · intro alternate
    exact entry.symm.trans (alternate.trans suffix.symm)

/-- The identical statement for a reverse R occurrence. -/
theorem reverse_iff {P : ℕ → Prop} {n B y : ℕ}
    (entry : P n ↔ P (9*B-1)) (suffix : P B ↔ P y) :
    Comparison P B ↔ (P n ↔ P y) := by
  constructor
  · intro edge
    exact entry.trans (edge.symm.trans suffix)
  · intro alternate
    exact suffix.trans (alternate.symm.trans entry)

abbrev OriginalSupport (useAt : ℕ → ℕ → Prop) (E : ℕ → Prop) : ℕ → Prop :=
  Needed useAt (fun n => ¬ E n)

/-- Every comparison requested by this original E source has its physical price. -/
theorem original_source_rank {useAt : ℕ → ℕ → Prop} {E : ℕ → Prop}
    {n c : ℕ} (hn : 1 < n) (survives : E n) (used : useAt n c) :
    supportRank (OriginalSupport useAt E) c = c := by
  apply source_rank (fun _ h => h) hn _ used
  exact fun h => h survives

/-- Original S: a witness buying B and c has ranks B and c, respectively. -/
theorem original_others {P : ℕ → Prop} {useAt : ℕ → ℕ → Prop} {E : ℕ → Prop}
    (admissible : ∀ n c, useAt n c → 0 < c ∧ c % 9 = 1)
    {n B : ℕ} (hn : 1 < n) (survives : E n) (target : useAt n B)
    (below : TriplingAgreementBelowWith (supportRank (OriginalSupport useAt E)) P B)
    (cheaper : ∀ c, useAt n c → c ≠ B → c < B) : Others P useAt n B := by
  apply source_others (fun _ h => h) admissible hn (fun h => h survives) below
  simpa only [original_source_rank hn survives target] using cheaper

/-- Complete same-endpoint extraction at an original sparse-support parent. -/
theorem original_forward_same_endpoint {P : ℕ → Prop}
    {useAt : ℕ → ℕ → Prop} {E : ℕ → Prop}
    (admissible : ∀ n c, useAt n c → 0 < c ∧ c % 9 = 1)
    {n B y : ℕ} (hn : 1 < n) (survives : E n) (target : useAt n B)
    (below : TriplingAgreementBelowWith (supportRank (OriginalSupport useAt E)) P B)
    (cheaper : ∀ c, useAt n c → c ≠ B → c < B)
    (entry : Others P useAt n B → (P n ↔ P B))
    (suffix : Others P useAt n B → (P (9*B-1) ↔ P y))
    (alternate : Others P useAt n B → (P n ↔ P y)) : Comparison P B := by
  have h := original_others admissible hn survives target below cheaper
  exact (forward_iff (entry h) (suffix h)).mpr (alternate h)

/-- Same-endpoint extraction for a reverse R target occurrence. -/
theorem original_reverse_same_endpoint {P : ℕ → Prop}
    {useAt : ℕ → ℕ → Prop} {E : ℕ → Prop}
    (admissible : ∀ n c, useAt n c → 0 < c ∧ c % 9 = 1)
    {n B y : ℕ} (hn : 1 < n) (survives : E n) (target : useAt n B)
    (below : TriplingAgreementBelowWith (supportRank (OriginalSupport useAt E)) P B)
    (cheaper : ∀ c, useAt n c → c ≠ B → c < B)
    (entry : Others P useAt n B → (P n ↔ P (9*B-1)))
    (suffix : Others P useAt n B → (P B ↔ P y))
    (alternate : Others P useAt n B → (P n ↔ P y)) : Comparison P B := by
  have h := original_others admissible hn survives target below cheaper
  exact (reverse_iff (entry h) (suffix h)).mpr (alternate h)

/-- Forward extraction with two distinct small endpoints. The original table
uses K=196609. Both endpoint prices use the SAME original B and Below. -/
theorem original_forward_small_endpoints {P : ℕ → Prop}
    {useAt : ℕ → ℕ → Prop} {E : ℕ → Prop} {K n B y z : ℕ}
    (step : SourceStep P useAt)
    (ordinary : ∀ n, 1 < n → ¬ E n → Smaller P n)
    (budget : ∀ n c, useAt n c → 0 < c ∧ c % 9 = 1 ∧ c < K*n)
    (hn : 1 < n) (survives : E n) (target : useAt n B)
    (below : TriplingAgreementBelowWith (supportRank (OriginalSupport useAt E)) P B)
    (cheaper : ∀ c, useAt n c → c ≠ B → c < B)
    (entry : Others P useAt n B → (P n ↔ P B))
    (suffix : Others P useAt n B → (P (9*B-1) ↔ P y))
    (alternate : Others P useAt n B → (P n ↔ P z))
    (yp : 0 < y) (zp : 0 < z) (fits : K*max y z < B) : Comparison P B := by
  have admissible : ∀ n c, useAt n c → 0 < c ∧ c % 9 = 1 :=
    fun n c used => ⟨(budget n c used).1, (budget n c used).2.1⟩
  have h := original_others admissible hn survives target below cheaper
  have paid : K*max y z < supportRank (OriginalSupport useAt E) B := by
    simpa only [original_source_rank hn survives target] using fits
  have yz := small_endpoints step ordinary budget (fun _ h => h) below yp zp paid
  exact (forward_iff (entry h) (suffix h)).mpr ((alternate h).trans yz.symm)

/-- Reverse extraction with two distinct small endpoints. -/
theorem original_reverse_small_endpoints {P : ℕ → Prop}
    {useAt : ℕ → ℕ → Prop} {E : ℕ → Prop} {K n B y z : ℕ}
    (step : SourceStep P useAt)
    (ordinary : ∀ n, 1 < n → ¬ E n → Smaller P n)
    (budget : ∀ n c, useAt n c → 0 < c ∧ c % 9 = 1 ∧ c < K*n)
    (hn : 1 < n) (survives : E n) (target : useAt n B)
    (below : TriplingAgreementBelowWith (supportRank (OriginalSupport useAt E)) P B)
    (cheaper : ∀ c, useAt n c → c ≠ B → c < B)
    (entry : Others P useAt n B → (P n ↔ P (9*B-1)))
    (suffix : Others P useAt n B → (P B ↔ P y))
    (alternate : Others P useAt n B → (P n ↔ P z))
    (yp : 0 < y) (zp : 0 < z) (fits : K*max y z < B) : Comparison P B := by
  have admissible : ∀ n c, useAt n c → 0 < c ∧ c % 9 = 1 :=
    fun n c used => ⟨(budget n c used).1, (budget n c used).2.1⟩
  have h := original_others admissible hn survives target below cheaper
  have paid : K*max y z < supportRank (OriginalSupport useAt E) B := by
    simpa only [original_source_rank hn survives target] using fits
  have yz := small_endpoints step ordinary budget (fun _ h => h) below yp zp paid
  exact (reverse_iff (entry h) (suffix h)).mpr ((alternate h).trans yz.symm)

#print axioms source_rank
#print axioms source_others
#print axioms initial_interval
#print axioms small_endpoints
#print axioms forward_iff
#print axioms reverse_iff
#print axioms original_source_rank
#print axioms original_others
#print axioms original_forward_same_endpoint
#print axioms original_reverse_same_endpoint
#print axioms original_forward_small_endpoints
#print axioms original_reverse_small_endpoints
end CollatzConjecture.TriplingOneFamilyWitnessRecord
