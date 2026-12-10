import Collatz.Community.Ledger.TriplingOneFamilySourceExcision

/-!
Normalization changes the support of cheap comparison requests, not the source
budget. The hypotheses explicitly provide the physical comparison transfer.
No closure of the remaining normalized support is asserted here.
-/
namespace CollatzConjecture.TriplingOneFamilySupportNormalization
open TriplingOneFamilySourceExcision

/-- Stop at the first point with no strict decrease. -/
def normalForm (next : ℕ → ℕ) (k : ℕ) : ℕ :=
  if _h : next k < k then normalForm next (next k) else k
termination_by k

theorem normalForm_le (next : ℕ → ℕ) (k : ℕ) : normalForm next k ≤ k := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    rw [normalForm]
    split
    · exact (ih _ ‹next k < k›).trans (Nat.le_of_lt ‹next k < k›)
    · exact le_rfl

theorem normalForm_pos {next : ℕ → ℕ}
    (positive : ∀ k, 0 < k → 0 < next k) {k : ℕ} (hk : 0 < k) :
    0 < normalForm next k := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    rw [normalForm]
    split
    · exact ih _ ‹next k < k› (positive k hk)
    · exact hk

theorem normalForm_fixed {next : ℕ → ℕ}
    (decrease : ∀ k, next k ≤ k) (k : ℕ) :
    next (normalForm next k) = normalForm next k := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    rw [normalForm]
    split
    · exact ih _ ‹next k < k›
    · exact Nat.le_antisymm (decrease k) (by omega)

theorem normalForm_idempotent {next : ℕ → ℕ}
    (decrease : ∀ k, next k ≤ k) (k : ℕ) :
    normalForm next (normalForm next k) = normalForm next k := by
  rw [normalForm]
  simp [normalForm_fixed decrease]

/-- A chain transports the actual comparison proposition, not just coordinates. -/
theorem normalForm_iff {next : ℕ → ℕ} {Q : ℕ → Prop}
    (transfer : ∀ k, next k < k → (Q k ↔ Q (next k))) (k : ℕ) :
    Q k ↔ Q (normalForm next k) := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    rw [normalForm]
    split
    · exact (transfer k ‹next k < k›).trans (ih _ ‹next k < k›)
    · exact Iff.rfl

/-- One-way transfer is enough for the source and rank arguments. -/
theorem normalForm_implies {next : ℕ → ℕ} {Q : ℕ → Prop}
    (transfer : ∀ k, next k < k → Q (next k) → Q k) (k : ℕ) :
    Q (normalForm next k) → Q k := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    rw [normalForm]
    split
    · exact fun hk => transfer k ‹next k < k› (ih _ ‹next k < k› hk)
    · exact fun hk => hk

/-- Priority is explicit: the three-quarter move precedes the two-twenty-sevenths move. -/
def indexStep (takeF takeG : ℕ → Bool) (k : ℕ) : ℕ :=
  if takeF k then 3*(k/4) else if takeG k then (2*k-3)/27 else k

theorem indexStep_le (takeF takeG : ℕ → Bool) (k : ℕ) :
    indexStep takeF takeG k ≤ k := by
  unfold indexStep
  split
  · omega
  · split <;> omega

theorem indexStep_pos {takeF takeG : ℕ → Bool}
    (validF : ∀ k, takeF k = true → 0 < k ∧ k % 4 = 0)
    (validG : ∀ k, takeG k = true → k % 27 = 15)
    {k : ℕ} (positive : 0 < k) : 0 < indexStep takeF takeG k := by
  unfold indexStep
  split
  · obtain ⟨pos, div⟩ := validF k ‹takeF k = true›
    omega
  · split
    · have adm := validG k ‹takeG k = true›
      omega
    · exact positive

theorem indexStep_transfer {takeF takeG : ℕ → Bool} {Q : ℕ → Prop}
    (transferF : ∀ k, takeF k = true → Q (3*(k/4)) → Q k)
    (transferG : ∀ k, takeG k = true → Q ((2*k-3)/27) → Q k) (k : ℕ) :
    Q (indexStep takeF takeG k) → Q k := by
  unfold indexStep
  split
  · exact transferF k ‹takeF k = true›
  · split
    · exact transferG k ‹takeG k = true›
    · exact fun hk => hk

theorem two_ratio_normalForm_transfer {takeF takeG : ℕ → Bool} {Q : ℕ → Prop}
    (transferF : ∀ k, takeF k = true → Q (3*(k/4)) → Q k)
    (transferG : ∀ k, takeG k = true → Q ((2*k-3)/27) → Q k) (k : ℕ) :
    Q (normalForm (indexStep takeF takeG) k) → Q k :=
  normalForm_implies (fun j _ => indexStep_transfer transferF transferG j) k

def parent (k : ℕ) : ℕ := 10 + 144*k

theorem normalized_parent_le (next : ℕ → ℕ) (k : ℕ) :
    parent (normalForm next k) ≤ parent k := by
  have := normalForm_le next k
  unfold parent
  omega

theorem parent_pos (k : ℕ) : 0 < parent k := by unfold parent; omega

theorem parent_admitted (k : ℕ) : parent k % 9 = 1 := by
  unfold parent
  omega


/-- Extend index normalization by the identity outside the physical parent family. -/
def physicalNormalForm (next : ℕ → ℕ) (c : ℕ) : ℕ :=
  if c % 144 = 10 then parent (normalForm next (c / 144)) else c

theorem physicalNormalForm_le (next : ℕ → ℕ) (c : ℕ) :
    physicalNormalForm next c ≤ c := by
  unfold physicalNormalForm
  split
  · have le := normalized_parent_le next (c / 144)
    have div := Nat.mod_add_div c 144
    unfold parent at *
    omega
  · exact le_rfl

theorem physicalNormalForm_legal (next : ℕ → ℕ) {c : ℕ}
    (positive : 0 < c) (admitted : c % 9 = 1) :
    0 < physicalNormalForm next c ∧ physicalNormalForm next c % 9 = 1 ∧
      physicalNormalForm next c ≤ c := by
  refine ⟨?_, ?_, physicalNormalForm_le next c⟩
  · unfold physicalNormalForm
    split
    · exact parent_pos _
    · exact positive
  · unfold physicalNormalForm
    split
    · exact parent_admitted _
    · exact admitted

theorem physicalNormalForm_comparison {P : ℕ → Prop} {next : ℕ → ℕ}
    (transfer : ∀ k, next k < k →
      Comparison P (parent (next k)) → Comparison P (parent k)) (c : ℕ) :
    Comparison P (physicalNormalForm next c) → Comparison P c := by
  unfold physicalNormalForm
  split
  · have physical : c = parent (c / 144) := by
      have div := Nat.mod_add_div c 144
      unfold parent
      omega
    conv_rhs => rw [physical]
    exact normalForm_implies (next := next) (Q := fun k => Comparison P (parent k)) transfer (c / 144)
  · exact fun hc => hc

/-- Push every source request forward by the normalizer. -/
def normalizedUses (normalize : ℕ → ℕ) (useAt : ℕ → ℕ → Prop)
    (n d : ℕ) : Prop := ∃ c, useAt n c ∧ normalize c = d

def normalizedSupport (normalize : ℕ → ℕ) (useAt : ℕ → ℕ → Prop)
    (replaced : ℕ → Prop) (d : ℕ) : Prop :=
  ∃ c, Needed useAt replaced c ∧ normalize c = d


theorem normalForm_mem {next : ℕ → ℕ} {S : ℕ → Prop}
    (preserve : ∀ k, next k < k → S k → S (next k)) {k : ℕ}
    (member : S k) : S (normalForm next k) := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    rw [normalForm]
    split
    · exact ih _ ‹next k < k› (preserve k ‹next k < k› member)
    · exact member

theorem normalForm_eq_self {next : ℕ → ℕ} {k : ℕ}
    (fixed : next k = k) : normalForm next k = k := by
  rw [normalForm]
  simp [fixed]

/-- Destination-filtered menus remove sources from S without creating new cheap parents. -/
theorem image_iff_terminal_of_invariant {next : ℕ → ℕ} {S : ℕ → Prop}
    (decrease : ∀ k, next k ≤ k)
    (preserve : ∀ k, next k < k → S k → S (next k)) (l : ℕ) :
    (∃ k, S k ∧ normalForm next k = l) ↔ S l ∧ next l = l := by
  constructor
  · rintro ⟨k, member, rfl⟩
    exact ⟨normalForm_mem preserve member, normalForm_fixed decrease k⟩
  · rintro ⟨member, fixed⟩
    exact ⟨l, member, normalForm_eq_self fixed⟩

/-- A constructive membership decision; the existential image is never searched unboundedly. -/
def decidable_image_of_invariant {next : ℕ → ℕ} {S : ℕ → Prop}
    [DecidablePred S] (decrease : ∀ k, next k ≤ k)
    (preserve : ∀ k, next k < k → S k → S (next k)) (l : ℕ) :
    Decidable (∃ k, S k ∧ normalForm next k = l) :=
  if h : S l ∧ next l = l then
    isTrue ((image_iff_terminal_of_invariant decrease preserve l).mpr h)
  else
    isFalse (fun member => h ((image_iff_terminal_of_invariant decrease preserve l).mp member))

/-- For an invariant active source support, the normalized callback is just its terminal subset. -/
theorem normalizedSupport_iff_terminal {next : ℕ → ℕ}
    {useAt : ℕ → ℕ → Prop} {replaced : ℕ → Prop}
    (decrease : ∀ c, next c ≤ c)
    (preserve : ∀ c, next c < c → Needed useAt replaced c →
      Needed useAt replaced (next c)) (d : ℕ) :
    normalizedSupport (normalForm next) useAt replaced d ↔
      Needed useAt replaced d ∧ next d = d :=
  image_iff_terminal_of_invariant decrease preserve d

theorem needed_normalized_iff {normalize : ℕ → ℕ} {useAt : ℕ → ℕ → Prop}
    {replaced : ℕ → Prop} {d : ℕ} :
    Needed (normalizedUses normalize useAt) replaced d ↔
      normalizedSupport normalize useAt replaced d := by
  constructor
  · rintro ⟨n, hn, ⟨c, hc, eq⟩, active⟩
    exact ⟨c, ⟨n, hn, hc, active⟩, eq⟩
  · rintro ⟨c, ⟨n, hn, hc, active⟩, eq⟩
    exact ⟨n, hn, ⟨c, hc, eq⟩, active⟩

theorem normalized_source_step {P : ℕ → Prop} {normalize : ℕ → ℕ}
    {useAt : ℕ → ℕ → Prop} (step : SourceStep P useAt)
    (transfer : ∀ n c, useAt n c →
      Comparison P (normalize c) → Comparison P c) :
    SourceStep P (normalizedUses normalize useAt) := by
  intro n hn labels
  apply step n hn
  intro c used
  exact transfer n c used (labels (normalize c) ⟨c, used, rfl⟩)

theorem normalized_budget {normalize : ℕ → ℕ} {useAt : ℕ → ℕ → Prop} {K : ℕ}
    (budget : ∀ n c, useAt n c → c < K*n)
    (legal : ∀ n c, useAt n c →
      0 < normalize c ∧ normalize c % 9 = 1 ∧ normalize c ≤ c) :
    ∀ n d, normalizedUses normalize useAt n d →
      0 < d ∧ d % 9 = 1 ∧ d < K*n := by
  rintro n d ⟨c, used, rfl⟩
  obtain ⟨pos, adm, smaller⟩ := legal n c used
  exact ⟨pos, adm, smaller.trans_lt (budget n c used)⟩

/-- The same source constant K, with its original 9K outside price. -/
noncomputable def rank (K : ℕ) (keep : ℕ → Prop) (c : ℕ) : ℕ := by
  classical
  exact if keep c then c else (9*K)*c

theorem rank_at_original_constant (keep : ℕ → Prop) (c : ℕ) :
    rank 196609 keep c = supportRank keep c := by
  classical
  simp [rank, supportRank]

theorem initial_interval {P : ℕ → Prop} {useAt : ℕ → ℕ → Prop}
    {replaced keep : ℕ → Prop} {K B N : ℕ}
    (step : SourceStep P useAt)
    (replacement : ∀ n, 1 < n → replaced n → Smaller P n)
    (budget : ∀ n c, useAt n c → 0 < c ∧ c % 9 = 1 ∧ c < K*n)
    (retained : ∀ c, Needed useAt replaced c → keep c)
    (below : TriplingAgreementBelowWith (rank K keep) P B)
    (fits : K*N ≤ rank K keep B) :
    ∀ x, 0 < x → x ≤ N → (P x ↔ P 1) := by
  apply TriplingAffineRoute.initial_segment_of_integer_descent
  intro x hx bound
  by_cases active : replaced x
  · exact replacement x (by omega) active
  · apply step x (by omega)
    intro c used
    obtain ⟨pos, adm, fee⟩ := budget x c used
    have inside : keep c := retained c ⟨x, by omega, used, active⟩
    apply below c pos adm
    have small : c < rank K keep B :=
      fee.trans_le ((Nat.mul_le_mul_left K bound).trans fits)
    simpa only [rank, ite_eq_left inside] using small

theorem outside_comparison {P : ℕ → Prop} {useAt : ℕ → ℕ → Prop}
    {replaced keep : ℕ → Prop} {K B : ℕ}
    (step : SourceStep P useAt)
    (replacement : ∀ n, 1 < n → replaced n → Smaller P n)
    (budget : ∀ n c, useAt n c → 0 < c ∧ c % 9 = 1 ∧ c < K*n)
    (retained : ∀ c, Needed useAt replaced c → keep c)
    (positive : 0 < B) (outside : ¬keep B)
    (below : TriplingAgreementBelowWith (rank K keep) P B) : Comparison P B := by
  have fits : K*(9*B-1) ≤ rank K keep B := by
    simp only [rank, ite_eq_right outside]
    calc
      K*(9*B-1) ≤ K*(9*B) := Nat.mul_le_mul_left K (Nat.sub_le _ _)
      _ = (9*K)*B := by ac_rfl
  have segment := initial_interval step replacement budget retained below fits
  exact (segment B positive (by omega)).trans
    (segment (9*B-1) (by omega) le_rfl).symm

/-- Only the normalized support remains as a callback, at its own original rank. -/
theorem normalized_agreement {P : ℕ → Prop} {normalize : ℕ → ℕ}
    {useAt : ℕ → ℕ → Prop} {replaced keep : ℕ → Prop} {K : ℕ}
    (step : SourceStep P useAt)
    (replacement : ∀ n, 1 < n → replaced n → Smaller P n)
    (budget : ∀ n c, useAt n c → c < K*n)
    (legal : ∀ n c, useAt n c →
      0 < normalize c ∧ normalize c % 9 = 1 ∧ normalize c ≤ c)
    (transfer : ∀ n c, useAt n c →
      Comparison P (normalize c) → Comparison P c)
    (retained : ∀ c, normalizedSupport normalize useAt replaced c → keep c)
    (remaining : ∀ B, 0 < B → B % 9 = 1 → keep B →
      TriplingAgreementBelowWith (rank K keep) P B → Comparison P B)
    {b : ℕ} (positive : 0 < b) (admitted : b % 9 = 1) : Comparison P b := by
  apply TriplingLowClockRank.agreement_of_rank_step (V := rank K keep) _ positive admitted
  intro B pos adm below
  by_cases inside : keep B
  · exact remaining B pos adm inside below
  · exact outside_comparison (normalized_source_step step transfer) replacement
      (normalized_budget budget legal)
      (fun c hc => retained c (needed_normalized_iff.mp hc)) pos inside below

/-- The source/rank consequence of index-level physical comparison transfers. -/
theorem agreement_of_index_reductions {P : ℕ → Prop} {next : ℕ → ℕ}
    {useAt : ℕ → ℕ → Prop} {replaced keep : ℕ → Prop} {K : ℕ}
    (step : SourceStep P useAt)
    (replacement : ∀ n, 1 < n → replaced n → Smaller P n)
    (budget : ∀ n c, useAt n c → 0 < c ∧ c % 9 = 1 ∧ c < K*n)
    (transfer : ∀ k, next k < k →
      Comparison P (parent (next k)) → Comparison P (parent k))
    (retained : ∀ c, normalizedSupport (physicalNormalForm next) useAt replaced c → keep c)
    (remaining : ∀ B, 0 < B → B % 9 = 1 → keep B →
      TriplingAgreementBelowWith (rank K keep) P B → Comparison P B)
    {b : ℕ} (positive : 0 < b) (admitted : b % 9 = 1) : Comparison P b := by
  apply normalized_agreement step replacement
    (fun n c used => (budget n c used).2.2)
    (fun n c used => physicalNormalForm_legal next (budget n c used).1 (budget n c used).2.1)
    (fun _ c _ => physicalNormalForm_comparison transfer c)
    retained remaining positive admitted

#print axioms normalForm_le
#print axioms normalForm_pos
#print axioms normalForm_fixed
#print axioms normalForm_idempotent
#print axioms normalForm_iff
#print axioms normalForm_implies
#print axioms indexStep_le
#print axioms indexStep_pos
#print axioms two_ratio_normalForm_transfer
#print axioms physicalNormalForm_comparison
#print axioms normalForm_mem
#print axioms image_iff_terminal_of_invariant
#print axioms normalizedSupport_iff_terminal
#print axioms needed_normalized_iff
#print axioms normalized_source_step
#print axioms normalized_budget
#print axioms initial_interval
#print axioms outside_comparison
#print axioms normalized_agreement
#print axioms agreement_of_index_reductions
end CollatzConjecture.TriplingOneFamilySupportNormalization
