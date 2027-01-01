import Mathlib.Data.Nat.Basic

/-!
# Rank criteria: the order-theoretic layer under the ledger's reductions

Nothing here mentions the Collatz map, and the only import is `Mathlib.Data.Nat.Basic`. The
ledger's reduction chain repeats four arguments, each proved here once for an arbitrary type
`α`, helper domain `D : α → Prop`, rank `W : α → ℕ` and goal `Q : α → Prop`:

* strong induction on a rank (`TriplingLowClockRank.agreement_of_rank_step`,
  `triplingAgreement_of_compatibleComplement`, `PowerRayState.Stage.all`, …): `all_of_step`;
* "a paid set can be removed from the remaining criterion" (`remaining_iff`, `row_iff`,
  `criterion`, `OneFamilyResidual.collatz_iff_stepOn_residual`, …): `stepOn_iff_of_paid`,
  `all_iff_stepOn_compl`, `all_iff_stepOn_list`;
* "this payment still counts at the new rank" (`prior_below`, `below_preserved`, `inherits`,
  `ThreeRankTransfers.below_of_ratio`, `TwoHelperRankReplay.old_below`,
  `RepricingEquivalence.callback`, the `step_iff` discount lemmas): `StepOn.transfer`,
  `Below.of_cap_fixed`, `Below.of_ratio`, `stepOn_raise_iff`, `stepOn_reprice_iff`,
  `stepOn_discount_iff`;
* the `by_cases h : XCovered b` ladders that glue coverage lemmas (`collatz_of_*Complement`):
  `Pays.or`, `Pays.exists`, `agreement_of_complement`.

The ledger instance is `α = ℕ`, `D b = (0 < b ∧ b % 9 = 1)`, `Q b = (P b ↔ P (9 * b - 1))` for
a shortcut-invariant label `P`. There `Below D W Q b` unfolds to the ledger's
`TriplingAgreementBelowWith W P b` (`below_tripling_iff`); the section `Instances` restates five
published theorems in that unfolded form.

The single definition is `StepOn D W Q S`: every point of `S` can be settled from the goal at
all domain points of strictly smaller rank. A closure ("pay") lemma and a "remaining" criterion
are both statements of this one shape, for complementary sets. So refinements compose, and a
change of rank needs exactly the hypothesis `keep` of `StepOn.transfer`; `no_mixed_rank_union`
shows that payments proved at two different ranks do not compose without it.

Search keywords: rank induction, strong induction on rank, below, remaining, residual, paid,
covered, complement, criterion, refinement, rank change, rank transfer, reprice, discount.
-/

namespace CollatzConjecture.RankCriterion

variable {α : Type*}

/-- The rank-induction hypothesis at `b`: the goal at every domain point of strictly smaller rank.
For `D b = (0 < b ∧ b % 9 = 1)` and `Q b = (P b ↔ P (9 * b - 1))` this is the ledger's
`TriplingAgreementBelowWith W P b`. -/
def Below (D : α → Prop) (W : α → ℕ) (Q : α → Prop) (b : α) : Prop :=
  ∀ c, D c → W c < W b → Q c

/-- Every point of `S` is settled by its rank-induction hypothesis.  With `S` a covered set this
is a closure ("pay") lemma; with `S` the uncovered part of the domain it is a "remaining"
criterion. -/
def StepOn (D : α → Prop) (W : α → ℕ) (Q : α → Prop) (S : α → Prop) : Prop :=
  ∀ b, S b → Below D W Q b → Q b

section Induction

variable {D : α → Prop} {W : α → ℕ} {Q : α → Prop}

/-- (4a) Strong induction on an arbitrary rank. -/
theorem all_of_step (step : StepOn D W Q D) : ∀ b, D b → Q b := by
  have key : ∀ k b, W b = k → D b → Q b := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro b hk hb
      exact step b hb (fun c hc lt => ih (W c) (by omega) c rfl hc)
  exact fun b hb => key (W b) b rfl hb

/-- (4a) The full criterion is equivalent to the goal on the whole domain. -/
theorem stepOn_domain_iff : StepOn D W Q D ↔ ∀ b, D b → Q b :=
  ⟨all_of_step, fun all b hb _ => all b hb⟩

/-- The truth of the *full* criterion does not depend on the rank.  Only criteria restricted to a
proper subset can depend on it; compare `TriplingRankWall.all_uniform_iff_all_meet`. -/
theorem stepOn_domain_rank_irrelevant (V : α → ℕ) : StepOn D W Q D ↔ StepOn D V Q D :=
  stepOn_domain_iff.trans stepOn_domain_iff.symm

end Induction

section Refinement

variable {D : α → Prop} {W : α → ℕ} {Q : α → Prop}

/-- A criterion on a larger set gives the criterion on a smaller one. -/
theorem StepOn.mono {S T : α → Prop} (sub : ∀ b, S b → T b) (step : StepOn D W Q T) :
    StepOn D W Q S :=
  fun b hs below => step b (sub b hs) below

/-- (4b) Criteria on two sets are exactly a criterion on their union. -/
theorem stepOn_or {S T : α → Prop} :
    StepOn D W Q (fun b => S b ∨ T b) ↔ StepOn D W Q S ∧ StepOn D W Q T :=
  ⟨fun step => ⟨fun b hs => step b (Or.inl hs), fun b ht => step b (Or.inr ht)⟩,
    fun step b h below => h.elim (fun hs => step.1 b hs below) (fun ht => step.2 b ht below)⟩

/-- (4b) Criteria on a family of sets are exactly a criterion on its union. -/
theorem stepOn_exists {ι : Sort*} {C : ι → α → Prop} :
    StepOn D W Q (fun b => ∃ i, C i b) ↔ ∀ i, StepOn D W Q (C i) :=
  ⟨fun step i b hc => step b ⟨i, hc⟩,
    fun step b h below => h.elim (fun i hc => step i b hc below)⟩

/-- (4b) Refinement: a paid set may be removed from any criterion.  This is the body of every
`remaining_iff`. -/
theorem stepOn_iff_of_paid {C R : α → Prop} (paid : StepOn D W Q C) :
    StepOn D W Q R ↔ StepOn D W Q (fun b => R b ∧ ¬ C b) := by
  constructor
  · exact fun step b h below => step b h.1 below
  · intro step b hr below
    by_cases hc : C b
    · exact paid b hc below
    · exact step b ⟨hr, hc⟩ below

/-- (4b) The reduction theorem: once `C` is paid, the goal on the whole domain is equivalent to
the criterion on the part of the domain outside `C`. -/
theorem all_iff_stepOn_compl {C : α → Prop} (paid : StepOn D W Q C) :
    (∀ b, D b → Q b) ↔ StepOn D W Q (fun b => D b ∧ ¬ C b) :=
  (stepOn_domain_iff (W := W)).symm.trans (stepOn_iff_of_paid paid)

/-- (4b) Composition: two independently proved payments at the same rank compose. -/
theorem all_iff_stepOn_compl_two {C₁ C₂ : α → Prop} (paid₁ : StepOn D W Q C₁)
    (paid₂ : StepOn D W Q C₂) :
    (∀ b, D b → Q b) ↔ StepOn D W Q (fun b => D b ∧ ¬ C₁ b ∧ ¬ C₂ b) := by
  refine (all_iff_stepOn_compl (stepOn_or.mpr ⟨paid₁, paid₂⟩)).trans ⟨?_, ?_⟩
  · intro step b h below
    exact step b ⟨h.1, fun h' => h'.elim h.2.1 h.2.2⟩ below
  · intro step b h below
    exact step b ⟨h.1, fun h' => h.2 (Or.inl h'), fun h' => h.2 (Or.inr h')⟩ below

/-- (4b) Composition for a list of payments: the remaining set is "in no paid set".  This is what
a `by_cases h : XCovered b` ladder proves by hand. -/
theorem all_iff_stepOn_list {L : List (α → Prop)} (paid : ∀ C ∈ L, StepOn D W Q C) :
    (∀ b, D b → Q b) ↔ StepOn D W Q (fun b => D b ∧ ∀ C ∈ L, ¬ C b) := by
  have union : StepOn D W Q (fun b => ∃ C, C ∈ L ∧ C b) := by
    intro b h below
    obtain ⟨C, hC, hc⟩ := h
    exact paid C hC b hc below
  refine (all_iff_stepOn_compl union).trans ⟨?_, ?_⟩
  · intro step b h below
    exact step b ⟨h.1, fun h' => h'.elim (fun C hC => h.2 C hC.1 hC.2)⟩ below
  · intro step b h below
    exact step b ⟨h.1, fun C hC hc => h.2 ⟨C, hC, hc⟩⟩ below

/-- Appending two lists of payments intersects the remaining sets. -/
theorem remaining_append {L₁ L₂ : List (α → Prop)} (b : α) :
    (∀ C ∈ L₁ ++ L₂, ¬ C b) ↔ (∀ C ∈ L₁, ¬ C b) ∧ (∀ C ∈ L₂, ¬ C b) := by
  constructor
  · exact fun h => ⟨fun C hC => h C (List.mem_append.mpr (Or.inl hC)),
      fun C hC => h C (List.mem_append.mpr (Or.inr hC))⟩
  · exact fun h C hC => (List.mem_append.mp hC).elim (h.1 C) (h.2 C)

/-- (4b) Helper restriction: when the domain outside `R` is paid, a rank-induction hypothesis over
the residual domain `D ∧ R` already gives the full one.  Generalises
`TriplingNineStackedThreeRankChange.below_of_bottomBelow`. -/
theorem below_of_below_residual {R : α → Prop} (paid : StepOn D W Q (fun b => D b ∧ ¬ R b))
    {b : α} (below : Below (fun c => D c ∧ R c) W Q b) : Below D W Q b := by
  have key : ∀ k c, W c = k → D c → W c < W b → Q c := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro c hk hc lt
      by_cases hr : R c
      · exact below c ⟨hc, hr⟩ lt
      · exact paid c ⟨hc, hr⟩ (fun d hd ltd => ih (W d) (by omega) d rfl hd (by omega))
  exact fun c hc lt => key (W c) c rfl hc lt

/-- (4b) A refinement is a restriction of the domain: after paying the domain outside `R`, the
remaining criterion is the *full* criterion of the smaller problem with domain `D ∧ R`.  So the
result of a refinement is again an instance of the same structure. -/
theorem stepOn_iff_residual_domain {R : α → Prop} (paid : StepOn D W Q (fun b => D b ∧ ¬ R b)) :
    StepOn D W Q (fun b => D b ∧ R b) ↔
      StepOn (fun c => D c ∧ R c) W Q (fun c => D c ∧ R c) :=
  ⟨fun step b hb below => step b hb (below_of_below_residual paid below),
    fun step b hb below => step b hb (fun c hc lt => below c hc.1 lt)⟩

end Refinement

section Transfer

variable {D : α → Prop} {Q : α → Prop}

/-- (4c) Transfer of the rank-induction hypothesis at one point: if every helper that is below `b`
at the old rank `W` is still below `b` at the new rank `V`, the new hypothesis gives the old. -/
theorem Below.transfer {V W : α → ℕ} {b : α} (keep : ∀ c, D c → W c < W b → V c < V b)
    (below : Below D V Q b) : Below D W Q b :=
  fun c hc lt => below c hc (keep c hc lt)

/-- (4c) Transfer of a payment: a set paid at rank `W` is paid at rank `V` as soon as its own
helpers stay below.  Nothing is asked of `V` away from the paid set and its helpers. -/
theorem StepOn.transfer {V W : α → ℕ} {S : α → Prop}
    (keep : ∀ b, S b → ∀ c, D c → W c < W b → V c < V b) (paid : StepOn D W Q S) :
    StepOn D V Q S :=
  fun b hs below => paid b hs (Below.transfer (keep b hs) below)

/-- (4c) The "cap / fixed" instance used by every tower rank `if cheap b then W b else K * W b`:
`V ≤ M * W` on the domain and `V = M * W` at the caller.  Compare `prior_below`,
`below_preserved`, `inherits` and the hypotheses `cap`, `fixed` of
`TriplingNineStackedThreeRankChange.agreement_of_rank_change`. -/
theorem Below.of_cap_fixed {V W : α → ℕ} {M : ℕ} {b : α} (positive : 0 < M)
    (cap : ∀ c, D c → V c ≤ M * W c) (fixed : V b = M * W b) (below : Below D V Q b) :
    Below D W Q b := by
  refine Below.transfer (fun c hc lt => ?_) below
  calc V c ≤ M * W c := cap c hc
    _ < M * W b := Nat.mul_lt_mul_of_pos_left lt positive
    _ = V b := fixed.symm

/-- (4c) The ratio instance; compare `ThreeRankTransfers.below_of_ratio`. -/
theorem Below.of_ratio {V W : α → ℕ} {p q : ℕ} {b : α} (hp : 0 < p) (hb : p * W b ≤ q * V b)
    (hc : ∀ c, D c → q * V c ≤ p * W c) (below : Below D V Q b) : Below D W Q b := by
  refine Below.transfer (fun c hcD lt => ?_) below
  have h1 : p * W c < p * W b := Nat.mul_lt_mul_of_pos_left lt hp
  have h2 : q * V c < q * V b := lt_of_le_of_lt (hc c hcD) (lt_of_lt_of_le h1 hb)
  exact Nat.lt_of_mul_lt_mul_left h2

/-- (4c) An order-preserving and order-reflecting reparametrisation changes nothing. -/
theorem below_comp_iff {W : α → ℕ} {f : ℕ → ℕ} (hf : ∀ x y, f x < f y ↔ x < y) (b : α) :
    Below D (fun c => f (W c)) Q b ↔ Below D W Q b :=
  ⟨fun below c hc lt => below c hc ((hf _ _).mpr lt),
    fun below c hc lt => below c hc ((hf _ _).mp lt)⟩

/-- (4c) Raising the rank on a paid set: if the two ranks agree off `S`, `S` is paid at `W`, and
the caller is not cheaper at `V`, then the hypothesis at `V` gives the hypothesis at `W`.
Compare `TwoHelperRankReplay.old_below` and `RepricingEquivalence.off_budget`. -/
theorem Below.of_raise {V W : α → ℕ} {S : α → Prop} (same : ∀ c, D c → ¬ S c → V c = W c)
    (paid : StepOn D W Q (fun c => D c ∧ S c)) {b : α} (leb : W b ≤ V b)
    (below : Below D V Q b) : Below D W Q b := by
  have key : ∀ k c, W c = k → D c → W c < W b → Q c := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro c hk hc lt
      by_cases hs : S c
      · exact paid c ⟨hc, hs⟩ (fun d hd ltd => ih (W d) (by omega) d rfl hd (by omega))
      · exact below c hc (by have := same c hc hs; omega)
  exact fun c hc lt => key (W c) c rfl hc lt

/-- (4c) Raising the rank on a paid set does not change the remaining criterion.  Compare
`TwoHelperRankReplay.residual_iff`. -/
theorem stepOn_raise_iff {V W : α → ℕ} {S R : α → Prop} (grows : ∀ c, W c ≤ V c)
    (same : ∀ c, ¬ S c → V c = W c) (paid : StepOn D W Q S) :
    StepOn D W Q R ↔ StepOn D V Q (fun b => R b ∧ ¬ S b) := by
  constructor
  · intro step b h below
    exact step b h.1 (Below.of_raise (S := S) (fun c _ => same c)
      (paid.mono (fun c hc => hc.2)) (grows b) below)
  · intro step b hr below
    by_cases hs : S b
    · exact paid b hs below
    · refine step b ⟨hr, hs⟩ (fun c hc lt => below c hc ?_)
      have h1 := same b hs
      have h2 := grows c
      omega

/-- (4c) Pointwise form of the previous lemma: at a caller whose rank is unchanged the two
rank-induction hypotheses are equivalent.  Compare `TwoHelperRankReplay.unchanged_iff`. -/
theorem below_raise_iff {V W : α → ℕ} {S : α → Prop} (grows : ∀ c, D c → W c ≤ V c)
    (same : ∀ c, D c → ¬ S c → V c = W c) (paid : StepOn D W Q (fun c => D c ∧ S c)) {b : α}
    (eqb : V b = W b) : Below D W Q b ↔ Below D V Q b :=
  ⟨fun below => Below.transfer (fun c hc lt => by have := grows c hc; omega) below,
    fun below => Below.of_raise same paid (by omega) below⟩

/-- (4c) Repricing: an arbitrary (not necessarily monotone) change of rank confined to a set `S`
that is paid at *both* ranks changes no rank-induction hypothesis off `S`.  The proof compares
both ranks with their pointwise maximum.  Compare `RepricingEquivalence.off_budget`. -/
theorem below_reprice_iff {V W : α → ℕ} {S : α → Prop} (same : ∀ c, ¬ S c → V c = W c)
    (prior : StepOn D W Q S) (later : StepOn D V Q S) {b : α} (off : ¬ S b) :
    Below D W Q b ↔ Below D V Q b := by
  have hW : Below D W Q b ↔ Below D (fun c => max (W c) (V c)) Q b :=
    below_raise_iff (S := S) (fun c _ => Nat.le_max_left _ _)
      (fun c _ hs => Nat.max_eq_left (Nat.le_of_eq (same c hs)))
      (prior.mono (fun c hc => hc.2)) (Nat.max_eq_left (Nat.le_of_eq (same b off)))
  have hV : Below D V Q b ↔ Below D (fun c => max (W c) (V c)) Q b :=
    below_raise_iff (S := S) (fun c _ => Nat.le_max_right _ _)
      (fun c _ hs => Nat.max_eq_right (Nat.le_of_eq (same c hs).symm))
      (later.mono (fun c hc => hc.2)) (Nat.max_eq_right (Nat.le_of_eq (same b off).symm))
  exact hW.trans hV.symm

/-- (4c) Repricing does not change any criterion.  Compare `RepricingEquivalence.callback`. -/
theorem stepOn_reprice_iff {V W : α → ℕ} {S R : α → Prop} (same : ∀ c, ¬ S c → V c = W c)
    (prior : StepOn D W Q S) (later : StepOn D V Q S) : StepOn D W Q R ↔ StepOn D V Q R := by
  constructor
  · intro step b hr below
    by_cases hs : S b
    · exact later b hs below
    · exact step b hr ((below_reprice_iff same prior later hs).mpr below)
  · intro step b hr below
    by_cases hs : S b
    · exact prior b hs below
    · exact step b hr ((below_reprice_iff same prior later hs).mp below)

/-- (4c) Discounting: lower the rank of some points, where each lowered point `c` carries a
certificate that it can be settled from helpers whose *old* rank is below its *new* rank.  Then the
step at every point is unchanged.  No induction is needed.  This is the common content of
`Row314PrepaidRank.step_iff` and `Row314CertifiedBudgetRank.step_iff`. -/
theorem discount_step_iff {W W' : α → ℕ} {b : α} (le : ∀ c, D c → W' c ≤ W c)
    (leb : W' b ≤ W b)
    (cert : ∀ c, D c → W' c < W c → (∀ d, D d → W d < W' c → Q d) → Q c)
    (certb : W' b < W b → (∀ d, D d → W d < W' b → Q d) → Q b) :
    (Below D W Q b → Q b) ↔ (Below D W' Q b → Q b) := by
  constructor
  · intro step below
    by_cases low : W' b < W b
    · exact certb low (fun d hd lt => below d hd (by have := le d hd; omega))
    · exact step (fun c hc lt => below c hc (by have := le c hc; omega))
  · intro step below
    refine step (fun c hc lt => ?_)
    by_cases low : W' c < W c
    · exact cert c hc low (fun d hd ltd => below d hd (by omega))
    · exact below c hc (by have := le c hc; omega)

/-- (4c) Discounting does not change any criterion. -/
theorem stepOn_discount_iff {W W' : α → ℕ} {R : α → Prop} (le : ∀ c, W' c ≤ W c)
    (cert : ∀ c, W' c < W c → (∀ d, D d → W d < W' c → Q d) → Q c) :
    StepOn D W Q R ↔ StepOn D W' Q R :=
  ⟨fun step b hr =>
      (discount_step_iff (fun c _ => le c) (le b) (fun c _ => cert c) (cert b)).mp (step b hr),
    fun step b hr =>
      (discount_step_iff (fun c _ => le c) (le b) (fun c _ => cert c) (cert b)).mpr (step b hr)⟩

/-- (4c) Counterexample pattern: payments proved at two *different* ranks do not compose, and a
payment does not survive an arbitrary change of rank.  On `Bool` with the unprovable goal `False`,
`{true}` is paid at the rank `false < true` and `{false}` is paid at the rank `true < false`
(each uses the other point as its helper); the two sets cover everything, yet the goal fails,
and `{true}` is not paid at the second rank. -/
theorem no_mixed_rank_union :
    ∃ (W V : Bool → ℕ) (Q : Bool → Prop),
      StepOn (fun _ => True) W Q (fun b => b = true) ∧
      StepOn (fun _ => True) V Q (fun b => b = false) ∧
      (∀ b : Bool, b = true ∨ b = false) ∧
      ¬ StepOn (fun _ => True) V Q (fun b => b = true) ∧
      ¬ ∀ b : Bool, Q b := by
  refine ⟨fun b => if b = true then 1 else 0, fun b => if b = true then 0 else 1,
    fun _ => False, ?_, ?_, ?_, ?_, ?_⟩
  · intro b hb below
    have hb' : b = true := hb
    subst hb'
    exact below false trivial (by decide)
  · intro b hb below
    have hb' : b = false := hb
    subst hb'
    exact below true trivial (by decide)
  · intro b
    cases b <;> simp
  · intro step
    exact step true rfl (fun c _ lt => by cases c <;> simp at lt)
  · intro all
    exact all true

end Transfer

section Labels

/-- (4d) A coverage certificate that is uniform in the label and in the rank: for every admissible
label `P` and every admissible rank `W`, the set `C` is paid.  With
`Inv P = ∀ n, P n ↔ P (shortcutStep n)` and `Compat = TriplingRaisedWeightCompatible` this is the
common statement of the `triplingAgreement_of_*Covered` theorems. -/
def Pays {ι : Sort*} (Inv : ι → Prop) (Compat : (α → ℕ) → Prop) (D : α → Prop)
    (Q : ι → α → Prop) (C : α → Prop) : Prop :=
  ∀ P, Inv P → ∀ W, Compat W → StepOn D W (Q P) C

variable {ι : Sort*} {Inv : ι → Prop} {Compat : (α → ℕ) → Prop} {D : α → Prop}
  {Q : ι → α → Prop}

theorem Pays.or {C₁ C₂ : α → Prop} (p₁ : Pays Inv Compat D Q C₁) (p₂ : Pays Inv Compat D Q C₂) :
    Pays Inv Compat D Q (fun b => C₁ b ∨ C₂ b) :=
  fun P inv W compat => stepOn_or.mpr ⟨p₁ P inv W compat, p₂ P inv W compat⟩

theorem Pays.exists {κ : Sort*} {C : κ → α → Prop} (p : ∀ i, Pays Inv Compat D Q (C i)) :
    Pays Inv Compat D Q (fun b => ∃ i, C i b) :=
  fun P inv W compat => stepOn_exists.mpr (fun i => p i P inv W compat)

theorem Pays.mono {C C' : α → Prop} (sub : ∀ b, C' b → C b) (p : Pays Inv Compat D Q C) :
    Pays Inv Compat D Q C' :=
  fun P inv W compat => (p P inv W compat).mono sub

/-- (4d) The agreement-closure lemma: generalises `triplingAgreement_of_compatibleComplement`. -/
theorem agreement_of_complement {C : α → Prop} (pays : Pays Inv Compat D Q C) {P : ι}
    (inv : Inv P) {W : α → ℕ} (compat : Compat W)
    (rest : StepOn D W (Q P) (fun b => D b ∧ ¬ C b)) : ∀ b, D b → Q P b :=
  (all_iff_stepOn_compl (pays P inv W compat)).mpr rest

/-- (4d) The corresponding equivalence, for one label. -/
theorem agreement_iff_complement {C : α → Prop} (pays : Pays Inv Compat D Q C) {P : ι}
    (inv : Inv P) {W : α → ℕ} (compat : Compat W) :
    (∀ b, D b → Q P b) ↔ StepOn D W (Q P) (fun b => D b ∧ ¬ C b) :=
  all_iff_stepOn_compl (pays P inv W compat)

/-- (4d) The label-uniform equivalence (the shape of
`OneFamilyResidual.collatz_iff_stepOn_residual`). -/
theorem uniform_agreement_iff_complement {C : α → Prop} (pays : Pays Inv Compat D Q C)
    {W : α → ℕ} (compat : Compat W) :
    (∀ P, Inv P → ∀ b, D b → Q P b) ↔
      ∀ P, Inv P → StepOn D W (Q P) (fun b => D b ∧ ¬ C b) :=
  ⟨fun all P inv => (agreement_iff_complement pays inv compat).mp (all P inv),
    fun rest P inv => (agreement_iff_complement pays inv compat).mpr (rest P inv)⟩

end Labels

/-! ## Instances: ledger statements in their published shapes

The hypotheses below are written as in the cited ledger theorems, with the ledger's abbreviations
`TriplingAgreementBelowWith` and `Q` unfolded.  Each is closed by one application of the generic
layer. -/

section Instances

/-- The ledger's `TriplingAgreementBelowWith W P b` is `Below` for the tripling instance. -/
theorem below_tripling_iff (W : ℕ → ℕ) (P : ℕ → Prop) (b : ℕ) :
    Below (fun c => 0 < c ∧ c % 9 = 1) W (fun c => P c ↔ P (9 * c - 1)) b ↔
      ∀ c : ℕ, 0 < c → c % 9 = 1 → W c < W b → (P c ↔ P (9 * c - 1)) :=
  ⟨fun h c pc ac lt => h c ⟨pc, ac⟩ lt, fun h c hc lt => h c hc.1 hc.2 lt⟩

/-- `TriplingLowClockRank.agreement_of_rank_step` (TriplingLowClockRank.lean:66). -/
theorem tripling_agreement_of_rank_step {P : ℕ → Prop} {V : ℕ → ℕ}
    (step : ∀ b, 0 < b → b % 9 = 1 →
      (∀ c : ℕ, 0 < c → c % 9 = 1 → V c < V b → (P c ↔ P (9 * c - 1))) →
      (P b ↔ P (9 * b - 1)))
    {b : ℕ} (hb : 0 < b) (hb9 : b % 9 = 1) : P b ↔ P (9 * b - 1) :=
  all_of_step (D := fun c => 0 < c ∧ c % 9 = 1) (W := V) (Q := fun c => P c ↔ P (9 * c - 1))
    (fun b hb below => step b hb.1 hb.2 ((below_tripling_iff V P b).mp below)) b ⟨hb, hb9⟩

/-- The shape of `triplingAgreement_of_compatibleComplement` (TriplingRevisedRank.lean:3392), for
an arbitrary covered set `C` with its coverage lemma `cov`. -/
theorem tripling_agreement_of_complement {P : ℕ → Prop} {W : ℕ → ℕ} {C : ℕ → Prop}
    (cov : ∀ b, 0 < b → b % 9 = 1 → C b →
      (∀ c : ℕ, 0 < c → c % 9 = 1 → W c < W b → (P c ↔ P (9 * c - 1))) →
      (P b ↔ P (9 * b - 1)))
    (hs : ∀ b, 0 < b → b % 9 = 1 → ¬ C b →
      (∀ c : ℕ, 0 < c → c % 9 = 1 → W c < W b → (P c ↔ P (9 * c - 1))) →
      (P b ↔ P (9 * b - 1)))
    {b : ℕ} (hb : 0 < b) (hb9 : b % 9 = 1) : P b ↔ P (9 * b - 1) :=
  (all_iff_stepOn_compl (D := fun c => 0 < c ∧ c % 9 = 1) (W := W)
      (Q := fun c => P c ↔ P (9 * c - 1)) (C := fun b => (0 < b ∧ b % 9 = 1) ∧ C b)
      (fun b hc below => cov b hc.1.1 hc.1.2 hc.2 ((below_tripling_iff W P b).mp below))).mpr
    (fun b h below =>
      hs b h.1.1 h.1.2 (fun hc => h.2 ⟨h.1, hc⟩) ((below_tripling_iff W P b).mp below))
    b ⟨hb, hb9⟩

/-- `TwoHelperRankReplay.residual_iff` (TwoHelperRankReplay.lean), statement as published. -/
theorem tripling_residual_iff {P S G : ℕ → Prop} {W V : ℕ → ℕ}
    (grows : ∀ n, W n ≤ V n) (same : ∀ n, ¬ S n → V n = W n)
    (covered : ∀ n, S n →
      (∀ c : ℕ, 0 < c → c % 9 = 1 → W c < W n → (P c ↔ P (9 * c - 1))) →
      (P n ↔ P (9 * n - 1))) :
    (∀ n, G n →
        (∀ c : ℕ, 0 < c → c % 9 = 1 → W c < W n → (P c ↔ P (9 * c - 1))) →
        (P n ↔ P (9 * n - 1))) ↔
      (∀ n, G n → ¬ S n →
        (∀ c : ℕ, 0 < c → c % 9 = 1 → V c < V n → (P c ↔ P (9 * c - 1))) →
        (P n ↔ P (9 * n - 1))) := by
  have paid : StepOn (fun c => 0 < c ∧ c % 9 = 1) W (fun c => P c ↔ P (9 * c - 1)) S :=
    fun n hs below => covered n hs ((below_tripling_iff W P n).mp below)
  have key := stepOn_raise_iff (R := G) grows same paid
  constructor
  · intro h n gn sn below
    exact key.mp (fun b hg bel => h b hg ((below_tripling_iff W P b).mp bel)) n ⟨gn, sn⟩
      ((below_tripling_iff V P n).mpr below)
  · intro h n gn below
    exact key.mpr (fun b hg bel => h b hg.1 hg.2 ((below_tripling_iff V P b).mp bel)) n gn
      ((below_tripling_iff W P n).mpr below)

/-- The shape of `Row314PrepaidRank.step_iff` (Row314PrepaidRank.lean:49): the prepaid rank
`if b ≤ W b ∧ Cert b then b else W b`, where `Cert b` supplies the goal at `b` from the goal at
all valid `c` with `W c < b`. -/
theorem tripling_prepaid_step_iff {P : ℕ → Prop} (W : ℕ → ℕ) (Cert : ℕ → Prop)
    [DecidablePred Cert]
    (cert : ∀ b, Cert b →
      (∀ c : ℕ, 0 < c → c % 9 = 1 → W c < b → (P c ↔ P (9 * c - 1))) → (P b ↔ P (9 * b - 1)))
    (b : ℕ) :
    ((∀ c : ℕ, 0 < c → c % 9 = 1 → W c < W b → (P c ↔ P (9 * c - 1))) →
        (P b ↔ P (9 * b - 1))) ↔
      ((∀ c : ℕ, 0 < c → c % 9 = 1 →
          (if c ≤ W c ∧ Cert c then c else W c) < (if b ≤ W b ∧ Cert b then b else W b) →
          (P c ↔ P (9 * c - 1))) → (P b ↔ P (9 * b - 1))) := by
  have le : ∀ c, (if c ≤ W c ∧ Cert c then c else W c) ≤ W c := by
    intro c
    by_cases h : c ≤ W c ∧ Cert c
    · rw [ite_eq_left h]
      exact h.1
    · rw [ite_eq_right h]
  have cert' : ∀ c, (if c ≤ W c ∧ Cert c then c else W c) < W c →
      (∀ d, (0 < d ∧ d % 9 = 1) → W d < (if c ≤ W c ∧ Cert c then c else W c) →
        (P d ↔ P (9 * d - 1))) → (P c ↔ P (9 * c - 1)) := by
    intro c low helpers
    by_cases h : c ≤ W c ∧ Cert c
    · rw [ite_eq_left h] at helpers
      exact cert c h.2 (fun d pd ad lt => helpers d ⟨pd, ad⟩ lt)
    · rw [ite_eq_right h] at low
      omega
  have key := discount_step_iff (D := fun c => 0 < c ∧ c % 9 = 1)
    (Q := fun c => P c ↔ P (9 * c - 1)) (W := W)
    (W' := fun c => if c ≤ W c ∧ Cert c then c else W c) (b := b)
    (fun c _ => le c) (le b) (fun c _ => cert' c) (cert' b)
  constructor
  · intro step below
    exact key.mp (fun bel => step ((below_tripling_iff W P b).mp bel))
      (fun c hc lt => below c hc.1 hc.2 lt)
  · intro step below
    exact key.mpr (fun bel => step (fun c pc ac lt => bel c ⟨pc, ac⟩ lt))
      ((below_tripling_iff W P b).mpr below)

/-- The shape of `Row314CertifiedBudgetRank.step_iff` (Row314CertifiedBudgetRank.lean:77): the
budget rank `if Disc b then 2 * B b else 2 * W b + 1`, where `B b ≤ W b` and `Disc b` supplies the
goal at `b` from the goal at all valid `y` with `W y < B b`.  It is the discount lemma applied
to the reparametrised old rank `2 * W + 1`. -/
theorem tripling_budget_step_iff {P : ℕ → Prop} (W B : ℕ → ℕ) (Disc : ℕ → Prop)
    [DecidablePred Disc] (least : ∀ c, B c ≤ W c)
    (cert : ∀ c, Disc c →
      (∀ y : ℕ, 0 < y → y % 9 = 1 → W y < B c → (P y ↔ P (9 * y - 1))) → (P c ↔ P (9 * c - 1)))
    (b : ℕ) :
    ((∀ c : ℕ, 0 < c → c % 9 = 1 → W c < W b → (P c ↔ P (9 * c - 1))) →
        (P b ↔ P (9 * b - 1))) ↔
      ((∀ c : ℕ, 0 < c → c % 9 = 1 →
          (if Disc c then 2 * B c else 2 * W c + 1) <
            (if Disc b then 2 * B b else 2 * W b + 1) →
          (P c ↔ P (9 * c - 1))) → (P b ↔ P (9 * b - 1))) := by
  have le : ∀ c, (if Disc c then 2 * B c else 2 * W c + 1) ≤ 2 * W c + 1 := by
    intro c
    by_cases h : Disc c
    · rw [ite_eq_left h]
      have := least c
      omega
    · rw [ite_eq_right h]
  have cert' : ∀ c, (if Disc c then 2 * B c else 2 * W c + 1) < 2 * W c + 1 →
      (∀ d, (0 < d ∧ d % 9 = 1) → 2 * W d + 1 < (if Disc c then 2 * B c else 2 * W c + 1) →
        (P d ↔ P (9 * d - 1))) → (P c ↔ P (9 * c - 1)) := by
    intro c low helpers
    by_cases h : Disc c
    · rw [ite_eq_left h] at helpers
      exact cert c h (fun y py ay lt => helpers y ⟨py, ay⟩ (by omega))
    · rw [ite_eq_right h] at low
      omega
  have key := discount_step_iff (D := fun c => 0 < c ∧ c % 9 = 1)
    (Q := fun c => P c ↔ P (9 * c - 1)) (W := fun c => 2 * W c + 1)
    (W' := fun c => if Disc c then 2 * B c else 2 * W c + 1) (b := b)
    (fun c _ => le c) (le b) (fun c _ => cert' c) (cert' b)
  have scale := below_comp_iff (D := fun c => 0 < c ∧ c % 9 = 1)
    (Q := fun c => P c ↔ P (9 * c - 1)) (W := W) (f := fun x => 2 * x + 1)
    (fun x y => by show 2 * x + 1 < 2 * y + 1 ↔ x < y; omega) b
  constructor
  · intro step below
    exact key.mp (fun bel => step ((below_tripling_iff W P b).mp (scale.mp bel)))
      (fun c hc lt => below c hc.1 hc.2 lt)
  · intro step below
    exact key.mpr (fun bel => step (fun c pc ac lt => bel c ⟨pc, ac⟩ lt))
      (scale.mpr ((below_tripling_iff W P b).mpr below))

end Instances

end CollatzConjecture.RankCriterion

#print axioms CollatzConjecture.RankCriterion.all_of_step
#print axioms CollatzConjecture.RankCriterion.stepOn_domain_iff
#print axioms CollatzConjecture.RankCriterion.stepOn_or
#print axioms CollatzConjecture.RankCriterion.stepOn_exists
#print axioms CollatzConjecture.RankCriterion.stepOn_iff_of_paid
#print axioms CollatzConjecture.RankCriterion.all_iff_stepOn_compl
#print axioms CollatzConjecture.RankCriterion.all_iff_stepOn_compl_two
#print axioms CollatzConjecture.RankCriterion.all_iff_stepOn_list
#print axioms CollatzConjecture.RankCriterion.below_of_below_residual
#print axioms CollatzConjecture.RankCriterion.stepOn_iff_residual_domain
#print axioms CollatzConjecture.RankCriterion.StepOn.transfer
#print axioms CollatzConjecture.RankCriterion.Below.of_cap_fixed
#print axioms CollatzConjecture.RankCriterion.Below.of_ratio
#print axioms CollatzConjecture.RankCriterion.below_comp_iff
#print axioms CollatzConjecture.RankCriterion.Below.of_raise
#print axioms CollatzConjecture.RankCriterion.stepOn_raise_iff
#print axioms CollatzConjecture.RankCriterion.discount_step_iff
#print axioms CollatzConjecture.RankCriterion.stepOn_discount_iff
#print axioms CollatzConjecture.RankCriterion.no_mixed_rank_union
#print axioms CollatzConjecture.RankCriterion.Pays.or
#print axioms CollatzConjecture.RankCriterion.Pays.exists
#print axioms CollatzConjecture.RankCriterion.agreement_of_complement
#print axioms CollatzConjecture.RankCriterion.uniform_agreement_iff_complement
#print axioms CollatzConjecture.RankCriterion.tripling_agreement_of_rank_step
#print axioms CollatzConjecture.RankCriterion.tripling_agreement_of_complement
#print axioms CollatzConjecture.RankCriterion.tripling_residual_iff
#print axioms CollatzConjecture.RankCriterion.tripling_prepaid_step_iff
#print axioms CollatzConjecture.RankCriterion.below_raise_iff
#print axioms CollatzConjecture.RankCriterion.below_reprice_iff
#print axioms CollatzConjecture.RankCriterion.stepOn_reprice_iff
#print axioms CollatzConjecture.RankCriterion.tripling_budget_step_iff
