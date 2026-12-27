import Collatz.Community.Ledger.Row314FiniteFusionObstruction
import Collatz.Community.Ledger.Row314OriginalTariffShapes

namespace CollatzConjecture.Row314SuccessorTieBreak
open Row314CommonRank (Below parent)
open Row314ResidualBuyerRank (Live rank Source)
open Row314ExternalBudget (previous)
open Row314PrepaidFrontier (old)
open Row314CertifiedBudgetRank (Supports)
open ThreeLowPairRank (Q)
open Row314Ray40ThreeGates (chain)
open Row314Ray40Expanded (caller)
open ThreeHeightSixGateCertificates (value)
open Row314FiniteFusionObstruction (PurchasedAt FundedAt RemainingAt FailedAt failed_iff_source)
open private remaining_iff_no_failure from Collatz.Community.Ledger.Row314FiniteFusionObstruction
open private equal_previous_of_tied from Collatz.Community.Ledger.Row314OriginalTariffShapes
open private invariant from Collatz.Community.Ledger.ThreeRow303Closed

noncomputable def tieCost (μ : ℕ → ℕ) (c : ℕ) : ℕ :=
  min (μ c) (2*rank c)

/-- The exact successor proposed in the rank-equal tie-break note. -/
noncomputable def price (μ : ℕ → ℕ) (c : ℕ) : ℕ :=
  rank c^2 + tieCost μ c

def Tie (μ : ℕ → ℕ) (c b : ℕ) : Prop :=
  rank c = rank b ∧ tieCost μ c < tieCost μ b

theorem price_block (μ : ℕ → ℕ) (c : ℕ) :
    rank c^2 ≤ price μ c ∧ price μ c < (rank c+1)^2 := by
  have clip : tieCost μ c ≤ 2*rank c := min_le_right _ _
  unfold price
  constructor
  · omega
  · nlinarith

theorem replay (μ : ℕ → ℕ) (c b : ℕ) (edge : rank c<rank b) :
    price μ c<price μ b := by
  have next : (rank c+1)^2≤(rank b)^2 :=
    Nat.pow_le_pow_left (Nat.succ_le_of_lt edge) 2
  exact (price_block μ c).2.trans_le (next.trans (price_block μ b).1)

theorem edge_iff (μ : ℕ → ℕ) (c b : ℕ) :
    price μ c < price μ b ↔ rank c < rank b ∨ Tie μ c b := by
  constructor
  · intro fresh
    rcases lt_trichotomy (rank c) (rank b) with prior | tied | reverse
    · exact .inl prior
    · refine .inr ⟨tied, ?_⟩
      unfold price at fresh
      rw [tied] at fresh
      omega
    · exact (lt_asymm fresh (replay μ b c reverse)).elim
  · rintro (oldFee | ⟨tied, clip⟩)
    · exact replay μ c b oldFee
    · unfold price
      rw [tied]
      omega

theorem new_edge_iff (μ : ℕ → ℕ) (c b : ℕ) :
    (price μ c < price μ b ∧ ¬rank c < rank b) ↔ Tie μ c b := by
  constructor
  · rintro ⟨fresh, denied⟩
    exact ((edge_iff μ c b).mp fresh).resolve_left denied
  · intro tied
    exact ⟨(edge_iff μ c b).mpr (.inr tied), not_lt_of_ge tied.1.ge⟩

/-- A new request for the physical tie-break needs equal previous price
    and a strictly smaller physical address. -/
theorem physical_tie {b c : ℕ} (buyer : Live b)
    (fresh : price id c < price id b) (denied : ¬rank c < rank b) :
    previous c = previous b ∧ c < b := by
  obtain ⟨tied, clip⟩ := (new_edge_iff id c b).mp ⟨fresh, denied⟩
  refine ⟨equal_previous_of_tied buyer tied, ?_⟩
  by_contra notSmaller
  have order : min b (2*rank b) ≤ min c (2*rank c) :=
    min_le_min (not_lt.mp notSmaller) (by rw [tied])
  exact (not_lt_of_ge order) clip

def TieRequests (μ : ℕ → ℕ) (P : ℕ → Prop) (b : ℕ) : Prop :=
  ∀ c, 0<c → c%9=1 → Tie μ c b → Q P c

theorem below_iff (μ : ℕ → ℕ) (P : ℕ → Prop) (b : ℕ) :
    Below (price μ) P b ↔ Below rank P b ∧ TieRequests μ P b := by
  constructor
  · intro fresh
    exact ⟨fun c pos unit h => fresh c pos unit (replay μ c b h),
      fun c pos unit h => fresh c pos unit ((edge_iff μ c b).mpr (.inr h))⟩
  · rintro ⟨base, ties⟩ c pos unit h
    exact ((edge_iff μ c b).mp h).elim (base c pos unit) (ties c pos unit)

def TiePurchase (μ : ℕ → ℕ) (b : ℕ) : Prop :=
  ∃ c, 0<c ∧ c%9=1 ∧
    ¬Row314ExternalBudget.rank c < Row314ExternalBudget.rank b ∧ Tie μ c b ∧
    ∀ P : ℕ → Prop, (∀ n, P n ↔ P (shortcutStep n)) → Q P c → Q P b

theorem purchased_iff (μ : ℕ → ℕ) (b : ℕ) :
    PurchasedAt (price μ) b ↔ PurchasedAt rank b ∨ TiePurchase μ b := by
  constructor
  · rintro ⟨c, pos, unit, denied, fee, transfer⟩
    rcases (edge_iff μ c b).mp fee with prior | tied
    · exact .inl ⟨c, pos, unit, denied, prior, transfer⟩
    · exact .inr ⟨c, pos, unit, denied, tied, transfer⟩
  · rintro (⟨c, pos, unit, denied, prior, transfer⟩ | ⟨c, pos, unit, denied, tied, transfer⟩)
    · exact ⟨c, pos, unit, denied, replay μ c b prior, transfer⟩
    · exact ⟨c, pos, unit, denied, (edge_iff μ c b).mpr (.inr tied), transfer⟩

theorem funded_iff (μ : ℕ → ℕ) (t : ℕ) :
    FundedAt (price μ) t ↔ ∀ hop ∈ chain.hops,
      rank (value hop.form t) < rank (value caller t) ∨
        Tie μ (value hop.form t) (value caller t) := by
  unfold FundedAt
  simp only [edge_iff]

/-- At a retained live buyer, an old-rank tie forces address equality. -/
theorem same_rank_at_retained_live {b c : ℕ} (buyer : Live b)
    (retained : previous b = old b) (tied : rank c = rank b) : c=b := by
  classical
  have equalFee := equal_previous_of_tied buyer tied
  by_cases same : previous c = old c
  · exact Row314OriginalTariffShapes.live_price_isolated buyer (same.symm.trans (equalFee.trans retained))
  · have prepaid : c ≤ old c ∧ Row314PrepaidRank.Certificate old c := by
      by_contra absent
      apply same
      change Row314PrepaidRank.weight old c = old c
      simp [Row314PrepaidRank.weight, absent]
    have absolute : previous b=c :=
      equalFee.symm.trans (Row314PrepaidRank.at_prepaid prepaid.1 prepaid.2)
    by_cases marked : Thin43Transport.Mark b
    · exact absolute.symm.trans (retained.trans (Thin43Transport.marked marked))
    · have helperLive : Live c := by
        by_contra outside
        have oldSupport : Supports old c (previous b) := by
          rw [absolute]
          exact prepaid.2
        have strict := Row314ResidualBuyerRank.off_source buyer outside
          (Row314OriginalWallet.supports_iff.mpr oldSupport)
        exact (ne_of_lt strict) tied
      have c4 : c%4=2 := by
        have phase := (Row314ResidualBuyerRank.live_facts helperLive).1
        rw [←Nat.mod_mod_of_dvd c (by decide : 4∣576),phase]
      obtain ⟨h, rfl, src⟩ := buyer
      have physical : c=Row314CostedPointed.K*(2^30*parent h) :=
        absolute.symm.trans (retained.trans (Thin43Transport.source_price src marked).2.2)
      have c0 : c%4=0 := by
        rw [physical, show Row314CostedPointed.K*(2^30*parent h) =
            4*(Row314CostedPointed.K*2^28*parent h) by ring]
        exact Nat.mul_mod_right _ _
      omega

/-- The tie-break has exactly the old strict numerical edges at a buyer
    witnessing an actual failure of its original induction callback. -/
theorem failure_edge_iff (μ : ℕ → ℕ) {b c : ℕ} {P : ℕ → Prop}
    (inv : ∀ n, P n ↔ P (shortcutStep n)) (buyer : Live b)
    (base : Below rank P b) (failed : ¬Q P b) :
    price μ c < price μ b ↔ rank c < rank b := by
  constructor
  · intro fresh
    rcases (edge_iff μ c b).mp fresh with oldFee | ⟨tied, clip⟩
    · exact oldFee
    · have same := same_rank_at_retained_live buyer
        (Row314OriginalWallet.failed_retains inv base failed) tied
      subst c
      exact (lt_irrefl _ clip).elim
  · exact replay μ c b

/-- Pointwise dichotomy after recalculating the two actual purchase guards:
    a Source fails with the tie-break precisely where it fails at rank. -/
theorem failed_iff (μ : ℕ → ℕ) {P : ℕ → Prop} {h : ℕ}
    (inv : ∀ n, P n ↔ P (shortcutStep n)) :
    FailedAt (price μ) P h ↔ FailedAt rank P h := by
  rw [failed_iff_source inv, failed_iff_source inv]
  constructor
  · rintro ⟨src, fails⟩
    have buyer : Live (parent h) := ⟨h, rfl, src⟩
    exact ⟨src, fun eq => fails ((Row314OriginalTariffShapes.callback_replay_iff inv buyer (replay μ)).mpr eq)⟩
  · rintro ⟨src, fails⟩
    have buyer : Live (parent h) := ⟨h, rfl, src⟩
    exact ⟨src, fun eq => fails ((Row314OriginalTariffShapes.callback_replay_iff inv buyer (replay μ)).mp eq)⟩

theorem remaining_iff (μ : ℕ → ℕ) {P : ℕ → Prop}
    (inv : ∀ n, P n ↔ P (shortcutStep n)) :
    RemainingAt (price μ) P ↔ Row314Ray40ThreeGates.Remaining P := by
  have prior : RemainingAt rank P ↔ Row314Ray40ThreeGates.Remaining P :=
    Row314FiniteFusionObstruction.remaining_iff_unprotected (marks := []) inv
  rw [←prior]
  simp only [remaining_iff_no_failure, failed_iff μ inv]

theorem open_steps_iff (μ : ℕ → ℕ) :
    (NoNontrivialCycle ∧ NoDivergentOrbit) ↔ RemainingAt (price μ) ReachesOne :=
  Row314Ray40ThreeGates.open_steps_iff.trans (remaining_iff μ invariant).symm

#print axioms price_block
#print axioms replay
#print axioms edge_iff
#print axioms new_edge_iff
#print axioms physical_tie
#print axioms below_iff
#print axioms purchased_iff
#print axioms funded_iff
#print axioms same_rank_at_retained_live
#print axioms failure_edge_iff
#print axioms failed_iff
#print axioms remaining_iff
#print axioms open_steps_iff
end CollatzConjecture.Row314SuccessorTieBreak
