import Collatz.Community.Ledger.Row314Ray40ThreeGates

namespace CollatzConjecture.Row314FiniteFusionObstruction
open Row314CertifiedBudgetRank (Supports weight)
open Row314ResidualBuyerRank (Live Source rank)
open Row314ExternalBudget (previous)
open Row314CommonRank (Below parent)
open Row314Ray40ThreeGates (chain)
open Row314Ray40Expanded (caller)
open ThreeHeightSixGateCertificates (value)
open ThreeLowPairRank (Q)
open private entries from Collatz.Community.Ledger.Row314Ray40ThreeGates
open private mod_val from Collatz.Community.Ledger.ThreeHeightSixGateCertificates
open private invariant from Collatz.Community.Ledger.ThreeRow303Closed

/-- Apply a finite sequence of certified repricings to the same base. -/
noncomputable def fuse (W : ℕ → ℕ) : List (ℕ → Prop) → ℕ → ℕ
  | [] => W
  | M :: rest => fuse (weight W M) rest

def Protected (marks : List (ℕ → Prop)) (b : ℕ) : Prop :=
  ∀ M ∈ marks, ¬M b

def Marked (marks : List (ℕ → Prop)) (c : ℕ) : Prop :=
  ∃ M ∈ marks, M c

private theorem marked_cons (M : ℕ → Prop) (rest : List (ℕ → Prop)) (c : ℕ) :
    Marked (M :: rest) c ↔ M c ∨ Marked rest c := by
  constructor
  · rintro ⟨N, member, selected⟩
    rcases List.mem_cons.mp member with same | tail
    · subst N
      exact .inl selected
    · exact .inr ⟨N, tail, selected⟩
  · rintro (selected | ⟨N, member, selected⟩)
    · exact ⟨M, List.mem_cons_self, selected⟩
    · exact ⟨N, List.mem_cons_of_mem _ member, selected⟩

/-- At a caller protected at every pass, intermediate supports inline at
    the absolute budget of that same caller. -/
theorem support_iff {W : ℕ → ℕ} {marks : List (ℕ → Prop)} {b x : ℕ}
    (protect : Protected marks b) :
    Supports (fuse W marks) x (fuse W marks b) ↔ Supports W x (W b) := by
  induction marks generalizing W with
  | nil => rfl
  | cons M rest ih =>
    have pm : ¬M b := protect M List.mem_cons_self
    have pt : Protected rest b := fun N hn => protect N (List.mem_cons_of_mem _ hn)
    exact (ih (W := weight W M) pt).trans (Row314BudgetRankFusion.budget_iff pm)

/-- The finite sequential rule makes exactly the affordable edges of the
    single repricing by the union of all its selections. -/
theorem edge_iff {W : ℕ → ℕ} {marks : List (ℕ → Prop)} {b c : ℕ}
    (protect : Protected marks b) :
    fuse W marks c < fuse W marks b ↔ W c < W b ∨ Marked marks c ∧ Supports W c (W b) := by
  induction marks generalizing W with
  | nil => simp [fuse, Marked]
  | cons M rest ih =>
    have pm : ¬M b := protect M List.mem_cons_self
    have pt : Protected rest b := fun N hn => protect N (List.mem_cons_of_mem _ hn)
    change fuse (weight W M) rest c < fuse (weight W M) rest b ↔
      W c < W b ∨ Marked (M :: rest) c ∧ Supports W c (W b)
    rw [ih (W := weight W M) pt, Row314BudgetRankFusion.edge pm,
      Row314BudgetRankFusion.budget_iff pm, marked_cons]
    tauto

/-- For an invariant label, the additional cheaper requests at a protected
    caller follow from the old Below hypothesis by inlining support. -/
theorem below_iff {W : ℕ → ℕ} {marks : List (ℕ → Prop)} {b : ℕ}
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (protect : Protected marks b) :
    Below (fuse W marks) P b ↔ Below W P b := by
  constructor
  · intro current c positive unit fee
    exact current c positive unit ((edge_iff protect).mpr (.inl fee))
  · intro base c positive unit fee
    rcases (edge_iff protect).mp fee with old | ⟨_, support⟩
    · exact base c positive unit old
    · exact support P inv base

/-- The local implication itself is invariant even if a pass selects the caller. -/
theorem callback_iff {W : ℕ → ℕ} {P : ℕ → Prop}
    (inv : ∀ n, P n ↔ P (shortcutStep n)) (b : ℕ) (marks : List (ℕ → Prop)) :
    (Below W P b → Q P b) ↔ (Below (fuse W marks) P b → Q P b) := by
  induction marks generalizing W with
  | nil => rfl
  | cons M rest ih =>
    exact (Row314CertifiedBudgetRank.step_iff (M := M) inv b).trans
      (ih (W := weight W M))

/-- A new strict edge must select a live helper previously denied on the
    old absolute stock. Its certificate is the old support at the same buyer. -/
theorem new_live_edge_iff {marks : List (ℕ → Prop)} {b c : ℕ}
    (buyer : Live b) (protect : Protected marks b) :
    (fuse rank marks c < fuse rank marks b ∧ ¬rank c < rank b) ↔
      Marked marks c ∧ Live c ∧ previous b ≤ previous c ∧ Supports previous c (previous b) := by
  classical
  have oldEdge := Row314BudgetRankFusion.edge (W := previous) (M := fun n => ¬Live n) (c := c) (b := b)
    (not_not_intro buyer : ¬¬Live b)
  have oldSupport : Supports rank c (rank b) ↔ Supports previous c (previous b) :=
    Row314BudgetRankFusion.budget_iff (not_not_intro buyer : ¬¬Live b)
  constructor
  · rintro ⟨fresh, denied⟩
    obtain ⟨marked, cert⟩ := ((edge_iff protect).mp fresh).resolve_left denied
    have support := oldSupport.mp cert
    have noPrevious : ¬previous c < previous b := fun fee => denied (oldEdge.mpr (.inl fee))
    have live : Live c := by
      by_contra outside
      exact denied (oldEdge.mpr (.inr ⟨outside, support⟩))
    exact ⟨marked, live, not_lt.mp noPrevious, support⟩
  · rintro ⟨marked, live, order, support⟩
    refine ⟨(edge_iff protect).mpr (.inr ⟨marked, oldSupport.mpr support⟩), ?_⟩
    intro base
    exact ((oldEdge.mp base).resolve_left (not_lt.mpr order)).1 live

/-- A genuinely new live helper already has a callback certificate at its
    own current rank, obtained by expanding the older support. -/
theorem new_helper_own_support {marks : List (ℕ → Prop)} {b c : ℕ}
    (buyer : Live b) (protect : Protected marks b)
    (edge : fuse rank marks c < fuse rank marks b)
    (denied : ¬rank c < rank b) :
    Supports rank c (rank c) := by
  obtain ⟨_, live, order, support⟩ := (new_live_edge_iff buyer protect).mp ⟨edge, denied⟩
  exact (Row314BudgetRankFusion.budget_iff (not_not_intro live : ¬¬Live c)).mpr
    (Row314CertifiedBudgetRank.mono support order)

/-- The original denied-edge requirement and the transfer are retained.
    Only the certified comparison order is recalculated. -/
def PurchasedAt (W : ℕ → ℕ) (b : ℕ) : Prop :=
  ∃ c, 0 < c ∧ c % 9 = 1 ∧
    ¬Row314ExternalBudget.rank c < Row314ExternalBudget.rank b ∧ W c < W b ∧
    ∀ P : ℕ → Prop, (∀ n, P n ↔ P (shortcutStep n)) → Q P c → Q P b

def FundedAt (W : ℕ → ℕ) (t : ℕ) : Prop :=
  ∀ hop ∈ chain.hops, W (value hop.form t) < W (value caller t)

def ActiveAt (W : ℕ → ℕ) (h : ℕ) : Prop :=
  Source h ∧ ¬PurchasedAt W (parent h) ∧
    ∀ t, parent h = value caller t → ¬FundedAt W t

def FailedAt (W : ℕ → ℕ) (P : ℕ → Prop) (h : ℕ) : Prop :=
  ActiveAt W h ∧ ¬(Below W P (parent h) → Q P (parent h))

private theorem purchased_pay {W : ℕ → ℕ} {P : ℕ → Prop} {b : ℕ}
    (inv : ∀ n, P n ↔ P (shortcutStep n)) (hit : PurchasedAt W b)
    (below : Below W P b) : Q P b := by
  obtain ⟨c, positive, unit, _, edge, transfer⟩ := hit
  exact transfer P inv (below c positive unit edge)

private theorem funded_pay {W : ℕ → ℕ} {P : ℕ → Prop} {t : ℕ}
    (inv : ∀ n, P n ↔ P (shortcutStep n)) (hit : FundedAt W t)
    (below : Below W P (value caller t)) : Q P (value caller t) := by
  apply Row314Ray40ThreeGates.transfer inv t
  intro hop mem
  obtain ⟨positive, unit, flat, _⟩ :=
    of_decide_eq_true (List.all_eq_true.mp entries hop mem)
  exact below _ (Nat.add_pos_left positive _) (mod_val hop.form t 9 1 unit flat) (hit hop mem)

/-- Recomputing purchases and the three funded hops preserves the exact
    set of failed callbacks on the original Source family. -/
theorem failed_iff {marks : List (ℕ → Prop)} {P : ℕ → Prop} {h : ℕ}
    (inv : ∀ n, P n ↔ P (shortcutStep n)) (protect : Protected marks (parent h)) :
    FailedAt (fuse rank marks) P h ↔ FailedAt rank P h := by
  have below := below_iff (W := rank) inv protect
  have retain {c : ℕ} (fee : rank c < rank (parent h)) :
      fuse rank marks c < fuse rank marks (parent h) := (edge_iff protect).mpr (.inl fee)
  constructor
  · rintro ⟨⟨src, notPurchased, notFunded⟩, fails⟩
    refine ⟨⟨src, ?_, ?_⟩, fun base => fails (fun hs => base (below.mp hs))⟩
    · rintro ⟨c, positive, unit, denied, price, transfer⟩
      exact notPurchased ⟨c, positive, unit, denied, retain price, transfer⟩
    · intro t equal funds
      apply notFunded t equal
      intro hop mem
      rw [←equal]
      exact retain (equal ▸ funds hop mem)
  · rintro ⟨⟨src, _, _⟩, fails⟩
    refine ⟨⟨src, ?_, ?_⟩, fun current => fails (fun hs => current (below.mpr hs))⟩
    · intro hit
      exact fails (fun hs => purchased_pay inv hit (below.mpr hs))
    · intro t equal hit
      apply fails
      intro hs
      have fresh := below.mpr hs
      rw [equal] at fresh ⊢
      exact funded_pay inv hit fresh

def RemainingAt (W : ℕ → ℕ) (P : ℕ → Prop) : Prop :=
  ∀ h, ActiveAt W h → Below W P (parent h) → Q P (parent h)

private theorem remaining_iff_no_failure {W : ℕ → ℕ} {P : ℕ → Prop} :
    RemainingAt W P ↔ ∀ h, ¬FailedAt W P h := by
  classical
  constructor
  · intro all h bad
    exact bad.2 (all h bad.1)
  · intro all h active below
    by_contra failed
    exact all h ⟨active, fun step => failed (step below)⟩

theorem remaining_iff {marks : List (ℕ → Prop)} {P : ℕ → Prop}
    (inv : ∀ n, P n ↔ P (shortcutStep n)) (protect : ∀ h, Source h → Protected marks (parent h)) :
    RemainingAt (fuse rank marks) P ↔ Row314Ray40ThreeGates.Remaining P := by
  have base : RemainingAt rank P ↔ Row314Ray40ThreeGates.Remaining P := by
    constructor
    · intro all h source purchased funded
      exact all h ⟨source, purchased, funded⟩
    · rintro all h ⟨source, purchased, funded⟩
      exact all h source purchased funded
  rw [←base]
  simp only [remaining_iff_no_failure]
  constructor
  · intro all h bad
    exact all h ((failed_iff inv (protect h bad.1.1)).mpr bad)
  · intro all h bad
    exact all h ((failed_iff inv (protect h bad.1.1)).mp bad)

theorem open_steps_iff {marks : List (ℕ → Prop)}
    (protect : ∀ h, Source h → Protected marks (parent h)) :
    (NoNontrivialCycle ∧ NoDivergentOrbit) ↔ RemainingAt (fuse rank marks) ReachesOne :=
  Row314Ray40ThreeGates.open_steps_iff.trans (remaining_iff invariant protect).symm

#print axioms support_iff
#print axioms edge_iff
#print axioms below_iff
#print axioms callback_iff
#print axioms new_live_edge_iff
#print axioms new_helper_own_support
#print axioms failed_iff
#print axioms remaining_iff
#print axioms open_steps_iff
/-- A failed callback on a Source automatically denies both recalculated
    purchase guards, for any numerical rank. -/
theorem failed_iff_source {W : ℕ → ℕ} {P : ℕ → Prop} {h : ℕ}
    (inv : ∀ n, P n ↔ P (shortcutStep n)) :
    FailedAt W P h ↔ Source h ∧ ¬(Below W P (parent h) → Q P (parent h)) := by
  constructor
  · intro bad
    exact ⟨bad.1.1, bad.2⟩
  · rintro ⟨source, fails⟩
    refine ⟨⟨source, ?_, ?_⟩, fails⟩
    · intro purchase
      exact fails (purchased_pay inv purchase)
    · intro t equal funded
      apply fails
      rw [equal]
      exact funded_pay inv funded

/-- No protection hypothesis is needed for the failed callback set. -/
theorem failed_iff_unprotected {marks : List (ℕ → Prop)} {P : ℕ → Prop} {h : ℕ}
    (inv : ∀ n, P n ↔ P (shortcutStep n)) :
    FailedAt (fuse rank marks) P h ↔ FailedAt rank P h := by
  rw [failed_iff_source inv, failed_iff_source inv]
  rw [←callback_iff (W := rank) inv (parent h) marks]

/-- Recomputing the old purchase and funded-hop guards also preserves the
    route comparator across passes which may select original Source buyers. -/
theorem remaining_iff_unprotected {marks : List (ℕ → Prop)} {P : ℕ → Prop}
    (inv : ∀ n, P n ↔ P (shortcutStep n)) :
    RemainingAt (fuse rank marks) P ↔ Row314Ray40ThreeGates.Remaining P := by
  have base : RemainingAt rank P ↔ Row314Ray40ThreeGates.Remaining P := by
    constructor
    · intro all h source purchased funded
      exact all h ⟨source, purchased, funded⟩
    · rintro all h ⟨source, purchased, funded⟩
      exact all h source purchased funded
  rw [←base]
  simp only [remaining_iff_no_failure, failed_iff_unprotected inv]

theorem open_steps_iff_unprotected (marks : List (ℕ → Prop)) :
    (NoNontrivialCycle ∧ NoDivergentOrbit) ↔ RemainingAt (fuse rank marks) ReachesOne :=
  Row314Ray40ThreeGates.open_steps_iff.trans
    (remaining_iff_unprotected (marks := marks) invariant).symm

#print axioms failed_iff_source
#print axioms failed_iff_unprotected
#print axioms remaining_iff_unprotected
#print axioms open_steps_iff_unprotected


/-- Old-price retention on Live and isolation of the original live fee
    already imply singleton current-rank fibres at live callers. -/
theorem same_rank_at_live {b c : ℕ}
    (retain : ∀ b, Live b → previous b = Row314PrepaidFrontier.old b)
    (isolate : ∀ b c, Live b → Row314PrepaidFrontier.old c = Row314PrepaidFrontier.old b → c = b)
    (buyer : Live b) (equalRank : rank c = rank b) : c = b := by
  classical
  let W := Row314PrepaidFrontier.old
  have buyerOdd : rank b = 2 * previous b + 1 :=
    Row314CertifiedBudgetRank.at_protected (not_not_intro buyer : ¬¬Live b)
  have helperOdd : rank c = 2 * previous c + 1 := by
    by_cases discounted : Row314CertifiedBudgetRank.Discounted previous (fun n => ¬Live n) c
    · have even : rank c = 2 * Row314CertifiedBudgetRank.budget previous (fun n => ¬Live n) c := by
        change Row314CertifiedBudgetRank.weight previous (fun n => ¬Live n) c = _
        simp [Row314CertifiedBudgetRank.weight, discounted]
      omega
    · change Row314CertifiedBudgetRank.weight previous (fun n => ¬Live n) c = _
      simp [Row314CertifiedBudgetRank.weight, discounted]
  have sameFee : previous c = previous b := by omega
  by_cases sameOld : previous c = W c
  · exact isolate b c buyer (sameOld.symm.trans (sameFee.trans (retain b buyer)))
  · have outside : ¬Live c := fun h => sameOld (retain c h)
    have prepaid : c ≤ W c ∧ Row314PrepaidRank.Certificate W c := by
      by_contra h
      apply sameOld
      change Row314PrepaidRank.weight W c = W c
      simp [Row314PrepaidRank.weight, h]
    have cert : Supports previous c (previous c) := by
      intro P inv
      apply (Row314PrepaidRank.step_iff (W := W) inv c).mp
      intro base
      exact prepaid.2 P inv (fun y py uy fee => base y py uy (fee.trans_le prepaid.1))
    have cheaper : rank c < rank b :=
      Row314ResidualBuyerRank.off_source buyer outside (sameFee ▸ cert)
    omega

/-- An order-preserving successor that could only break exact old rank
    ties has no new eligible requests into any live caller. -/
theorem replay_order_iff {V : ℕ → ℕ} {b c : ℕ}
    (retain : ∀ b, Live b → previous b = Row314PrepaidFrontier.old b)
    (isolate : ∀ b c, Live b → Row314PrepaidFrontier.old c = Row314PrepaidFrontier.old b → c = b)
    (replay : ∀ x y, rank x < rank y → V x < V y) (buyer : Live b) :
    V c < V b ↔ rank c < rank b := by
  constructor
  · intro fresh
    rcases lt_trichotomy (rank c) (rank b) with old | tied | reversed
    · exact old
    · exact (lt_irrefl _ ((same_rank_at_live retain isolate buyer tied) ▸ fresh)).elim
    · exact (lt_asymm fresh (replay b c reversed)).elim
  · exact replay c b

#print axioms same_rank_at_live
#print axioms replay_order_iff

end CollatzConjecture.Row314FiniteFusionObstruction
