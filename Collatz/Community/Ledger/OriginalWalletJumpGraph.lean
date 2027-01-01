import Collatz.Community.Ledger.OriginalWalletGraph

/-! # Paid normal form on all of ℕ: meetings, affordable jumps and cash (part lean-eff581a4205a)

A normal form of the one-family callback at a rank-`B` buyer, stated over all integers (no vertex set).
`Step B` has three kinds of edges:

* `meet`: ordinary meetings `T^i x = T^j y` (`OriginalWalletGraph.Meet`);
* `up` / `down`: the jumps `d — 9d-1` at every `d` the `Below` interface prices, `Jump B d`:
  `0 < d`, `d % 9 = 1`, `V d < V B` for the original one-family rank `V = OneFamilyChainEndToEnd.V`;
* `cash`: any two `x, y > 0` with `196609 x ≤ V B` and `196609 y ≤ V B`.

For a sparse buyer `B ∈ S` one has `V B = B` (`cash_iff`, `jump_iff`).

Results:

* `conn_of_callback` (unconditional): the callback at `B` connects `B` to `9B-1`.
* `callback_of_conn`: connection gives the callback (cash edges use the interval comparison
  `TriplingOneFamilySparseRequests.interval`, which needs `SourceRule paperRequests`, as in
  `OriginalWalletGraph.callback_of_reach`).
* `callback_iff_conn`, `stepOnS_iff_conn`: the equivalences.
* `jump_iff`: for `B ∈ S`, a jump is affordable iff `d ∈ S, d < B` or `d ∉ S, 9·196609·d < B` (`d > 0`, `d ≡ 1 mod 9`).
* `conn_of_cheap_jump`: an affordable jump with `d ∉ S` is already a path of two cash edges, so only the
  sparse jumps `d ∈ S, d < B` carry information beyond meetings and cash.

Nothing here asserts connection at any actual `B`. -/

namespace CollatzConjecture.OriginalWalletJumpGraph

open TriplingOneFamilySparseRequests
open OriginalWalletGraph (Meet meet_symm meet_step meet_label Callback V_sparse V_not)

/-- The jump `d — 9d-1` is priced below `B` by the `Below` interface. -/
def Jump (B d : ℕ) : Prop := 0 < d ∧ d % 9 = 1 ∧ OneFamilyChainEndToEnd.V d < OneFamilyChainEndToEnd.V B

/-- `x` is paid by the interval cash at `B`. -/
def Cash (B x : ℕ) : Prop := 0 < x ∧ 196609 * x ≤ OneFamilyChainEndToEnd.V B

/-- The undirected edges of the normal form. -/
inductive Step (B : ℕ) : ℕ → ℕ → Prop
  | meet {x y : ℕ} : Meet x y → Step B x y
  | up {d : ℕ} : Jump B d → Step B d (9 * d - 1)
  | down {d : ℕ} : Jump B d → Step B (9 * d - 1) d
  | cash {x y : ℕ} : Cash B x → Cash B y → Step B x y

def Conn (B x y : ℕ) : Prop := Relation.ReflTransGen (Step B) x y

theorem step_symm {B x y : ℕ} (h : Step B x y) : Step B y x := by
  cases h with
  | meet m => exact Step.meet (meet_symm m)
  | up j => exact Step.down j
  | down j => exact Step.up j
  | cash cx cy => exact Step.cash cy cx

theorem conn_symm {B x y : ℕ} (h : Conn B x y) : Conn B y x := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ e ih => exact Relation.ReflTransGen.head (step_symm e) ih

theorem conn_trans {B x y z : ℕ} (h1 : Conn B x y) (h2 : Conn B y z) : Conn B x z :=
  Relation.ReflTransGen.trans h1 h2

theorem conn_single {B x y : ℕ} (h : Step B x y) : Conn B x y := Relation.ReflTransGen.single h

/-! ## Completeness (unconditional) -/

theorem conn_of_callback {B : ℕ} (cb : Callback B) : Conn B B (9 * B - 1) := by
  have inv : ∀ n, Conn B B n ↔ Conn B B (shortcutStep n) := fun n =>
    Iff.intro (fun r => Relation.ReflTransGen.tail r (Step.meet (meet_step n)))
      (fun r => Relation.ReflTransGen.tail r (Step.meet (meet_symm (meet_step n))))
  have below : TriplingAgreementBelowWith OneFamilyChainEndToEnd.V (Conn B B) B := by
    intro c pc h9 lt
    exact Iff.intro (fun r => Relation.ReflTransGen.tail r (Step.up ⟨pc, h9, lt⟩))
      (fun r => Relation.ReflTransGen.tail r (Step.down ⟨pc, h9, lt⟩))
  have q := cb (Conn B B) inv below
  exact q.mp Relation.ReflTransGen.refl

/-! ## Soundness (needs the interval comparison) -/

theorem step_label {B : ℕ}
    (raw : SourceRule TriplingMersenneSupport.paperRequests)
    {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    (below : TriplingAgreementBelowWith OneFamilyChainEndToEnd.V P B) {x y : ℕ} (h : Step B x y) :
    P x ↔ P y := by
  have paid : ∀ z, 0 < z → 196609 * z ≤ OneFamilyChainEndToEnd.V B → (P z ↔ P 1) := fun z pz cz =>
    interval raw OneFamilyPaperRequestBounds.paper_ray_bounds hp below pz cz
  cases h with
  | meet m => exact meet_label hp m
  | up j => exact below _ j.1 j.2.1 j.2.2
  | down j => exact (below _ j.1 j.2.1 j.2.2).symm
  | cash cx cy => exact (paid _ cx.1 cx.2).trans (paid _ cy.1 cy.2).symm

theorem conn_label {B : ℕ}
    (raw : SourceRule TriplingMersenneSupport.paperRequests)
    {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    (below : TriplingAgreementBelowWith OneFamilyChainEndToEnd.V P B) {x y : ℕ} (h : Conn B x y) :
    P x ↔ P y := by
  induction h with
  | refl => exact Iff.rfl
  | tail _ e ih => exact ih.trans (step_label raw hp below e)

theorem callback_of_conn {B : ℕ}
    (raw : SourceRule TriplingMersenneSupport.paperRequests)
    (r : Conn B B (9 * B - 1)) : Callback B :=
  fun _ hp below => conn_label raw hp below r

/-- **Normal form**: the callback at `B` holds iff `B` and `9B-1` are connected by meetings,
affordable jumps and cash edges. -/
theorem callback_iff_conn (raw : SourceRule TriplingMersenneSupport.paperRequests) {B : ℕ} :
    Callback B ↔ Conn B B (9 * B - 1) :=
  ⟨conn_of_callback, callback_of_conn raw⟩

theorem stepOnS_iff_conn (raw : SourceRule TriplingMersenneSupport.paperRequests) :
    OneFamilyChainEndToEnd.StepOnS ↔
      ∀ B, 0 < B → TriplingMersenneSupport.S B → Conn B B (9 * B - 1) := by
  rw [OriginalWalletGraph.stepOnS_iff_callback]
  exact ⟨fun h B pB hB => conn_of_callback (h B pB hB),
    fun h B pB hB => callback_of_conn raw (h B pB hB)⟩

/-! ## Which jumps are affordable -/

/-- At a sparse buyer `B ∈ S` (`V B = B`), the cash condition is `196609 x ≤ B`. -/
theorem cash_iff {B x : ℕ} (hB : TriplingMersenneSupport.S B) : Cash B x ↔ 0 < x ∧ 196609 * x ≤ B := by
  unfold Cash
  rw [V_sparse hB]

theorem jump_iff {B d : ℕ} (hB : TriplingMersenneSupport.S B) : Jump B d ↔ 0 < d ∧ d % 9 = 1 ∧
    ((TriplingMersenneSupport.S d ∧ d < B) ∨ (¬ TriplingMersenneSupport.S d ∧ 9 * 196609 * d < B)) := by
  unfold Jump
  rw [V_sparse hB]
  by_cases hs : TriplingMersenneSupport.S d
  · rw [V_sparse hs]
    constructor
    · rintro ⟨a, b, c⟩
      exact ⟨a, b, Or.inl ⟨hs, c⟩⟩
    · rintro ⟨a, b, ⟨_, c⟩ | ⟨h, _⟩⟩
      · exact ⟨a, b, c⟩
      · exact absurd hs h
  · rw [V_not hs]
    constructor
    · rintro ⟨a, b, c⟩
      exact ⟨a, b, Or.inr ⟨hs, c⟩⟩
    · rintro ⟨a, b, ⟨h, _⟩ | ⟨_, c⟩⟩
      · exact absurd h hs
      · exact ⟨a, b, c⟩

/-- A jump outside `S` is two cash edges. -/
theorem conn_of_cheap_jump {B d : ℕ} (pd : 0 < d) (cheap : 9 * 196609 * d < OneFamilyChainEndToEnd.V B) :
    Conn B d (9 * d - 1) :=
  conn_single (Step.cash ⟨pd, by omega⟩ ⟨by omega, by omega⟩)

#print axioms callback_iff_conn
#print axioms stepOnS_iff_conn
#print axioms jump_iff
#print axioms cash_iff
#print axioms conn_of_cheap_jump

end CollatzConjecture.OriginalWalletJumpGraph
