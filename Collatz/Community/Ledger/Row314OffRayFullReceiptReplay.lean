import Collatz.Community.Ledger.Row314LeafBudgetReplay
import Collatz.Community.Ledger.Row314OffRaySelectiveBridge
import Collatz.Community.Ledger.Row314Ray40SmallOdd

/-!
An earlier locally paid comparison must be lost before a successor tariff
can pay an originally unpaid comparison. This obstructs the exact off-ray
bridge when the successor must replay the full set of original receipts.
-/

namespace CollatzConjecture.Row314AllPriorReceipts

open Row314CertifiedBudgetRank (Discounted Supports weight budget)
open Row314FiniteReceiptCatalog (leafPrice)
open private attained from Collatz.Community.Ledger.Row314CertifiedBudgetRank

def Paid (W : ℕ → ℕ) (c : ℕ) : Prop := Supports W c (W c)

noncomputable abbrev paidLeafPrice (W : ℕ → ℕ) := leafPrice W (Paid W)

theorem paid_of_discounted {W : ℕ → ℕ} {M : ℕ → Prop} {c : ℕ} (h : Discounted W M c) : Paid W c := by
  classical
  have cap := Row314CertifiedBudgetRank.ceiling W M c
  simp only [weight,h,ite_true] at cap
  exact Row314CertifiedBudgetRank.mono h.2 (by omega)

theorem paid_mask_iff {W : ℕ → ℕ} {c : ℕ} : Discounted W (Paid W) c ↔ Paid W c := by
  refine ⟨paid_of_discounted,?_⟩
  intro support
  rcases attained W (Paid W) c with equal|certified
  · exact ⟨support,by rw [equal]; exact support⟩
  · exact certified

theorem own_support_at_actual_rank {W : ℕ → ℕ} {M : ℕ → Prop} {c : ℕ} :
    Supports (weight W M) c (weight W M c) ↔ Paid W c := by
  constructor
  · intro h P inv
    exact (Row314CertifiedBudgetRank.step_iff (M:=M) inv c).mpr (h P inv)
  · intro h P inv
    exact (Row314CertifiedBudgetRank.step_iff (M:=M) inv c).mp (h P inv)

#print axioms own_support_at_actual_rank
end CollatzConjecture.Row314AllPriorReceipts

namespace CollatzConjecture.Row314UnpaidForest

open Relation
open Row314AllPriorReceipts (Paid paidLeafPrice paid_mask_iff paid_of_discounted)
open Row314FiniteReceiptCatalog (LeafEdge funded_path_iff_leaf_edges)
open Row314FundedBasin (Path supports_iff_path)
open Row314CertifiedBudgetRank (Supports)
open TriplingReceiverUnionGraph (Edge)

def InjectiveFees (W : ℕ → ℕ) : Prop :=
  ∀ ⦃x y⦄, ¬Paid W x → ¬Paid W y → x%9=1 → y%9=1 → W x=W y → x=y

private theorem map_path {R S : ℕ → ℕ → Prop} (map : ∀ ⦃x y⦄, R x y → S x y)
    {x y : ℕ} (path : EqvGen R x y) : EqvGen S x y := by
  induction path with
  | rel a b e => exact .rel a b (map e)
  | refl a => exact .refl a
  | symm a b _ ih => exact .symm a b ih
  | trans a b c _ _ ih1 ih2 => exact .trans a b c ih1 ih2

private theorem original_path_of_leaf_path {W : ℕ → ℕ} {B T x y : ℕ}
    (path : Path (paidLeafPrice W B T) T x y) : Path W T x y := by
  change EqvGen (Edge (fun n => if n=0 then T else W n) 0 (fun _ => True)) x y
  apply map_path _ (funded_path_iff_leaf_edges.mp path)
  intro a b h
  rcases h with step|⟨_,_,pos,unit,fee,gate⟩
  · exact .inl step
  · exact .inr ⟨trivial,pos,unit,by simpa [pos.ne'] using fee,gate⟩

private theorem direct_original_gate {W : ℕ → ℕ} {c T : ℕ}
    (pos : 0 < c) (unit : c%9=1) (fee : W c < T) : Path W T c (9*c-1) := by
  change EqvGen (Edge (fun n => if n=0 then T else W n) 0 (fun _ => True)) c (9*c-1)
  exact .rel _ _ (.inr ⟨trivial,pos,unit,by simpa [pos.ne'] using fee,rfl⟩)

/-- No unpaid eligible edge can have an alternative path made of other
    unpaid edges, at any absolute cutoff. -/
theorem no_alternative_unpaid_path {W : ℕ → ℕ} (injective : InjectiveFees W) {B : ℕ}
    (posB : 0 < B) (unitB : B%9=1) (unpaidB : ¬Paid W B) (T : ℕ) :
    ¬Path (paidLeafPrice W B T) T B (9*B-1) := by
  classical
  have notAlready {i : ℕ} (cap : i ≤ W B) (path : Path (paidLeafPrice W B i) i B (9*B-1)) : False :=
    unpaidB (Row314CertifiedBudgetRank.mono ((supports_iff_path ..).mpr (original_path_of_leaf_path path)) cap)
  induction T with
  | zero => exact notAlready (Nat.zero_le _)
  | succ k ih =>
    intro proposed
    by_cases early : k+1 ≤ W B
    · exact notAlready early proposed
    have buyerFee : W B ≤ k := by omega
    let R := LeafEdge W (Paid W) B k
    let S := LeafEdge W (Paid W) B (k+1)
    have prior : ¬EqvGen R B (9*B-1) := fun p => ih (funded_path_iff_leaf_edges.mpr p)
    have newPath : EqvGen S B (9*B-1) := funded_path_iff_leaf_edges.mp proposed
    by_cases novel : ∃ d, ¬Paid W d ∧ d≠B ∧ 0 < d ∧ d%9=1 ∧ W d=k
    · obtain ⟨d,unpaidD,distinctD,posD,unitD,feeD⟩ := novel
      have strict : W B < k := by
        by_contra notLower
        have equal : W d=W B := by omega
        exact distinctD (injective unpaidD unpaidB unitD unitB equal)
      have extended : EqvGen (Row314SingleNewGate.Add R d (9*d-1)) B (9*B-1) := by
        apply map_path _ newPath
        intro x y edge
        rcases edge with ord|⟨inactive,other,pos,unit,fee,gate⟩
        · exact .inl (.inl ord)
        · rcases lt_or_eq_of_le (Nat.le_of_lt_succ fee) with lower|tie
          · exact .inl (.inr ⟨inactive,other,pos,unit,lower,gate⟩)
          · have eq := injective (fun paid => inactive (paid_mask_iff.mpr paid)) unpaidD unit unitD
              (tie.trans feeD.symm)
            exact .inr ⟨eq,gate.trans (congrArg (fun a => 9*a-1) eq)⟩
      have pass {x y : ℕ} (path : EqvGen R x y) : Path W k x y :=
        original_path_of_leaf_path (funded_path_iff_leaf_edges.mpr path)
      have buyerGate := direct_original_gate posB unitB strict
      have connected : Path W k d (9*d-1) := by
        rcases Row314SingleNewGate.crossing extended prior with ⟨left,right⟩|⟨left,right⟩
        · exact EqvGen.trans _ _ _ (EqvGen.symm _ _ (pass left))
            (EqvGen.trans _ _ _ buyerGate (pass right))
        · exact EqvGen.trans _ _ _ (EqvGen.symm _ _ (pass right))
            (EqvGen.trans _ _ _ (EqvGen.symm _ _ buyerGate) (pass left))
      apply unpaidD
      change Supports W d (W d)
      rw [feeD]
      exact (supports_iff_path ..).mpr connected
    · apply prior
      apply map_path _ newPath
      intro x y edge
      rcases edge with ord|⟨inactive,other,pos,unit,fee,gate⟩
      · exact .inl ord
      · rcases lt_or_eq_of_le (Nat.le_of_lt_succ fee) with lower|tie
        · exact .inr ⟨inactive,other,pos,unit,lower,gate⟩
        · exact (novel ⟨x,fun paid => inactive (paid_mask_iff.mpr paid),other,pos,unit,tie⟩).elim

open Row314ExternalBudget (previous)

theorem original_injective_unpaid : InjectiveFees previous := by
  intro x y noX noY unitX unitY same
  exact Row314LeafTariff.inactive_fee_injective_on_unit
    (fun hd => noX (paid_of_discounted hd)) (fun hd => noY (paid_of_discounted hd)) unitX unitY same

theorem no_alternative_original_unpaid_path {B : ℕ}
    (pos : 0 < B) (unit : B%9=1) (unpaid : ¬Paid previous B) (T : ℕ) :
    ¬Path (paidLeafPrice previous B T) T B (9*B-1) :=
  no_alternative_unpaid_path original_injective_unpaid pos unit unpaid T

#print axioms no_alternative_unpaid_path
#print axioms no_alternative_original_unpaid_path
end CollatzConjecture.Row314UnpaidForest

namespace CollatzConjecture.Row314UnpaidForest

open Relation
open Row314AllPriorReceipts (Paid paidLeafPrice paid_mask_iff)
open Row314FiniteReceiptCatalog (Receipt LeafEdge funded_path_iff_leaf_edges)
open Row314ReceiptSelection (ValidAt)
open Row314FundedBasin (Path)
open Row314CertifiedBudgetRank (weight)
open Row314SelectiveInversion (Replay)

private def UnpaidEdge (W : ℕ → ℕ) (B x y : ℕ) : Prop :=
  y=shortcutStep x ∨ (¬Paid W x ∧ x≠B ∧ 0 < x ∧ x%9=1 ∧ y=9*x-1)

private theorem unbounded_path_has_finite_cutoff {W : ℕ → ℕ} {B x y : ℕ}
    (h : EqvGen (UnpaidEdge W B) x y) : ∃ T, Path (paidLeafPrice W B T) T x y := by
  have bounded : ∃ T, EqvGen (LeafEdge W (Paid W) B T) x y := by
    have raises {T U x y : ℕ} (higher : T ≤ U) (path : EqvGen (LeafEdge W (Paid W) B T) x y) :
        EqvGen (LeafEdge W (Paid W) B U) x y := by
      apply map_path _ path
      rintro a b (ordinary|⟨inactive,other,pos,unit,fee,gate⟩)
      · exact .inl ordinary
      · exact .inr ⟨inactive,other,pos,unit,fee.trans_le higher,gate⟩
    induction h with
    | rel a b e =>
      rcases e with ordinary|⟨unpaid,distinct,pos,unit,gate⟩
      · exact ⟨0,.rel _ _ (.inl ordinary)⟩
      · exact ⟨W a+1,.rel _ _ (.inr ⟨fun hit => unpaid (paid_mask_iff.mp hit),distinct,pos,unit,
          Nat.lt_succ_self _,gate⟩)⟩
    | refl a => exact ⟨0,.refl _⟩
    | symm a b _ ih =>
      obtain ⟨T,path⟩ := ih
      exact ⟨T,.symm _ _ path⟩
    | trans a b c _ _ ih1 ih2 =>
      obtain ⟨T,left⟩ := ih1
      obtain ⟨U,right⟩ := ih2
      exact ⟨max T U,.trans _ _ _ (raises (le_max_left T U) left) (raises (le_max_right T U) right)⟩
  obtain ⟨T,path⟩ := bounded
  exact ⟨T,funded_path_iff_leaf_edges.mpr path⟩

/-- To newly pay the buyer, at least one eligible originally paid
    comparison that is cheaper in the proposed tariff must lose its proof. -/
theorem paid_of_preserving_lower_original_paid {W V : ℕ → ℕ} (injective : InjectiveFees W)
    {B : ℕ} (posB : 0 < B) (unitB : B%9=1)
    (preserve : ∀ c, 0 < c → c%9=1 → V c < V B → Paid W c → Paid V c) : Paid V B → Paid W B := by
  classical
  intro new
  by_contra unpaidB
  let P : ℕ → Prop := EqvGen (UnpaidEdge W B) B
  have label {a b : ℕ} (e : UnpaidEdge W B a b) : P a ↔ P b := by
    have step := EqvGen.rel a b e
    exact ⟨fun yes => .trans _ _ _ yes step,fun yes => .trans _ _ _ yes (.symm _ _ step)⟩
  have invariant (a : ℕ) : P a ↔ P (shortcutStep a) := label (.inl rfl)
  have values : ∀ k c, V c=k → 0 < c → c%9=1 → k < V B → ThreeLowPairRank.Q P c := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro c eq pos unit cheap
      by_cases paid : Paid W c
      · apply preserve c pos unit (eq ▸ cheap) paid P invariant
        intro d dp du fee
        exact ih (V d) (fee.trans_le eq.le) d rfl dp du ((fee.trans_le eq.le).trans cheap)
      · have distinct : c≠B := by
          intro same
          subst c
          omega
        exact label (.inr ⟨paid,distinct,pos,unit,rfl⟩)
  have right : P (9*B-1) := (new P invariant (fun c pos unit fee => values (V c) c rfl pos unit fee)).mp (.refl _)
  obtain ⟨T,path⟩ := unbounded_path_has_finite_cutoff right
  exact no_alternative_unpaid_path injective posB unitB unpaidB T path

/-- Preserving the full original paid set therefore preserves its exact extent. -/
theorem paid_iff_of_preserving_all_original_paid {W V : ℕ → ℕ} (injective : InjectiveFees W)
    (preserve : ∀ c, 0 < c → c%9=1 → Paid W c → Paid V c)
    {B : ℕ} (posB : 0 < B) (unitB : B%9=1) : Paid V B ↔ Paid W B :=
  ⟨paid_of_preserving_lower_original_paid injective posB unitB (fun c pos unit _ => preserve c pos unit),
    preserve B posB unitB⟩

theorem paid_iff_of_replaying_all_original_receipts {W V : ℕ → ℕ} {M : ℕ → Prop} {E : ℕ → ℕ → Prop}
    (injective : InjectiveFees W)
    (chosen : ValidAt (Paid W) (fun y => Receipt (weight W M) y (fun _ => True)) E)
    (replay : Replay E V) {B : ℕ} (posB : 0 < B) (unitB : B%9=1) : Paid V B ↔ Paid W B := by
  apply paid_iff_of_preserving_all_original_paid injective _ posB unitB
  intro c _ _ old P inv below
  obtain ⟨reqs,receipt,edges⟩ := chosen c old
  apply receipt.2 P inv
  intro d member
  obtain ⟨_,pos,unit,_⟩ := receipt.1 d member
  exact below d pos unit (replay (edges d member))

#print axioms paid_of_preserving_lower_original_paid
#print axioms paid_iff_of_preserving_all_original_paid
#print axioms paid_iff_of_replaying_all_original_receipts
end CollatzConjecture.Row314UnpaidForest

namespace CollatzConjecture.Row314UnpaidForest

open Relation
open Row314AllPriorReceipts (Paid)
open Row314ReceiptSelection (ValidAt)
open Row314FiniteReceiptCatalog (Receipt)
open Row314SelectiveInversion (Replay two_inversions_iff)
open Row314ResidualBuyerRank (rank)
open Row314ExternalBudget (previous)
open Row314FundedBasin (Path supports_iff_path of_meets)
open Row314SmallerTransfers (Meets)
open Row314OffRayTwoGate (buyer leftHelper rightHelper upper contacts)

private theorem paid_by_two_helpers {V : ℕ → ℕ} {B H J : ℕ}
    (posH : 0 < H) (unitH : H%9=1) (posJ : 0 < J) (unitJ : J%9=1)
    (lowerH : Meets B H) (lowerJ : Meets (9*B-1) J) (top : Meets (9*H-1) (9*J-1))
    (cheapH : V H < V B) (cheapJ : V J < V B) : Paid V B := by
  have left : Path V (V B) B (9*H-1) :=
    EqvGen.trans _ _ _ (of_meets lowerH) (direct_original_gate posH unitH cheapH)
  have right : Path V (V B) (9*B-1) (9*J-1) :=
    EqvGen.trans _ _ _ (of_meets lowerJ) (direct_original_gate posJ unitJ cheapJ)
  exact (supports_iff_path ..).mpr
    (EqvGen.trans _ _ _ left (EqvGen.trans _ _ _ (of_meets top) (EqvGen.symm _ _ right)))

theorem no_full_prior_replay_buys_both_offray_helpers (t : ℕ)
    {E : ℕ → ℕ → Prop} {V : ℕ → ℕ} (unpaid : ¬Paid previous (buyer t))
    (chosen : ValidAt (Paid previous) (fun y => Receipt rank y (fun _ => True)) E)
    (replay : Replay E V) : ¬(V (leftHelper t) < V (buyer t) ∧ V (rightHelper t) < V (buyer t)) := by
  rintro ⟨cheapH,cheapJ⟩
  have bPos : 0 < buyer t := by unfold buyer; omega
  have bUnit : buyer t%9=1 := by unfold buyer; omega
  have posH : 0 < leftHelper t := by unfold leftHelper buyer; omega
  have unitH : leftHelper t%9=1 := by unfold leftHelper buyer; omega
  have posJ : 0 < rightHelper t := by unfold rightHelper upper buyer; omega
  have unitJ : rightHelper t%9=1 := by unfold rightHelper upper buyer; omega
  obtain ⟨locH,locJ,contact⟩ := contacts t
  have resolved := paid_by_two_helpers posH unitH posJ unitJ locH locJ contact cheapH cheapJ
  exact unpaid ((paid_iff_of_replaying_all_original_receipts original_injective_unpaid chosen replay bPos bUnit).mp resolved)

/-- Every valid old receipt selection must retain a dependency from the
    unpaid buyer to at least one of the off-ray helpers. -/
theorem one_offray_helper_requires_unpaid_buyer (t : ℕ) {E : ℕ → ℕ → Prop}
    (unpaid : ¬Paid previous (buyer t))
    (chosen : ValidAt (Paid previous) (fun y => Receipt rank y (fun _ => True)) E)
    (earlierReplay : Replay E rank) :
    ReflTransGen E (buyer t) (leftHelper t) ∨ ReflTransGen E (buyer t) (rightHelper t) := by
  classical
  by_contra neither
  have avoid : ¬ReflTransGen E (buyer t) (leftHelper t) ∧ ¬ReflTransGen E (buyer t) (rightHelper t) :=
    ⟨fun path => neither (.inl path),fun path => neither (.inr path)⟩
  by_cases enough : rank (buyer t) ≤ max (rank (leftHelper t)) (rank (rightHelper t))
  · obtain ⟨price,newReplay,cheapH,cheapJ⟩ := (two_inversions_iff earlierReplay enough).mpr avoid
    exact no_full_prior_replay_buys_both_offray_helpers t unpaid chosen newReplay ⟨cheapH,cheapJ⟩
  · have lower := lt_of_not_ge enough
    exact no_full_prior_replay_buys_both_offray_helpers t unpaid chosen earlierReplay
      ⟨(le_max_left ..).trans_lt lower,(le_max_right ..).trans_lt lower⟩

theorem new_paid_comparison_requires_loss_of_original_paid {W V : ℕ → ℕ}
    (injective : InjectiveFees W) {B : ℕ} (positive : 0 < B) (unit : B%9=1)
    (oldUnpaid : ¬Paid W B) (newPaid : Paid V B) :
    ∃ c, 0 < c ∧ c%9=1 ∧ V c < V B ∧ Paid W c ∧ ¬Paid V c := by
  classical
  by_contra noLoss
  have preserve : ∀ c, 0 < c → c%9=1 → V c < V B → Paid W c → Paid V c := by
    intro c cp cu lower original
    by_contra lost
    exact noLoss ⟨c,cp,cu,lower,original,lost⟩
  exact oldUnpaid (paid_of_preserving_lower_original_paid injective positive unit preserve newPaid)

#print axioms no_full_prior_replay_buys_both_offray_helpers
#print axioms one_offray_helper_requires_unpaid_buyer
#print axioms new_paid_comparison_requires_loss_of_original_paid
end CollatzConjecture.Row314UnpaidForest

namespace CollatzConjecture.Row314AllPriorReceipts

open ThreeHeightSixGateCertificates (value)
open Row314Ray40Expanded (caller)
open Row314Ray40SmallOdd (helper)
open Row314ExternalBudget (previous)
open Row314ResidualBuyerRank (Live rank)

theorem ray40_small_odd_needs_original_support {t : ℕ} (live : Live (value caller t))
    (unpaid : ¬Paid previous (value caller t)) : ¬rank (value helper t) < rank (value caller t) := by
  intro cheap
  have support := (Row314Ray40SmallOdd.price_iff t live).mp cheap
  exact unpaid (Row314OriginalWallet.supports_iff.mpr support)

#print axioms ray40_small_odd_needs_original_support
end CollatzConjecture.Row314AllPriorReceipts
