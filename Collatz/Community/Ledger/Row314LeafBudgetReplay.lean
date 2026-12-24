import Collatz.Community.Ledger.Row314OriginalTariffShapes
import Collatz.Community.Ledger.Row314FundedBasin

/-!
The original off-ray two-gate replay is a connectivity test using the old
undiscounted requests with the original buyer removed. Exact tariff shapes
make each first newly affordable fee a singleton on those requests.
-/


namespace CollatzConjecture.Row314ReceiptSelection

open Relation

variable {Address : Type*}

def ValidAt (active : Address → Prop) (receipts : Address → List Address → Prop)
    (E : Address → Address → Prop) : Prop :=
  ∀ y, active y → ∃ requests, receipts y requests ∧ ∀ x ∈ requests, E x y

def Increasing (old : Address → ℕ) (receipts : Address → List Address → Prop) : Prop :=
  ∀ y requests, receipts y requests → ∀ x ∈ requests, old x<old y

inductive Avoids (active : Address → Prop) (receipts : Address → List Address → Prop)
    (forbidden : Address) : Address → Prop
  | leaf {x : Address} (distinct : x≠forbidden) (inactive : ¬active x) :
      Avoids active receipts forbidden x
  | checked {x : Address} {requests : List Address} (distinct : x≠forbidden)
      (receipt : receipts x requests)
      (children : ∀ y ∈ requests, Avoids active receipts forbidden y) :
      Avoids active receipts forbidden x

theorem distinct_of_avoids {active : Address → Prop} {receipts : Address → List Address → Prop}
    {forbidden x : Address} (safe : Avoids active receipts forbidden x) : x≠forbidden := by
  cases safe with
  | leaf distinct _ => exact distinct
  | checked distinct _ _ => exact distinct

theorem absent_path_yields_receipt_tree {active : Address → Prop}
    {receipts : Address → List Address → Prop} {E : Address → Address → Prop}
    {old : Address → ℕ} (chosen : ValidAt active receipts E)
    (edge : ∀ ⦃x y⦄, E x y → old x<old y) {forbidden target : Address}
    (absent : ¬ReflTransGen E forbidden target) :
    Avoids active receipts forbidden target := by
  classical
  have all (m : ℕ) : ∀ y, old y=m → ¬ReflTransGen E forbidden y →
      Avoids active receipts forbidden y := by
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro y order noPath
      have other : y≠forbidden := fun eq => by
        subst y
        exact noPath .refl
      by_cases activeY : active y
      · obtain ⟨reqs,receipt,children⟩ := chosen y activeY
        refine .checked other receipt ?_
        intro x request
        have selected := children x request
        have smaller : old x < m := (edge selected).trans_le order.le
        exact ih (old x) smaller x rfl (fun path => noPath (path.tail selected))
      · exact .leaf other activeY
  exact all (old target) target rfl absent

noncomputable def reselect (old : Address → ℕ) (active : Address → Prop)
    (receipts : Address → List Address → Prop) (original : Address → Address → Prop)
    (forbidden x y : Address) : Prop :=
  open Classical in
  if Avoids active receipts forbidden y
  then Avoids active receipts forbidden x ∧ old x<old y
  else original x y

theorem reselect_keeps_a_receipt {old : Address → ℕ} {active : Address → Prop}
    {receipts : Address → List Address → Prop} {original : Address → Address → Prop}
    (originalChosen : ValidAt active receipts original) (increasing : Increasing old receipts)
    (forbidden : Address) : ValidAt active receipts (reselect old active receipts original forbidden) := by
  classical
  intro y activeY
  by_cases safeY : Avoids active receipts forbidden y
  · cases safeY with
    | leaf _ inactive => exact (inactive activeY).elim
    | checked distinct receipt children =>
      refine ⟨_,receipt,?_⟩
      intro x request
      have safeY := Avoids.checked distinct receipt children
      simp only [reselect,safeY,ite_true]
      exact ⟨children x request,increasing y _ receipt x request⟩
  · obtain ⟨reqs,receipt,children⟩ := originalChosen y activeY
    exact ⟨reqs,receipt,fun x request => by simpa [reselect,safeY] using children x request⟩

theorem reselect_is_increasing {old : Address → ℕ} {active : Address → Prop}
    {receipts : Address → List Address → Prop} {original : Address → Address → Prop}
    (prior : ∀ ⦃x y⦄, original x y → old x<old y)
    {forbidden x y : Address} (edge : reselect old active receipts original forbidden x y) :
    old x<old y := by
  classical
  by_cases safeY : Avoids active receipts forbidden y
  · exact (show Avoids active receipts forbidden x ∧ old x<old y by
      simpa only [reselect,safeY,ite_true] using edge).2
  · exact prior (by simpa only [reselect,safeY,ite_false] using edge)

theorem no_reselected_path {old : Address → ℕ} {active : Address → Prop}
    {receipts : Address → List Address → Prop} {original : Address → Address → Prop}
    {forbidden target : Address} (safe : Avoids active receipts forbidden target) :
    ¬ReflTransGen (reselect old active receipts original forbidden) forbidden target := by
  classical
  intro path
  have forwardToRoot (y : Address)
      (p : ReflTransGen (reselect old active receipts original forbidden) forbidden y)
      (safeY : Avoids active receipts forbidden y) :
      Avoids active receipts forbidden forbidden := by
    induction p with
    | refl => exact safeY
    | tail _ e ih =>
      have safeX := (show Avoids active receipts forbidden _ ∧ old _ < old _ by
        simpa only [reselect,safeY,ite_true] using e).1
      exact ih safeX
  exact distinct_of_avoids (forwardToRoot target path safe) rfl

theorem simultaneous_selection_iff {old : Address → ℕ} {active : Address → Prop}
    {receipts : Address → List Address → Prop} {original : Address → Address → Prop}
    (originalChosen : ValidAt active receipts original)
    (increasing : Increasing old receipts)
    (prior : ∀ ⦃x y⦄, original x y → old x<old y)
    {forbidden h j : Address} :
    (∃ E, ValidAt active receipts E ∧ (∀ ⦃x y⦄, E x y → old x<old y) ∧
      ¬ReflTransGen E forbidden h ∧ ¬ReflTransGen E forbidden j) ↔
       Avoids active receipts forbidden h ∧ Avoids active receipts forbidden j := by
  constructor
  · rintro ⟨E,selected,order,left,right⟩
    exact ⟨absent_path_yields_receipt_tree selected order left,
      absent_path_yields_receipt_tree selected order right⟩
  · rintro ⟨left,right⟩
    exact ⟨reselect old active receipts original forbidden,
      reselect_keeps_a_receipt originalChosen increasing forbidden,
      (by intro x y selectedEdge; exact reselect_is_increasing prior selectedEdge),
      no_reselected_path left,no_reselected_path right⟩

#print axioms simultaneous_selection_iff
end CollatzConjecture.Row314ReceiptSelection

namespace CollatzConjecture.Row314FiniteReceiptCatalog

open TriplingReceiverUnionGraph (Edge Uniform uniform_iff_connected)
open Row314ReceiptSelection (Avoids)
open ThreeLowPairRank (Q)
open Relation

def Suitable (price : ℕ → ℕ) (b : ℕ) (enabled : ℕ → Prop) (c : ℕ) : Prop :=
  enabled c ∧ 0<c ∧ c%9=1 ∧ price c<price b

def Receipt (price : ℕ → ℕ) (b : ℕ) (enabled : ℕ → Prop) (requests : List ℕ) : Prop :=
  (∀ c ∈ requests, Suitable price b enabled c) ∧
    ∀ P : ℕ → Prop, (∀ n, P n ↔ P (shortcutStep n)) →
      (∀ c ∈ requests, Q P c) → Q P b

theorem finite_labels {price : ℕ → ℕ} {b x y : ℕ} {enabled : ℕ → Prop}
    (path : EqvGen (Edge price b enabled) x y) :
    ∃ requests : List ℕ, (∀ c ∈ requests, Suitable price b enabled c) ∧
      ∀ P : ℕ → Prop, (∀ n, P n ↔ P (shortcutStep n)) →
        (∀ c ∈ requests, Q P c) → (P x ↔ P y) := by
  induction path with
  | rel x y step =>
    rcases step with ord|⟨accept,positive,unit,fee,last⟩
    · exact ⟨[],by simp,fun P inv _ => by simpa only [ord] using inv x⟩
    · refine ⟨[x],?_,?_⟩
      · intro c inList
        have equal := List.mem_singleton.mp inList
        subst c
        exact ⟨accept,positive,unit,fee⟩
      · intro P inv proof
        simpa only [last,Q] using proof x (List.mem_singleton_self _)
  | refl x => exact ⟨[],by simp,fun _ _ _ => Iff.rfl⟩
  | symm x y _ ih =>
    obtain ⟨requests,checks,labels⟩ := ih
    exact ⟨requests,checks,fun P inv proof => (labels P inv proof).symm⟩
  | trans x y z _ _ ih1 ih2 =>
    obtain ⟨left,checksL,labelsL⟩ := ih1
    obtain ⟨right,checksR,labelsR⟩ := ih2
    refine ⟨left++right,?_,?_⟩
    · intro c member
      rcases List.mem_append.mp member with loc|loc
      · exact checksL c loc
      · exact checksR c loc
    · intro P inv proof
      exact (labelsL P inv fun c cm => proof c (List.mem_append_left right cm)).trans
        (labelsR P inv fun c cm => proof c (List.mem_append_right left cm))

theorem uniform_iff_finite {price : ℕ → ℕ} {b : ℕ} {enabled : ℕ → Prop} :
    Uniform price b enabled ↔ ∃ reqs, Receipt price b enabled reqs := by
  constructor
  · intro all
    exact finite_labels ((uniform_iff_connected price b enabled).mp all)
  · rintro ⟨reqs,checks,pays⟩ P inv below
    apply pays P inv
    intro c member
    obtain ⟨yes,pos,unit,fee⟩ := checks c member
    exact below c yes pos unit fee

#print axioms uniform_iff_finite
end CollatzConjecture.Row314FiniteReceiptCatalog

namespace CollatzConjecture.Row314FiniteReceiptCatalog

open TriplingReceiverUnionGraph (Uniform)
open Row314ReceiptSelection (Avoids)
open Row314CertifiedBudgetRank (Discounted Supports weight)

theorem avoiding_uniform {price : ℕ → ℕ} {active : ℕ → Prop} {forbidden target : ℕ}
    (safe : Avoids active (fun y => Receipt price y (fun _ => True)) forbidden target)
    (activeTarget : active target) :
    Uniform price target (fun x => ¬active x ∧ x≠forbidden) := by
  intro P inv below
  have discharge : ∀ c, Avoids active (fun y => Receipt price y (fun _ => True)) forbidden c →
      active c ∨ (0<c ∧ c%9=1 ∧ price c<price target) → price c≤price target → ThreeLowPairRank.Q P c := by
    intro c tree
    induction tree with
    | leaf distinct inactive =>
      intro admissible _
      rcases admissible.resolve_left inactive with ⟨pos,unit,fee⟩
      exact below _ ⟨inactive,distinct⟩ pos unit fee
    | checked _ receipt children ih =>
      intro _ cap
      apply receipt.2 P inv
      intro x member
      obtain ⟨_,pos,unit,fee⟩ := receipt.1 x member
      have lower := fee.trans_le cap
      exact ih x member (.inr ⟨pos,unit,lower⟩) lower.le
  exact discharge target safe (.inl activeTarget) le_rfl

theorem avoids_iff_uniform {price : ℕ → ℕ} {active : ℕ → Prop} {forbidden target : ℕ}
    (activeTarget : active target) (distinct : target≠forbidden) :
    Avoids active (fun y => Receipt price y (fun _ => True)) forbidden target ↔
      Uniform price target (fun x => ¬active x ∧ x≠forbidden) := by
  refine ⟨fun safe => avoiding_uniform safe activeTarget, ?_⟩
  intro leaves
  obtain ⟨requests,receipt⟩ := uniform_iff_finite.mp leaves
  refine .checked distinct ⟨?_,receipt.2⟩ ?_
  · intro x member
    exact ⟨trivial,(receipt.1 x member).2⟩
  · intro x member
    exact .leaf (receipt.1 x member).1.2 (receipt.1 x member).1.1

noncomputable def leafPrice (W : ℕ → ℕ) (M : ℕ → Prop) (forbidden limit x : ℕ) : ℕ :=
  open Classical in
  if ¬Discounted W M x ∧ x≠forbidden then W x else limit

theorem leaf_price_lt {W : ℕ → ℕ} {M : ℕ → Prop} {forbidden limit x : ℕ} :
    leafPrice W M forbidden limit x<limit ↔ ¬Discounted W M x ∧ x≠forbidden ∧ W x<limit := by
  classical
  unfold leafPrice
  by_cases eligible : ¬Discounted W M x ∧ x≠forbidden
  · simp [eligible]
  · simp only [eligible,ite_false,Nat.lt_irrefl,false_iff]
    rintro ⟨hd,ne,_⟩
    exact eligible ⟨hd,ne⟩

theorem avoids_iff_leaf_budget {W : ℕ → ℕ} {M : ℕ → Prop} {forbidden target limit : ℕ}
    (active : Discounted W M target) (distinct : target≠forbidden)
    (even : weight W M target=2*limit) :
    Avoids (Discounted W M) (fun y => Receipt (weight W M) y (fun _ => True)) forbidden target ↔
      Supports (leafPrice W M forbidden limit) target limit := by
  classical
  rw [avoids_iff_uniform active distinct]
  constructor
  · intro uniform P inv paid
    apply uniform P inv
    intro x eligible pos unit fee
    have odd : weight W M x=2*W x+1 := by simp [weight,eligible.1]
    apply paid x pos unit
    apply leaf_price_lt.mpr
    exact ⟨eligible.1,eligible.2,by omega⟩
  · intro support P inv paid
    apply support P inv
    intro x pos unit fee
    obtain ⟨inactive,diff,strict⟩ := leaf_price_lt.mp fee
    have odd : weight W M x=2*W x+1 := by simp [weight,inactive]
    exact paid x ⟨inactive,diff⟩ pos unit (by omega)

#print axioms avoids_iff_uniform
#print axioms avoids_iff_leaf_budget
end CollatzConjecture.Row314FiniteReceiptCatalog

namespace CollatzConjecture.Row314FiniteReceiptCatalog

open Relation
open TriplingReceiverUnionGraph (Uniform)
open Row314ReceiptSelection (ValidAt Increasing simultaneous_selection_iff)
open Row314CertifiedBudgetRank (Discounted Supports weight ceiling)
open Row314FundedBasin (Path supports_iff_path)

theorem discounted_uniform {W : ℕ → ℕ} {M : ℕ → Prop} {c : ℕ}
    (active : Discounted W M c) : Uniform (weight W M) c (fun _ => True) := by
  classical
  intro P inv below
  apply active.2 P inv
  intro x pos unit fee
  have bound := ceiling W M x
  have current : weight W M c=2*Row314CertifiedBudgetRank.budget W M c := by simp [weight,active]
  exact below x trivial pos unit (by omega)

theorem no_return_iff_leaf_paths {W : ℕ → ℕ} {M : ℕ → Prop} {B H J T : ℕ}
    (activeH : Discounted W M H) (activeJ : Discounted W M J)
    (distinctH : H≠B) (distinctJ : J≠B)
    (evenH : weight W M H=2*T) (evenJ : weight W M J=2*T) :
    (∃ E, ValidAt (Discounted W M) (fun y => Receipt (weight W M) y (fun _ => True)) E ∧
      (∀ ⦃x y⦄, E x y → weight W M x<weight W M y) ∧
      ¬ReflTransGen E B H ∧ ¬ReflTransGen E B J) ↔
    Path (leafPrice W M B T) T H (9*H-1) ∧ Path (leafPrice W M B T) T J (9*J-1) := by
  have original : ValidAt (Discounted W M) (fun y => Receipt (weight W M) y (fun _ => True))
      (fun x y => weight W M x<weight W M y) := by
    intro y active
    obtain ⟨reqs,receipt⟩ := uniform_iff_finite.mp (discounted_uniform active)
    exact ⟨reqs,receipt,fun x member => (receipt.1 x member).2.2.2⟩
  have order : Increasing (weight W M) (fun y => Receipt (weight W M) y (fun _ => True)) :=
    fun _ _ receipt x member => (receipt.1 x member).2.2.2
  rw [simultaneous_selection_iff original order (by intro x y h; exact h),
    avoids_iff_leaf_budget activeH distinctH evenH, avoids_iff_leaf_budget activeJ distinctJ evenJ,
    supports_iff_path, supports_iff_path]

#print axioms discounted_uniform
#print axioms no_return_iff_leaf_paths
end CollatzConjecture.Row314FiniteReceiptCatalog

namespace CollatzConjecture.Row314FiniteReceiptCatalog

open Row314CertifiedBudgetRank (Discounted Supports weight budget ceiling)

theorem previous_support_iff_odd_leaves {W : ℕ → ℕ} {M : ℕ → Prop} {buyer limit : ℕ} :
    Supports W buyer limit ↔ Supports (leafPrice W M 0 limit) buyer limit := by
  classical
  constructor
  · intro support P inv paid
    apply support P inv
    have pays : ∀ k c, W c=k → W c<limit → 0<c → c%9=1 → ThreeLowPairRank.Q P c := by
      intro k
      induction k using Nat.strong_induction_on with
      | ind k ih =>
        intro c amount fee pos unit
        by_cases active : Discounted W M c
        · apply active.2 P inv
          have tagged : weight W M c=2*budget W M c := by simp [weight,active]
          have maxPrice := ceiling W M c
          have cap : budget W M c≤W c := by omega
          intro d dp du prior
          have lessOld : W d<W c := prior.trans_le cap
          exact ih (W d) (lessOld.trans_le amount.le) d rfl (lessOld.trans fee) dp du
        · exact paid c pos unit (leaf_price_lt.mpr ⟨active,pos.ne',fee⟩)
    exact fun c pos unit fee => pays (W c) c rfl fee pos unit
  · intro support P inv paid
    exact support P inv (fun c pos unit fee => paid c pos unit (leaf_price_lt.mp fee).2.2)

#print axioms previous_support_iff_odd_leaves
end CollatzConjecture.Row314FiniteReceiptCatalog


namespace CollatzConjecture.Row314SingleNewGate

open Relation
variable {Vertex : Type*}

private theorem labels {R : Vertex → Vertex → Prop} {P : Vertex → Prop}
    (edge : ∀ ⦃x y⦄, R x y → (P x ↔ P y)) {x y : Vertex} (path : EqvGen R x y) : P x ↔ P y := by
  induction path with
  | rel _ _ step => exact edge step
  | refl _ => exact Iff.rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ first second => exact first.trans second

def Add (R : Vertex → Vertex → Prop) (a b x y : Vertex) : Prop := R x y ∨ (x=a ∧ y=b)

private theorem labels_added {R : Vertex → Vertex → Prop} {P : Vertex → Prop}
    (edge : ∀ ⦃x y⦄, R x y → (P x ↔ P y)) {a b x y : Vertex}
    (bridge : P a ↔ P b) (path : EqvGen (Add R a b) x y) : P x ↔ P y := by
  apply labels _ path
  intro x y link
  rcases link with past|⟨rfl,rfl⟩
  · exact edge past
  · exact bridge

private theorem component_label {R : Vertex → Vertex → Prop} (root : Vertex)
    {x y : Vertex} (edge : R x y) : EqvGen R root x ↔ EqvGen R root y :=
  ⟨fun h => .trans _ _ _ h (.rel _ _ edge),fun h => .trans _ _ _ h (.symm _ _ (.rel _ _ edge))⟩

theorem crossing {R : Vertex → Vertex → Prop} {a b x y : Vertex}
    (path : EqvGen (Add R a b) x y) (apart : ¬EqvGen R x y) :
    (EqvGen R x a ∧ EqvGen R y b) ∨ (EqvGen R x b ∧ EqvGen R y a) := by
  classical
  have union := labels_added (P:=fun z => EqvGen R a z ∨ EqvGen R b z)
    (fun _ _ h => or_congr (component_label a h) (component_label b h))
    (iff_of_true (.inl (.refl _)) (.inr (.refl _))) path
  by_cases startA : EqvGen R x a
  · have hit := union.mp (.inl (.symm _ _ startA))
    refine .inl ⟨startA,.symm _ _ ?_⟩
    exact hit.resolve_left (fun finishA => apart (.trans _ _ _ startA finishA))
  · by_cases startB : EqvGen R x b
    · have hit := union.mp (.inr (.symm _ _ startB))
      refine .inr ⟨startB,.symm _ _ ?_⟩
      exact hit.resolve_right (fun finishB => apart (.trans _ _ _ startB finishB))
    · have single := labels_added (fun _ _ h => component_label x h) (iff_of_false startA startB) path
      exact (apart (single.mp (.refl _))).elim

theorem same_side {R : Vertex → Vertex → Prop} {a b x y z : Vertex}
    (first : EqvGen (Add R a b) x z) (second : EqvGen (Add R a b) y z)
    (priorFirst : ¬EqvGen R x z) (priorSecond : ¬EqvGen R y z) : EqvGen R x y := by
  rcases crossing first priorFirst with ⟨xa,zb⟩|⟨xb,za⟩
  · rcases crossing second priorSecond with ⟨ya,_⟩|⟨yb,za⟩
    · exact .trans _ _ _ xa (.symm _ _ ya)
    · exact (priorFirst (.trans _ _ _ xa (.symm _ _ za))).elim
  · rcases crossing second priorSecond with ⟨ya,zb⟩|⟨yb,_⟩
    · exact (priorFirst (.trans _ _ _ xb (.symm _ _ zb))).elim
    · exact .trans _ _ _ xb (.symm _ _ yb)

theorem same_side_of_single_new {R S : Vertex → Vertex → Prop} {a b x y z : Vertex}
    (single : ∀ ⦃i j⦄, S i j → R i j ∨ (i=a ∧ j=b))
    (first : EqvGen S x z) (second : EqvGen S y z)
    (priorFirst : ¬EqvGen R x z) (priorSecond : ¬EqvGen R y z) : EqvGen R x y := by
  have lift {u v} (path : EqvGen S u v) : EqvGen (Add R a b) u v := by
    induction path with
    | rel _ _ h => exact .rel _ _ (single h)
    | refl _ => exact .refl _
    | symm _ _ _ ih => exact .symm _ _ ih
    | trans _ _ _ _ _ ih1 ih2 => exact .trans _ _ _ ih1 ih2
  exact same_side (lift first) (lift second) priorFirst priorSecond

#print axioms same_side_of_single_new
end CollatzConjecture.Row314SingleNewGate

namespace CollatzConjecture.Row314FiniteReceiptCatalog

open Relation
open Row314CertifiedBudgetRank (Discounted)
open Row314FundedBasin (Path)
open TriplingReceiverUnionGraph (Edge)

def LeafEdge (W : ℕ → ℕ) (M : ℕ → Prop) (B cutoff x y : ℕ) : Prop :=
  y=shortcutStep x ∨ (¬Discounted W M x ∧ x≠B ∧ 0<x ∧ x%9=1 ∧ W x<cutoff ∧ y=9*x-1)

theorem funded_path_iff_leaf_edges {W : ℕ → ℕ} {M : ℕ → Prop} {B cutoff x y : ℕ} :
    Path (leafPrice W M B cutoff) cutoff x y ↔ EqvGen (LeafEdge W M B cutoff) x y := by
  change EqvGen (Edge (fun n => if n=0 then cutoff else leafPrice W M B cutoff n) 0 (fun _ => True))
    x y ↔ _
  have edge {a b : ℕ} : Edge (fun n => if n=0 then cutoff else leafPrice W M B cutoff n) 0
      (fun _ => True) a b ↔ LeafEdge W M B cutoff a b := by
    constructor
    · rintro (ordinary|⟨_,pos,unit,fee,gate⟩)
      · exact .inl ordinary
      · have lower : leafPrice W M B cutoff a<cutoff := by simpa [pos.ne'] using fee
        obtain ⟨active,distinct,fit⟩ := leaf_price_lt.mp lower
        exact .inr ⟨active,distinct,pos,unit,fit,gate⟩
    · rintro (ordinary|⟨active,distinct,pos,unit,fit,gate⟩)
      · exact .inl ordinary
      · have fee := leaf_price_lt.mpr ⟨active,distinct,fit⟩
        exact .inr ⟨True.intro,pos,unit,by simpa [pos.ne'] using fee,gate⟩
  have iffClosure {R S : ℕ → ℕ → Prop} (map : ∀ ⦃a b⦄, R a b → S a b) {a b : ℕ}
      (h : EqvGen R a b) : EqvGen S a b := by
    induction h with
    | rel x y st => exact .rel x y (map st)
    | refl x => exact .refl x
    | symm x y _ ih => exact .symm x y ih
    | trans x y z _ _ ih1 ih2 => exact .trans x y z ih1 ih2
  exact ⟨iffClosure (fun _ _ e => edge.mp e),iffClosure (fun _ _ e => edge.mpr e)⟩

theorem at_most_one_new_leaf {W : ℕ → ℕ} {M : ℕ → Prop} {B T address x y z : ℕ}
    (unique : ∀ c, ¬Discounted W M c → c≠B → 0<c → c%9=1 → W c=T → c=address)
    (first : Path (leafPrice W M B (T+1)) (T+1) x z)
    (second : Path (leafPrice W M B (T+1)) (T+1) y z)
    (firstApart : ¬Path (leafPrice W M B T) T x z)
    (secondApart : ¬Path (leafPrice W M B T) T y z) :
    Path (leafPrice W M B T) T x y := by
  rw [funded_path_iff_leaf_edges] at first second firstApart secondApart ⊢
  refine Row314SingleNewGate.same_side_of_single_new (a:=address) (b:=9*address-1)
    ?_ first second firstApart secondApart
  intro a b paid
  rcases paid with ord|⟨inactive,distinct,pos,unit,fee,gate⟩
  · exact .inl (.inl ord)
  · rcases lt_or_eq_of_le (Nat.le_of_lt_succ fee) with old|top
    · exact .inl (.inr ⟨inactive,distinct,pos,unit,old,gate⟩)
    · have known := unique a inactive distinct pos unit top
      exact .inr ⟨known,gate.trans (congrArg (fun c => 9*c-1) known)⟩

#print axioms funded_path_iff_leaf_edges
#print axioms at_most_one_new_leaf
end CollatzConjecture.Row314FiniteReceiptCatalog

namespace CollatzConjecture.Row314FiniteReceiptCatalog

open Relation
open Row314CertifiedBudgetRank (Discounted Supports)
open Row314FundedBasin (Path supports_iff_path)

theorem earlier_buyer_path_of_first_common_layer {W : ℕ → ℕ} {M : ℕ → Prop} {B H J T address : ℕ}
    (unique : ∀ c, ¬Discounted W M c → c≠B → 0<c → c%9=1 → W c=T → c=address)
    (oldLeft : ¬Supports W H T) (oldRight : ¬Supports W J T)
    (lowerH : Path (leafPrice W M B T) T B H)
    (lowerJ : Path (leafPrice W M B T) T (9*B-1) J)
    (upper : Path (leafPrice W M B T) T (9*H-1) (9*J-1))
    (newUpper : Path (leafPrice W M B (T+1)) (T+1) (9*H-1) (9*J-1))
    (newLeft : Path (leafPrice W M B (T+1)) (T+1) H (9*H-1))
    (newRight : Path (leafPrice W M B (T+1)) (T+1) J (9*J-1)) :
    Path (leafPrice W M B T) T B (9*B-1) := by
  have noOld {c} (none : ¬Supports W c T) : ¬Path (leafPrice W M B T) T c (9*c-1) := by
    intro path
    have hit := (supports_iff_path ..).mpr path
    exact none (fun P inv paid => hit P inv (fun d dp du fee => paid d dp du (leaf_price_lt.mp fee).2.2))
  have rightToSame : Path (leafPrice W M B (T+1)) (T+1) J (9*H-1) :=
    EqvGen.trans _ _ _ newRight (EqvGen.symm _ _ newUpper)
  have priorRightApart : ¬Path (leafPrice W M B T) T J (9*H-1) :=
    fun p => noOld oldRight (EqvGen.trans _ _ _ p upper)
  have same := at_most_one_new_leaf unique newLeft rightToSame (noOld oldLeft) priorRightApart
  exact EqvGen.trans _ _ _ lowerH (EqvGen.trans _ _ _ same (EqvGen.symm _ _ lowerJ))

#print axioms earlier_buyer_path_of_first_common_layer
end CollatzConjecture.Row314FiniteReceiptCatalog

namespace CollatzConjecture.Row314FiniteReceiptCatalog

open Relation
open Row314CertifiedBudgetRank (Discounted Supports)
open Row314FundedBasin (Path supports_iff_path)

theorem support_without_b_of_earlier_b_path {W : ℕ → ℕ} {M : ℕ → Prop} {B T x : ℕ}
    (paid : Supports W x (T+1)) (earlier : Path (leafPrice W M B T) T B (9*B-1)) :
    Path (leafPrice W M B (T+1)) (T+1) x (9*x-1) := by
  apply (supports_iff_path ..).mp
  intro P inv below
  have allowed := (previous_support_iff_odd_leaves (M:=M)).mp paid
  apply allowed P inv
  intro c cp cu fee
  obtain ⟨inactive,_,fit⟩ := leaf_price_lt.mp fee
  by_cases equal : c=B
  · subst c
    apply (supports_iff_path ..).mpr earlier P inv
    intro d dp du earlierFee
    obtain ⟨leaf,distinct,strict⟩ := leaf_price_lt.mp earlierFee
    exact below d dp du (leaf_price_lt.mpr ⟨leaf,distinct,strict.trans (Nat.lt_succ_self _)⟩)
  · exact below c cp cu (leaf_price_lt.mpr ⟨inactive,equal,fit⟩)

#print axioms support_without_b_of_earlier_b_path
end CollatzConjecture.Row314FiniteReceiptCatalog

namespace CollatzConjecture.Row314LeafTariff

open Row314CertifiedBudgetRank (Discounted Supports)
open private attained from Collatz.Community.Ledger.Row314CertifiedBudgetRank

private theorem at_own_budget {W : ℕ → ℕ} {M : ℕ → Prop} {c : ℕ}
    (selected : M c) (support : Supports W c (W c)) : Discounted W M c := by
  rcases attained W M c with equal|paid
  · exact ⟨selected,by rw [equal]; exact support⟩
  · exact paid

end CollatzConjecture.Row314LeafTariff

namespace CollatzConjecture.Row314StackedFeeIsolation

open TriplingNineStackedThree (Free tier weight rank)
open private free_mod tier_mod from Collatz.Community.Ledger.TriplingNineStackedThree

private def slope (n : ℕ) : ℕ := if Free n then weight (tier n) else 152*weight 5

private theorem slope_period (n : ℕ) : slope (n%576)=slope n := by simp [slope,free_mod,tier_mod]

private theorem rank_eq (n : ℕ) : rank n=slope n*n := by
  unfold TriplingNineStackedThree.rank slope
  split_ifs <;> ac_rfl

private theorem slope_pos (n : ℕ) : 0<slope n := by
  unfold slope
  split
  · unfold TriplingNineStackedThree.weight
    split <;> decide
  · decide

private theorem rank_residue (n : ℕ) : rank (n%576)%576=rank n%576 := by
  rw [rank_eq,rank_eq,slope_period,Nat.mul_mod (slope n) n 576,
    Nat.mul_mod (slope n) (n%576) 576,Nat.mod_mod]

private def decode : ℕ → ℕ
  | 428 => weight 1
  | 376 => weight 2
  | 118 | 406 => weight 3
  | 184 => weight 4
  | 88 => weight 5
  | 128 | 416 => 152*weight 5
  | _ => 1

private theorem residue_determines_slope :
    ∀ i : Fin 64, slope (1+9*i.val)=decode (rank (1+9*i.val)%576) := by
  decide +kernel

theorem rank_injective_on_unit {x y : ℕ} (unitX : x%9=1) (unitY : y%9=1)
    (equal : rank x=rank y) : x=y := by
  have period {n : ℕ} (unit : n%9=1) : ∃ i : Fin 64, n%576=1+9*i.val := by
    have rem : (n%576)%9=1 := by rwa [Nat.mod_mod_of_dvd _ (by decide : 9 ∣ 576)]
    have cap := Nat.mod_lt n (by decide : 0<576)
    refine ⟨⟨(n%576)/9,by omega⟩,?_⟩
    change n%576=1+9*((n%576)/9)
    omega
  obtain ⟨i,xi⟩ := period unitX
  obtain ⟨j,yj⟩ := period unitY
  have tag : rank (x%576)%576=rank (y%576)%576 := by
    rw [rank_residue,rank_residue,equal]
  have same : slope (1+9*i.val)=slope (1+9*j.val) := by
    rw [residue_determines_slope i,residue_determines_slope j]
    simpa only [xi,yj] using congrArg decode tag
  have sameSlope : slope x=slope y := by
    rw [←slope_period x,←slope_period y,xi,yj]
    exact same
  rw [rank_eq,rank_eq,←sameSlope] at equal
  exact Nat.eq_of_mul_eq_mul_left (slope_pos x) equal

#print axioms rank_injective_on_unit
end CollatzConjecture.Row314StackedFeeIsolation

namespace CollatzConjecture.Row314OldOffBottomFeeIsolation

open TriplingNineStackedThree (Bottom)
open Row314PrepaidFrontier (old)
open ThreeRow224Closed (scale)
open Row314BatchRetainedShield (K)
open private factor_old from Collatz.Community.Ledger.ThreeLowPairRank
open private cap off_price from Collatz.Community.Ledger.ThreeHeightSixFullRank
open private tariff from Collatz.Community.Ledger.Row314TwoFamilyIndependentPointed

set_option exponentiation.threshold 8192
set_option maxRecDepth 30000
set_option maxHeartbeats 12000000

private abbrev s := ThreeLowPairRank.step ThreeRow303Closed.budget
private abbrev bottomCeiling := Row314TariffBottom.ceiling Row314FootRank.high
private abbrev fullFactor := (K*bottomCeiling)*(scale^4*((s*s)*cap))

private theorem original_fee_off_bottom {b : ℕ} (outside : ¬Bottom b) :
    old b = fullFactor*TriplingNineStackedThree.rank b := by
  have row : b%288≠82 := fun eq => outside (Or.inr (Or.inr eq))
  have priced : old b=(K*bottomCeiling)*Row224FourHeights.weight scale b :=
    ThreeRow314Price.at_protected (fun hit => row hit.2)
  have inactive : ¬ThreeRow224Price.Live b := fun hit =>
    outside (hit.2.elim Or.inl (fun eq => Or.inr (Or.inr eq)))
  have notCheap : ¬ThreeCompanionSevenRank.Cheap7 b := by
    rintro (⟨r,_⟩ | ⟨r,_⟩ | ⟨r,_⟩)
    · exact outside (Or.inl r)
    · exact outside (Or.inr (Or.inl r))
    · exact outside (Or.inr (Or.inr r))
  rw [priced,Row224FourHeights.weight,ThreeRow224Price.W,ite_eq_right inactive]
  simp only [ThreeRow303Closed.weight,ThreeLowPairRank.W,
    factor_old _ b (Or.inl notCheap),off_price b outside,s,fullFactor]
  ac_rfl

theorem old_injective_off_bottom {x y : ℕ}
    (offX : ¬Bottom x) (offY : ¬Bottom y) (unitX : x%9=1) (unitY : y%9=1)
    (equal : old x=old y) : x=y := by
  rw [original_fee_off_bottom offX,original_fee_off_bottom offY] at equal
  have coefficients : TriplingNineStackedThree.rank x=TriplingNineStackedThree.rank y :=
    Nat.eq_of_mul_eq_mul_left (by decide +kernel : 0<fullFactor) equal
  exact Row314StackedFeeIsolation.rank_injective_on_unit unitX unitY coefficients

theorem off_bottom_fee_large_multiple {c : ℕ} (outside : ¬Bottom c) : (2:ℕ)^809∣old c := by
  rw [original_fee_off_bottom outside]
  exact dvd_mul_of_dvd_left (by decide +kernel : (2:ℕ)^809∣fullFactor) _

#print axioms old_injective_off_bottom
#print axioms off_bottom_fee_large_multiple
end CollatzConjecture.Row314OldOffBottomFeeIsolation

namespace CollatzConjecture.Row314LeafTariff

open TriplingNineStackedThree (Bottom)
open Row314CertifiedBudgetRank (Discounted Supports)
open Row314ExternalBudget (previous)
open Row314PrepaidFrontier (old)
open Row314ResidualBuyerRank (Live)

private theorem fee_retained_of_inactive_of_not_live {c : ℕ}
    (inactive : ¬Discounted previous (fun n => ¬Live n) c) (notLive : ¬Live c) : previous c=old c := by
  classical
  by_cases paid : c≤old c ∧ Row314PrepaidRank.Certificate old c
  · have physical : previous c=c := Row314PrepaidRank.at_prepaid paid.1 paid.2
    have support : Supports previous c (previous c) := by
      rw [physical]
      exact Row314OriginalWallet.supports_iff.mpr paid.2
    exact (inactive (at_own_budget notLive support)).elim
  · change Row314PrepaidRank.weight old c=old c
    simp [Row314PrepaidRank.weight,paid]

private theorem not_live_off_bottom {c : ℕ} (outside : ¬Bottom c) : ¬Live c := by
  intro live
  apply outside
  have row := (Row314ResidualBuyerRank.live_facts live).1
  exact .inr (.inr (by omega))

end CollatzConjecture.Row314LeafTariff

namespace CollatzConjecture.Row314OldEarlierRows

open Row314CertifiedBudgetRank (Supports)
open Row314PrepaidFrontier (old)
open Row314BatchRetainedShield (stock K)
open ThreeRow224Closed (scale)
open private Extra from Collatz.Community.Ledger.Row314CrossedFloorBatchCriterion
open private tariff from Collatz.Community.Ledger.Row314TwoFamilyIndependentPointed
open private inherits from Collatz.Community.Ledger.ThreeRow224Price
open private retained from Collatz.Community.Ledger.ThreeLowPairRank

set_option exponentiation.threshold 8192
set_option maxRecDepth 30000

private abbrev bottomCeiling := Row314TariffBottom.ceiling Row314FootRank.high

private theorem protected_fee {b : ℕ} (outside : ¬(ThreeRow224Price.Live b ∧ b%288=82)) :
    old b=(K*bottomCeiling)*Row224FourHeights.weight scale b := ThreeRow314Price.at_protected outside

private theorem protected_earlier_below {P : ℕ → Prop} {b : ℕ}
    (outside : ¬(ThreeRow224Price.Live b ∧ b%288=82))
    (paid : TriplingAgreementBelowWith old P b) :
    TriplingAgreementBelowWith (Row224FourHeights.weight scale) P b := by
  have cap (c : ℕ) : old c≤(K*bottomCeiling)*Row224FourHeights.weight scale c := by
    have stockBound : stock c≤bottomCeiling*Row224FourHeights.weight scale c :=
      ThreeRow314Price.weight_le tariff.bounded c
    exact (Row314BatchMixedPrice.ceiling Extra c).trans
      ((Nat.mul_le_mul_left K stockBound).trans_eq (Nat.mul_assoc ..).symm)
  intro c pos unit cost
  apply paid c pos unit
  rw [protected_fee outside]
  exact (cap c).trans_lt (Nat.mul_lt_mul_of_pos_left cost (by decide +kernel))

theorem old_support_earlier_row {b : ℕ} (row : b%288=244 ∨ b%144=91) : Supports old b (old b) := by
  have off314 : b%288≠82 := by rcases row with r|r <;> omega
  intro P inv paid
  have lower := protected_earlier_below (fun hit => off314 hit.2) paid
  rcases row with left|right
  · obtain ⟨k,rfl⟩ : ∃ k, b=244+288*k := ⟨b/288,by omega⟩
    exact ThreeRow224Closed.row224 inv k lower
  · obtain ⟨k,rfl⟩ : ∃ k, b=91+144*k := ⟨b/144,by omega⟩
    exact ThreeRow224Closed.row303 inv k lower

theorem old_support_protected_row314 {b : ℕ} (row : b%288=82)
    (off : ¬ThreeRow224Price.Live b) : Supports old b (old b) := by
  intro P inv paid
  apply retained (D:=ThreeRow303Closed.budget) inv (.inr (.inr row))
    (fun openComparison => off ⟨openComparison,.inr row⟩)
  apply inherits (by decide +kernel : 0<scale^4)
    (fun n => Nat.pow_le_pow_right (by decide : 0<scale) (Row224FourHeights.grade_le n)) off
  exact protected_earlier_below (fun hit => off hit.1) paid

theorem protected_fee_bulk {b : ℕ} (outside : ¬(ThreeRow224Price.Live b ∧ b%288=82)) :
    (2:ℕ)^32∣old b := by
  rw [protected_fee outside]
  exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (by decide +kernel : (2:ℕ)^32∣bottomCeiling) _) _

#print axioms old_support_earlier_row
#print axioms old_support_protected_row314
#print axioms protected_fee_bulk
end CollatzConjecture.Row314OldEarlierRows

namespace CollatzConjecture.Row314LeafTariff

open TriplingNineStackedThree (Bottom)
open Row314CertifiedBudgetRank (Discounted Supports)
open Row314ExternalBudget (previous)
open Row314ResidualBuyerRank (Live)

theorem inactive_bottom_is_row314 {c : ℕ}
    (inactive : ¬Discounted previous (fun n => ¬Live n) c) (bottom : Bottom c) : c%288=82 := by
  by_contra off
  have early : c%288=244 ∨ c%144=91 := by
    rcases bottom with row | row | last
    · exact .inl row
    · exact .inr row
    · exact (off last).elim
  have notLive : ¬Live c := fun live => off (by have phase := (Row314ResidualBuyerRank.live_facts live).1; omega)
  have retained := fee_retained_of_inactive_of_not_live inactive notLive
  have support : Supports previous c (previous c) := by
    rw [retained]
    exact Row314OriginalWallet.supports_iff.mpr (Row314OldEarlierRows.old_support_earlier_row early)
  exact inactive (at_own_budget notLive support)

#print axioms inactive_bottom_is_row314
end CollatzConjecture.Row314LeafTariff


namespace CollatzConjecture.Row314FeeFingerprint

inductive Signature (K c amount : ℕ) : Prop
  | physical (phase : c%576=82) (value : amount=c)
  | scaled {e q : ℕ} (phase : c%288=82) (cap : e≤807)
      (coefficient : q=1 ∨ q=2917 ∧ e=763) (unit : e=0 → c%576=370)
      (value : amount=K*(2^e*(q*c)))

private theorem factor_even_address {c : ℕ} (phase : c%288=82) : c=2*(c/2) ∧ (c/2)%2=1 := by
  have mod4 : c%4=2 := by omega
  omega

private theorem odd_product {a b : ℕ} (aOdd : a%2=1) (bOdd : b%2=1) : (a*b)%2=1 := by
  rw [Nat.mul_mod,aOdd,bOdd]

private theorem scaled_factor {K c e q : ℕ} (phase : c%288=82) (kOdd : K%2=1)
    (coefficient : q=1 ∨ q=2917 ∧ e=763) :
    K*(2^e*(q*c))=2^(e+1)*(K*q*(c/2)) ∧ (K*q*(c/2))%2=1 := by
  have fact := factor_even_address phase
  have qOdd : q%2=1 := by rcases coefficient with rfl|⟨rfl,_⟩ <;> decide
  refine ⟨?_,odd_product (odd_product kOdd qOdd) fact.2⟩
  rw [pow_succ]
  nth_rw 1 [fact.1]
  ring

private theorem smaller_odd_power_impossible {i j u v : ℕ} (lt : i<j) (odd : u%2=1)
    (same : 2^i*u=2^j*v) : False := by
  obtain ⟨k,delta⟩ : ∃ k, j=i+(k+1) := ⟨j-i-1,by omega⟩
  rw [delta,pow_add] at same
  have canceled : u=2^(k+1)*v := Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos _) (by
    simpa only [Nat.mul_assoc] using same)
  rw [canceled,pow_succ,Nat.mul_mod _ v 2,Nat.mul_mod (2^k) 2 2] at odd
  simp at odd

private theorem same_exponent {i j u v : ℕ} (uOdd : u%2=1) (vOdd : v%2=1)
    (same : 2^i*u=2^j*v) : i=j := by
  rcases lt_trichotomy i j with lower|equal|higher
  · exact (smaller_odd_power_impossible lower uOdd same).elim
  · exact equal
  · exact (smaller_odd_power_impossible higher vOdd same.symm).elim

theorem not_large_multiple {K c amount : ℕ} (normalized : K%576=1)
    (data : Signature K c amount) : ¬(2:ℕ)^809∣amount := by
  have kOdd : K%2=1 := by omega
  rintro ⟨factor,equal⟩
  cases data with
  | physical phase value =>
    have row : c%288=82 := by omega
    have decomposed := factor_even_address row
    have relation : 2^1*(c/2)=2^809*factor := by
      calc
        2^1*(c/2)=c := by simpa only [pow_one] using decomposed.1.symm
        _=amount := value.symm
        _=2^809*factor := equal
    exact smaller_odd_power_impossible (by decide : 1<809) decomposed.2 relation
  | @scaled e q phase top coefficient _ value =>
    have decomposed := scaled_factor (K:=K) phase kOdd coefficient
    exact smaller_odd_power_impossible (show e+1<809 by omega) decomposed.2
      (decomposed.1.symm.trans (value.symm.trans equal))

private theorem physical_scaled_apart {K x y e q : ℕ} (normalized : K%576=1)
    (physical : x%576=82) (phase : y%288=82) (coefficient : q=1 ∨ q=2917 ∧ e=763)
    (unit : e=0 → y%576=370) (same : x=K*(2^e*(q*y))) : False := by
  have xPhase : x%288=82 := by omega
  have xFactor := factor_even_address xPhase
  have kOdd : K%2=1 := by omega
  have yFactor := scaled_factor (K:=K) phase kOdd coefficient
  have exponents : 1=e+1 := same_exponent xFactor.2 yFactor.2
    ((by simpa only [pow_one] using xFactor.1.symm : 2^1*(x/2)=x).trans (same.trans yFactor.1))
  have zero : e=0 := by omega
  have noOdd : q=1 := coefficient.resolve_right (fun rare => by omega)
  have fee : x=K*y := by simpa [zero,noOdd] using same
  have clash := congrArg (· % 576) fee
  rw [physical,Nat.mul_mod,normalized,unit zero] at clash
  norm_num at clash

theorem same_signature {K x y amount : ℕ} (normalized : K%576=1)
    (first : Signature K x amount) (second : Signature K y amount) : x=y := by
  have kOdd : K%2=1 := by omega
  have kPos : 0<K := by omega
  cases first with
  | physical xPhase xValue =>
    cases second with
    | physical _ yValue => exact xValue.symm.trans yValue
    | scaled yPhase _ yCoefficient yUnit yValue =>
      exact (physical_scaled_apart normalized xPhase yPhase yCoefficient yUnit (xValue.symm.trans yValue)).elim
  | @scaled e q xPhase _ xCoefficient xUnit xValue =>
    cases second with
    | physical yPhase yValue =>
      exact (physical_scaled_apart normalized yPhase xPhase xCoefficient xUnit (yValue.symm.trans xValue)).elim
    | @scaled f r yPhase _ yCoefficient yUnit yValue =>
      have xFactor := scaled_factor (K:=K) xPhase kOdd xCoefficient
      have yFactor := scaled_factor (K:=K) yPhase kOdd yCoefficient
      have equal := xValue.symm.trans yValue
      have exponents := same_exponent xFactor.2 yFactor.2 (xFactor.1.symm.trans (equal.trans yFactor.1))
      have eq : e=f := by omega
      subst f
      have same : q*x=r*y := Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos _) (Nat.eq_of_mul_eq_mul_left kPos equal)
      rcases xCoefficient with rfl|⟨rfl,_⟩ <;> rcases yCoefficient with rfl|⟨rfl,_⟩
      · simpa using same
      · have clash := congrArg (· % 288) same
        rw [one_mul,xPhase,Nat.mul_mod,yPhase] at clash
        norm_num at clash
      · have clash := congrArg (· % 288) same
        rw [one_mul,yPhase,Nat.mul_mod,xPhase] at clash
        norm_num at clash
      · exact Nat.eq_of_mul_eq_mul_left (by decide) same

#print axioms not_large_multiple
#print axioms same_signature
end CollatzConjecture.Row314FeeFingerprint

namespace CollatzConjecture.Row314FeeFingerprint

set_option exponentiation.threshold 8192
set_option maxRecDepth 30000
set_option maxHeartbeats 12000000

theorem tariff_coefficient_shape (R S A X : ℕ → Prop) (G : ℕ → ℕ) (c : ℕ) :
    ∃ e q : ℕ, e≤807 ∧ (q=1 ∨ q=2917 ∧ e=763) ∧ Row314TwoFamilyPrice.price R S A X G c=2^e*q := by
  classical
  unfold Row314TwoFamilyPrice.price Row314FlexiblePrice.price Row314StratifiedPrice.price
    Row314FootRank.price Row314CompSixRank.price Row314OwnThreeFourFive.price Row314OwnFourFive.price
  split_ifs <;> first
    | exact ⟨0,1,by decide,.inl rfl,rfl⟩
    | exact ⟨30,1,by decide,.inl rfl,rfl⟩
    | exact ⟨65,1,by decide,.inl rfl,rfl⟩
    | exact ⟨94,1,by decide,.inl rfl,rfl⟩
    | exact ⟨600,1,by decide,.inl rfl,rfl⟩
    | exact ⟨632,1,by decide,.inl rfl,rfl⟩
    | exact ⟨733,1,by decide,.inl rfl,rfl⟩
    | exact ⟨763,1,by decide,.inl rfl,rfl⟩
    | exact ⟨763,2917,by decide,.inr ⟨rfl,rfl⟩,rfl⟩
    | exact ⟨807,1,by decide,.inl rfl,rfl⟩
    | refine ⟨96+32*min 15 (G (Row314FootRank.idx c)),1,?_,.inl rfl,by simp [Row314FootRank.factor]⟩
      have := Nat.min_le_left 15 (G (Row314FootRank.idx c))
      omega

#print axioms tariff_coefficient_shape
end CollatzConjecture.Row314FeeFingerprint

namespace CollatzConjecture.Row314LeafTariff

open TriplingNineStackedThree (Bottom)
open Row314CertifiedBudgetRank (Discounted Supports)
open Row314ExternalBudget (previous)
open Row314PrepaidFrontier (old)
open Row314ResidualBuyerRank (Live)
open Row314CostedPointed (K)
open private heavy_residue from Collatz.Community.Ledger.Row314OriginalTariffShapes

private theorem live_old_nonbulk {b : ℕ} (live : Live b) : ¬(2:ℕ)^32∣old b := by
  classical
  have phase := (Row314ResidualBuyerRank.live_facts live).1
  obtain ⟨h,rfl,source⟩ := live
  intro bulk
  by_cases mark : Thin43Transport.Mark (Row314CommonRank.parent h)
  · rw [Thin43Transport.marked mark] at bulk
    have four : (Row314CommonRank.parent h)%4=0 := Nat.mod_eq_zero_of_dvd
      ((by decide : 4∣(2:ℕ)^32).trans bulk)
    omega
  · have value : old (Row314CommonRank.parent h)=(K*2^30)*Row314CommonRank.parent h := by
      simpa only [Nat.mul_assoc] using (Thin43Transport.source_price source mark).2.2
    have residue := heavy_residue (W:=old) (by decide +kernel : K%576=1) ⟨phase,value⟩
    have zero := Nat.mod_eq_zero_of_dvd bulk
    exact (by decide : (0:ℕ)≠2^31) (zero.symm.trans residue)

theorem inactive_bottom_is_earlier_open {c : ℕ}
    (inactive : ¬Discounted previous (fun n => ¬Live n) c) (bottom : Bottom c) :
    ThreeRow224Price.Live c ∧ c%288=82 := by
  classical
  have row := inactive_bottom_is_row314 inactive bottom
  refine ⟨?_,row⟩
  by_contra off
  have notLive : ¬Live c := fun live => live_old_nonbulk live
    (Row314OldEarlierRows.protected_fee_bulk (fun hit => off hit.1))
  have retained := fee_retained_of_inactive_of_not_live inactive notLive
  have support : Supports previous c (previous c) := by
    rw [retained]
    exact Row314OriginalWallet.supports_iff.mpr (Row314OldEarlierRows.old_support_protected_row314 row off)
  exact inactive (at_own_budget notLive support)

#print axioms inactive_bottom_is_earlier_open
end CollatzConjecture.Row314LeafTariff

namespace CollatzConjecture.Row314LeafTariff

open TriplingNineStackedThree (Bottom)
open Row314CertifiedBudgetRank (Discounted)
open Row314ExternalBudget (previous)
open Row314PrepaidFrontier (old)
open Row314ResidualBuyerRank (Live)
open Row314CostedPointed (K)
open Row314TwoFamilyIndependentPointed (fee)

set_option exponentiation.threshold 8192
set_option maxRecDepth 30000
set_option maxHeartbeats 12000000

theorem inactive_bottom_fee_signature {c : ℕ}
    (inactive : ¬Discounted previous (fun n => ¬Live n) c) (bottom : Bottom c) :
    Row314FeeFingerprint.Signature K c (previous c) := by
  classical
  have gate := inactive_bottom_is_earlier_open inactive bottom
  by_cases retained : previous c=old c
  · by_cases mark : Thin43Transport.Mark c
    · exact .physical mark.1.1 (retained.trans (Thin43Transport.marked mark))
    · have oldFee : old c=(K*fee c)*c := by
        have charge : old c=Row314OwnTwoLift.subsetFee Thin43Transport.Mark fee K c*c :=
          ThreeRow314Price.at_open314 gate.1 gate.2
        simpa only [Row314OwnTwoLift.subsetFee,ite_eq_right mark] using charge
      obtain ⟨e,q,cap,coeff,rate⟩ : ∃ e q : ℕ,
          e≤807 ∧ (q=1 ∨ q=2917 ∧ e=763) ∧ fee c=2^e*q :=
        Row314FeeFingerprint.tariff_coefficient_shape _ _ _ _ _ c
      refine .scaled gate.2 cap coeff ?_ ?_
      · intro zero
        have one : q=1 := coeff.resolve_right (fun rare => by omega)
        have feeOne : fee c=1 := by simpa [zero,one] using rate
        have forms : (c%576=370 ∧ fee c=1) ∨ (c%576=82 ∧ fee c=2^30) ∨ (2:ℕ)^32∣fee c :=
          Row314OriginalTariffShapes.ExactFeeShapes.fee_shape _ _ _ _ _ gate.2
        rcases forms with light|heavy|bulk
        · exact light.1
        · have conflict := feeOne.symm.trans heavy.2
          norm_num at conflict
        · rw [feeOne] at bulk
          exact ((by decide +kernel : ¬(2:ℕ)^32∣1) bulk).elim
      · rw [retained,oldFee,rate]
        ac_rfl
  · have live : Live c := by
      by_contra notLive
      exact retained (fee_retained_of_inactive_of_not_live inactive notLive)
    have prepaid : c≤old c ∧ Row314PrepaidRank.Certificate old c := by
      by_contra absent
      apply retained
      change Row314PrepaidRank.weight old c=old c
      simp [Row314PrepaidRank.weight,absent]
    exact .physical (Row314ResidualBuyerRank.live_facts live).1
      (Row314PrepaidRank.at_prepaid prepaid.1 prepaid.2)

theorem inactive_fee_injective_on_unit {x y : ℕ}
    (inactiveX : ¬Discounted previous (fun n => ¬Live n) x)
    (inactiveY : ¬Discounted previous (fun n => ¬Live n) y)
    (unitX : x%9=1) (unitY : y%9=1) (same : previous x=previous y) : x=y := by
  classical
  have normalized : K%576=1 := by decide +kernel
  have oldOff {c} (inactive : ¬Discounted previous (fun n => ¬Live n) c) (off : ¬Bottom c) : previous c=old c :=
    fee_retained_of_inactive_of_not_live inactive (not_live_off_bottom off)
  have separated {a b} (iA : ¬Discounted previous (fun n => ¬Live n) a)
      (iB : ¬Discounted previous (fun n => ¬Live n) b) (inA : Bottom a) (outB : ¬Bottom b)
      (equal : previous a=previous b) : False := by
    apply Row314FeeFingerprint.not_large_multiple normalized (inactive_bottom_fee_signature iA inA)
    rw [equal,oldOff iB outB]
    exact Row314OldOffBottomFeeIsolation.off_bottom_fee_large_multiple outB
  by_cases inX : Bottom x <;> by_cases inY : Bottom y
  · apply Row314FeeFingerprint.same_signature normalized (inactive_bottom_fee_signature inactiveX inX)
    rw [same]
    exact inactive_bottom_fee_signature inactiveY inY
  · exact (separated inactiveX inactiveY inX inY same).elim
  · exact (separated inactiveY inactiveX inY inX same.symm).elim
  · exact Row314OldOffBottomFeeIsolation.old_injective_off_bottom inX inY unitX unitY
      ((oldOff inactiveX inX).symm.trans (same.trans (oldOff inactiveY inY)))

#print axioms inactive_bottom_fee_signature
#print axioms inactive_fee_injective_on_unit
end CollatzConjecture.Row314LeafTariff

namespace CollatzConjecture.Row314LeafTariff

open Row314FiniteReceiptCatalog (leafPrice earlier_buyer_path_of_first_common_layer
  support_without_b_of_earlier_b_path)
open Row314CertifiedBudgetRank (Discounted Supports)
open Row314ResidualBuyerRank (Live)
open Row314ExternalBudget (previous)
open Row314FundedBasin (Path)

noncomputable abbrev sourceLeafPrice := leafPrice previous (fun n => ¬Live n)

theorem first_layer_iff_earlier_buyer {B H J T : ℕ}
    (oldLeft : ¬Supports previous H T) (oldRight : ¬Supports previous J T)
    (nowLeft : Supports previous H (T+1)) (nowRight : Supports previous J (T+1))
    (lowerH : Path (sourceLeafPrice B T) T B H)
    (lowerJ : Path (sourceLeafPrice B T) T (9*B-1) J)
    (upper : Path (sourceLeafPrice B T) T (9*H-1) (9*J-1))
    (newUpper : Path (sourceLeafPrice B (T+1)) (T+1) (9*H-1) (9*J-1)) :
    (Path (sourceLeafPrice B (T+1)) (T+1) H (9*H-1) ∧
      Path (sourceLeafPrice B (T+1)) (T+1) J (9*J-1)) ↔
    Path (sourceLeafPrice B T) T B (9*B-1) := by
  classical
  constructor
  · rintro ⟨left,right⟩
    have atMost : ∃ a, ∀ c, ¬Discounted previous (fun n => ¬Live n) c → c%9=1 → previous c=T → c=a := by
      by_cases present : ∃ a, ¬Discounted previous (fun n => ¬Live n) a ∧ a%9=1 ∧ previous a=T
      · obtain ⟨a,inactive,unit,price⟩ := present
        exact ⟨a,fun c leaf cu fee => inactive_fee_injective_on_unit leaf inactive cu unit (fee.trans price.symm)⟩
      · exact ⟨0,fun c inactive unit fee => (present ⟨c,inactive,unit,fee⟩).elim⟩
    obtain ⟨address,unique⟩ := atMost
    exact earlier_buyer_path_of_first_common_layer (fun c inactive _ _ unit fee => unique c inactive unit fee)
      oldLeft oldRight lowerH lowerJ upper newUpper left right
  · intro earlier
    exact ⟨support_without_b_of_earlier_b_path nowLeft earlier,
      support_without_b_of_earlier_b_path nowRight earlier⟩

#print axioms first_layer_iff_earlier_buyer
end CollatzConjecture.Row314LeafTariff
