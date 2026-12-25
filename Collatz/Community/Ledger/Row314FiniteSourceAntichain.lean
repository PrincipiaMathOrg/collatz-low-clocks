import Collatz.Community.Ledger.Row314LocalTripleTransfer
import Mathlib.Order.Antichain
import Mathlib.Order.Antisymmetrization
import Mathlib.Order.Preorder.Finite
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Ring

namespace CollatzConjecture.Row314FiniteSourceAntichain

open ThreeHeightSixGateCertificates (Form value)
open Row314EnvelopePaths (Claim)
open Row314CompFiveGraph (book Used)
open Row314CompFiveData (header header_bound)
open Row314CommonRank (parent)
open Row314NestedSiblingRule (Owner Mark)
open Row314PrimitiveLeafCriterion (Primitive)
open Row314FloorSourceJointFrontier (SourceLeaf Local Stalled)
open Row314OwnerFloorDiscount (Floor)
open private Matches from Collatz.Community.Ledger.Row314EnvelopeFootprintBatch

/-- Bounds on literal primitive edges of the checked book. -/
def PrimitiveBounds : Prop :=
  ∀ j n e, book.get j = some n → e ∈ n.edges → e.prior = none →
    9874 ≤ e.gate.form.constant ∧ 165888 ≤ e.gate.form.slope

/-- Each physical terminal is represented by a chart for its original node
and the same parameter. -/
def ChartCover (charts : ℕ → List Form) : Prop :=
  ∀ i z c, Used i z c → ∃ f ∈ charts i, c = value f z

/-- Coefficient bounds for the owner claim and every listed terminal chart. -/
def ChartInverse (charts : ℕ → List Form) : Prop :=
  ∀ i (d : Claim) f, header i = some d → f ∈ charts i →
    2*d.form.constant ≤ 9*f.constant+2 ∧ 2*d.form.slope ≤ 9*f.slope

theorem primitive_parameter {j v c : ℕ} (bounds : PrimitiveBounds) (hit : Primitive j v c) :
    j < 4865 ∧ 9874+165888*v ≤ c := by
  obtain ⟨n,e,found,member,bare,hvalue⟩ := hit
  obtain ⟨low,steep⟩ := bounds j n e found member bare
  have valid : Matches header j n.claim := by
    simpa only [Nat.zero_add] using (book.valid j n found).1
  have index : j < 4865 := by
    cases known : header j with
    | none => simp [Matches,known] at valid
    | some d => exact header_bound known
  refine ⟨index,?_⟩
  rw [hvalue]
  exact Nat.add_le_add low (Nat.mul_le_mul_right v steep)

theorem owner_address {extra i d h z} (owner : Owner extra i d h z) :
    header i = some d ∧ value d.form z = parent h := by
  obtain ⟨_,_,lane,chosen⟩ := owner
  obtain ⟨contact,selected,known,address,_⟩ := Row314CompFiveLocate.pick_spec (h/8)
  rw [chosen] at selected
  cases Option.some.inj selected
  refine ⟨known,address.trans ?_⟩
  unfold parent
  omega

theorem owner_radius {extra i d h z c} {charts : ℕ → List Form}
    (cover : ChartCover charts) (inverse : ChartInverse charts)
    (owner : Owner extra i d h z) (hit : Used i z c) : 576*h+162 ≤ 9*c := by
  obtain ⟨known,address⟩ := owner_address owner
  obtain ⟨f,member,terminal⟩ := cover i z c hit
  obtain ⟨base,slope⟩ := inverse i d f known member
  have scaled : 2*value d.form z ≤ 9*value f z+2 := by
    unfold value
    calc
      _ = 2*d.form.constant+(2*d.form.slope)*z := by ring
      _ ≤ (9*f.constant+2)+(9*f.slope)*z := Nat.add_le_add base (Nat.mul_le_mul_right z slope)
      _ = _ := by ring
  rw [address,← terminal] at scaled
  unfold parent at scaled
  omega

structure Triple where
  owner : ℕ
  leaf : ℕ
  parameter : ℕ
  deriving DecidableEq

def Sources (extra : ℕ → Prop) (c : ℕ) : Set Triple :=
  {t | SourceLeaf extra t.owner t.leaf t.parameter c}

theorem source_bounds {extra c t} {charts : ℕ → List Form}
    (primitive : PrimitiveBounds) (cover : ChartCover charts) (inverse : ChartInverse charts)
    (source : t ∈ Sources extra c) :
    576*t.owner+162 ≤ 9*c ∧ t.leaf < 4865 ∧ 9874+165888*t.parameter ≤ c := by
  obtain ⟨i,d,z,owner,hit,leaf,_⟩ := source
  exact ⟨owner_radius cover inverse owner hit,primitive_parameter primitive leaf⟩

private def fromProduct : (ℕ × ℕ × ℕ) ↪ Triple where
  toFun n := ⟨n.1,n.2.1,n.2.2⟩
  inj' := by rintro ⟨a,b,c⟩ ⟨x,y,z⟩ e; cases e; rfl

/-- The actual source set fits in an explicit finite rectangular search. -/
theorem sources_finite {extra c} {charts : ℕ → List Form}
    (primitive : PrimitiveBounds) (cover : ChartCover charts) (inverse : ChartInverse charts) :
    (Sources extra c).Finite := by
  let box := ((Finset.range ((9*c-162)/576+1)).product
    ((Finset.range 4865).product (Finset.range ((c-9874)/165888+1)))).map fromProduct
  apply box.finite_toSet.subset
  intro t source
  obtain ⟨owner,index,parameter⟩ := source_bounds primitive cover inverse source
  refine Finset.mem_map.mpr ⟨(t.owner,t.leaf,t.parameter),?_,by cases t; rfl⟩
  simp only [Finset.product_eq_sprod,Finset.mem_product,Finset.mem_range]
  omega

/-- Local transfers from a triple with fewer available terminals and no
stronger Floor eligibility. -/
instance : Preorder Triple where
  le a b := (∀ w, Used a.leaf a.parameter w → Used b.leaf b.parameter w) ∧
    (Floor (parent a.owner) → Floor (parent b.owner))
  le_refl _ := ⟨fun _ h => h,fun h => h⟩
  le_trans _ _ _ ab bc := ⟨fun w h => bc.1 w (ab.1 w h),fun h => bc.2 (ab.2 h)⟩

theorem local_mono {a b : Triple} {c : ℕ} (order : a ≤ b)
    (hit : Local a.owner a.leaf a.parameter c) : Local b.owner b.leaf b.parameter c :=
  Row314LocalTripleTransfer.local_mono order.1 order.2 hit

/-- Pick one actual minimal source per mutual-transfer class. The chosen
representatives are incomparable and lie below every actual source. -/
theorem minimal_representatives {extra c} (finite : (Sources extra c).Finite) :
    ∃ reps : Set Triple, reps ⊆ Sources extra c ∧ reps.Finite ∧
      IsAntichain (· ≤ ·) reps ∧ (∀ a ∈ reps, Minimal (· ∈ Sources extra c) a) ∧
      ∀ a ∈ Sources extra c, ∃ b ∈ reps, b ≤ a := by
  classical
  let classOf := toAntisymmetrization (α := Triple) (· ≤ ·)
  let minima := {a : Triple | Minimal (· ∈ Sources extra c) a}
  let classes := classOf '' minima
  let rep (q : classes) : Triple := Classical.choose q.2
  have rep_spec (q : classes) : rep q ∈ minima ∧ classOf (rep q) = q.1 :=
    Classical.choose_spec q.2
  let reps := Set.range rep
  have subset : reps ⊆ Sources extra c := by
    rintro _ ⟨q,rfl⟩
    exact (rep_spec q).1.1
  refine ⟨reps,subset,finite.subset subset,?_,?_,?_⟩
  · rintro _ ⟨p,rfl⟩ _ ⟨q,rfl⟩ unequal pq
    have qp := (rep_spec q).1.2 (rep_spec p).1.1 pq
    have same : classOf (rep p) = classOf (rep q) := (toAntisymmetrization_eq _ _ _).mpr ⟨pq,qp⟩
    have eq : p = q := Subtype.ext ((rep_spec p).2.symm.trans (same.trans (rep_spec q).2))
    exact unequal (congrArg rep eq)
  · rintro _ ⟨q,rfl⟩
    exact (rep_spec q).1
  · intro a member
    obtain ⟨b,ba,minimal⟩ := Set.Finite.exists_le_maximal (α := OrderDual Triple) finite member
    let q : classes := ⟨classOf b,⟨b,minimal,rfl⟩⟩
    have same : classOf (rep q) = classOf b := (rep_spec q).2
    have below := ((toAntisymmetrization_eq _ _ _).mp same).1
    exact ⟨rep q,⟨q,rfl⟩,below.trans ba⟩

theorem marked_not_stalled_iff {extra c} {reps : Set Triple} (marked : Mark extra c)
    (subset : reps ⊆ Sources extra c)
    (covers : ∀ a ∈ Sources extra c, ∃ b ∈ reps, b ≤ a) :
    ¬Stalled extra c ↔ ∀ a ∈ reps, Local a.owner a.leaf a.parameter c := by
  classical
  constructor
  · intro clear a mem
    by_contra missing
    exact clear (.inr ⟨marked,a.owner,a.leaf,a.parameter,subset mem,missing⟩)
  · intro tested stuck
    rcases stuck with ⟨unmarked,_⟩ | ⟨_,h,j,v,source,missing⟩
    · exact unmarked marked
    · obtain ⟨b,member,below⟩ := covers ⟨h,j,v⟩ source
      exact missing (local_mono below (tested b member))

/-- It suffices that the finite list covers literal unreferenced edge forms. -/
def OccurrenceCover (catalogue : Finset (ℕ × Form)) : Prop :=
  ∀ j n e, book.get j = some n → e ∈ n.edges → e.prior = none →
    (j,e.gate.form) ∈ catalogue

theorem antichain_card_le {extra c} {reps : Finset Triple} {catalogue : Finset (ℕ × Form)}
    (bounds : PrimitiveBounds) (cover : OccurrenceCover catalogue)
    (subset : (reps : Set Triple) ⊆ Sources extra c) (anti : IsAntichain (· ≤ ·) (reps : Set Triple)) :
    reps.card ≤ catalogue.card := by
  classical
  have witness (a : Triple) (mem : a ∈ reps) : ∃ f : ℕ × Form,
      f ∈ catalogue ∧ f.1 = a.leaf ∧ c = value f.2 a.parameter ∧ 0 < f.2.slope := by
    obtain ⟨_,_,_,_,_,⟨n,e,found,member,bare,hit⟩,_⟩ := subset mem
    exact ⟨(a.leaf,e.gate.form),cover a.leaf n e found member bare,rfl,hit,
      (show 0 < 165888 by decide).trans_le (bounds a.leaf n e found member bare).2⟩
  let choose (a : Triple) := if mem : a ∈ reps then Classical.choose (witness a mem) else (0,⟨0,0⟩)
  have chosen {a : Triple} (mem : a ∈ reps) : choose a ∈ catalogue ∧
      (choose a).1 = a.leaf ∧ c = value (choose a).2 a.parameter ∧ 0 < (choose a).2.slope := by
    simpa only [choose,dite_eq_left mem] using Classical.choose_spec (witness a mem)
  refine Finset.card_le_card_of_injOn choose (fun _ mem => (chosen mem).1) ?_
  intro a ma b mb same
  obtain ⟨_,la,va,positive⟩ := chosen ma
  obtain ⟨_,lb,vb,_⟩ := chosen mb
  rw [← same] at lb vb
  have leaf : a.leaf = b.leaf := la.symm.trans lb
  have parameter : a.parameter = b.parameter := by
    have eq := va.symm.trans vb
    unfold value at eq
    exact Nat.eq_of_mul_eq_mul_left positive (Nat.add_left_cancel eq)
  by_contra distinct
  by_cases allowed : Floor (parent a.owner) → Floor (parent b.owner)
  · exact anti ma mb distinct ⟨fun _ h => by simpa only [leaf,parameter] using h,allowed⟩
  · exact anti mb ma (fun eq => distinct eq.symm)
      ⟨fun _ h => by simpa only [leaf,parameter] using h, fun floor => (allowed fun _ => floor).elim⟩

theorem finite_marked_test {extra c} {charts : ℕ → List Form}
    (primitive : PrimitiveBounds) (cover : ChartCover charts) (inverse : ChartInverse charts)
    (marked : Mark extra c) : ∃ reps : Finset Triple,
      (reps : Set Triple) ⊆ Sources extra c ∧ IsAntichain (· ≤ ·) (reps : Set Triple) ∧
      (∀ a ∈ reps, Minimal (· ∈ Sources extra c) a) ∧
      (¬Stalled extra c ↔ ∀ a ∈ reps, Local a.owner a.leaf a.parameter c) := by
  obtain ⟨reps,subset,finite,anti,minimal,covers⟩ :=
    minimal_representatives (sources_finite primitive cover inverse : (Sources extra c).Finite)
  refine ⟨finite.toFinset,?_⟩
  simpa only [Set.Finite.coe_toFinset, Set.Finite.mem_toFinset] using
    And.intro subset (And.intro anti (And.intro minimal (marked_not_stalled_iff marked subset covers)))

#print axioms primitive_parameter
#print axioms owner_address
#print axioms owner_radius
#print axioms source_bounds
#print axioms sources_finite
#print axioms local_mono
#print axioms minimal_representatives
#print axioms marked_not_stalled_iff
#print axioms antichain_card_le
#print axioms finite_marked_test

end CollatzConjecture.Row314FiniteSourceAntichain
