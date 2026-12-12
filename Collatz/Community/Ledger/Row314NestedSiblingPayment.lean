import Collatz.Community.Ledger.Row314BatchSiblingCircuits
namespace CollatzConjecture.Row314NestedSiblingPayment
open Row314EnvelopePaths (Claim Edge)
open Row314EnvelopeFootprintBatch (Node)
open Row314AffineTerminals (Terminal)
open Row314CompFiveData (header)
open Row314CompFiveGraph (book)
private abbrev bookGet := book.get
open ThreeHeightSixGateCertificates (value)
open Row314BatchSiblingCircuits (circuit2017 owner2017 certified2017 pay)
open Row314CommonRank (parent Below Guard)
open Row314BatchPointed (Residual weight)
open ThreeLowPairRank (Q)
open Row314CompFiveLocate (pick)
open private listed_used from Collatz.Community.Ledger.Row314BatchSiblingCircuits
set_option maxRecDepth 100000
set_option maxHeartbeats 12000000
private def outer : Node := ⟨⟨⟨508978,1492992⟩,5163929435320813143454255⟩,11,[2017, 92],[⟨⟨⟨4071826,11943936⟩,14,false⟩,none⟩,⟨⟨⟨32574610,95551488⟩,17,true⟩,none⟩,⟨⟨⟨25617721660210,75144747810816⟩,35,true⟩,some 0⟩,⟨⟨⟨948804506002,2783138807808⟩,35,true⟩,none⟩,⟨⟨⟨1067405090194,3131031158784⟩,32,true⟩,none⟩,⟨⟨⟨133425636274,391378894848⟩,29,true⟩,some 1⟩]⟩
private def inner : Claim := ⟨⟨451378,1492992⟩,102597979281392944⟩
private def reference : Edge := ⟨⟨⟨25617721660210,75144747810816⟩,35,true⟩,some 0⟩
private theorem outer_lookup : bookGet 2173=some outer := by rfl
private theorem reference_mem : reference ∈ outer.edges := by
  simp [outer, reference]
private theorem prior_lookup : (outer.claims header)[0]?=some inner := by rfl
private theorem inner_lookup : header 2017=some inner := by rfl
private theorem via2173 (u c : ℕ)
    (hit : Terminal bookGet header 2017 (17158646+50331648*u) c) :
    Terminal bookGet header 2173 u c := by
  apply Terminal.via outer_lookup reference_mem (k:=0) (d:=inner) (j:=2017)
    (by rfl) prior_lookup (by simp [outer]) inner_lookup
  exact hit

/-- The source is the selected outer owner; no residual assumption is made about its referenced inner owner. -/
theorem nested2017_pay {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (h z : ℕ) (guard : Guard h) (residual : Residual h) (five : h % 8 = 7)
    (selected : pick (h/8) = some ⟨2173,⟨⟨508978,1492992⟩,5163929435320813143454255⟩,z⟩)
    (below : Below weight P (2628317503002316556407611569554+7709672958021817718820298555392*z)) :
    Q P (2628317503002316556407611569554+7709672958021817718820298555392*z) := by
  let u := 17158646+50331648*z
  have addr : value outer.claim.form z = parent h := by
    obtain ⟨contact,hit,_,address,_⟩ := Row314CompFiveLocate.pick_spec (h/8)
    rw [selected] at hit
    cases Option.some.inj hit
    exact address.trans (by unfold parent; omega)
  have caller : value circuit2017.caller u =
      2628317503002316556407611569554+7709672958021817718820298555392*z := by
    dsimp [value,circuit2017,u]
    ring
  rw [←caller] at below ⊢
  obtain ⟨valid,small,base,step,all⟩ := certified2017
  apply pay inv valid small guard residual five _ _ below
  · unfold value
    simp [Nat.add_mod,Nat.mul_mod,base,step]
  intro g mem
  obtain ⟨listed,good⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp all g mem)
  obtain ⟨own,flat,ca,sa,cc,sc⟩ : Row314BatchSiblingCircuits.Bounds owner2017 g.form :=
    of_decide_eq_true good
  have phase : value g.form u%147456=g.form.constant%147456 := by
    unfold value
    simp [Nat.add_mod,Nat.mul_mod,flat]
  have safe : Row314OwnTwoLift.OwnOne (value g.form u) := by
    obtain ⟨r,p⟩ := own
    constructor <;> omega
  have primitive := listed_used listed u
  have lifted : Row314CompFiveGraph.Used 2173 z (value g.form u) :=
    via2173 z _ primitive
  have smallCost : value g.form u ≤ owner2017.fee * value owner2017.form u := by
    change g.form.constant + g.form.slope*u ≤
      owner2017.fee*(owner2017.form.constant + owner2017.form.slope*u)
    calc
      _ ≤ owner2017.fee*owner2017.form.constant +
          (owner2017.fee*owner2017.form.slope)*u :=
        Nat.add_le_add cc (Nat.mul_le_mul_right u sc)
      _ = _ := by ring
  have budget : owner2017.fee * value owner2017.form u ≤ outer.claim.fee * parent h := by
    rw [←addr]
    dsimp [owner2017,outer,value,u]
    omega
  have sourceLower : parent h ≤ value owner2017.form u := by
    rw [←addr]
    dsimp [owner2017,outer,value,u]
    omega
  have large : 2^35 * value owner2017.form u ≤ value g.form u := by
    change (2^35)*(owner2017.form.constant + owner2017.form.slope*u) ≤
      g.form.constant + g.form.slope*u
    calc
      _ = (2^35)*owner2017.form.constant +
          ((2^35)*owner2017.form.slope)*u := by ring
      _ ≤ _ := Nat.add_le_add ca (Nat.mul_le_mul_right u sa)
  refine ⟨safe,?_,(Nat.mul_le_mul_left (2^35) sourceLower).trans large⟩
  exact ⟨⟨2173,outer.claim,z⟩,selected,lifted,smallCost.trans budget⟩

#print axioms nested2017_pay
end CollatzConjecture.Row314NestedSiblingPayment
