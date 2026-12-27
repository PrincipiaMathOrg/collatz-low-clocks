import Collatz.Community.Ledger.Row314LocalTripleTransfer

namespace CollatzConjecture.Row314CommonLocalChain

open AffineHelperChain (Chain)
open ThreeHeightSixGateCertificates (value)
open Row314CommonRank (parent)
open Row314CompFiveGraph (Used)
open Row314FloorSourceJointFrontier (SourceLeaf Local Stalled)
open Row314NestedSiblingRule (Mark)
open Row314OwnerFloorDiscount (Floor)
open Row314TwoFamilyIndependentFootprints (Shield)

/-- The existing `Local` condition with its chain and parameter fixed. -/
def FixedLocal (C : Chain) (t h j v c : ℕ) : Prop :=
  c = value C.caller t ∧ C.Valid ∧ C.Small ∧
    ∀ g ∈ C.hops, Used j v (value g.form t) ∧ (Floor (parent h) ∨ ¬Shield (value g.form t))

theorem FixedLocal.local {C t h j v c} (hit : FixedLocal C t h j v c) : Local h j v c :=
  ⟨C,t,hit⟩

/-- A physical hop lies in every terminal set and is eligible at every
actual source triple for the same target. -/
def CommonHop (extra : ℕ → Prop) (c w : ℕ) : Prop :=
  (∀ h j v, SourceLeaf extra h j v c → Used j v w) ∧
    (∀ h j v, SourceLeaf extra h j v c → Floor (parent h) ∨ ¬Shield w)

def CommonChain (extra : ℕ → Prop) (C : Chain) (t c : ℕ) : Prop :=
  c = value C.caller t ∧ C.Valid ∧ C.Small ∧
    ∀ g ∈ C.hops, CommonHop extra c (value g.form t)

theorem CommonChain.fixedLocal {extra C t c h j v} (common : CommonChain extra C t c)
    (source : SourceLeaf extra h j v c) : FixedLocal C t h j v c := by
  obtain ⟨same,valid,small,hops⟩ := common
  refine ⟨same,valid,small,?_⟩
  intro g mem
  exact ⟨(hops g mem).1 h j v source,(hops g mem).2 h j v source⟩

theorem common_iff_forall_fixedLocal {extra C t c}
    (sourceExists : ∃ h j v, SourceLeaf extra h j v c) :
    CommonChain extra C t c ↔ ∀ h j v, SourceLeaf extra h j v c → FixedLocal C t h j v c := by
  constructor
  · exact fun common _ _ _ source => common.fixedLocal source
  · intro each
    obtain ⟨h,j,v,source⟩ := sourceExists
    obtain ⟨same,valid,small,_⟩ := each h j v source
    refine ⟨same,valid,small,?_⟩
    intro g mem
    exact ⟨fun h' j' v' leaf => ((each h' j' v' leaf).2.2.2 g mem).1,
      fun h' j' v' leaf => ((each h' j' v' leaf).2.2.2 g mem).2⟩

theorem source_exists_of_mark {extra c} (mark : Mark extra c) :
    ∃ h j v, SourceLeaf extra h j v c := by
  obtain ⟨_,h,gd,res,five,⟨⟨i,d,z⟩,chosen,used,_⟩,_⟩ := mark
  obtain ⟨j,v,primitive,carry⟩ := Row314PrimitiveLeafCriterion.leaf used
  exact ⟨h,j,v,i,d,z,⟨gd,res,five,chosen⟩,used,primitive,carry⟩

theorem common_iff_of_mark {extra C t c} (mark : Mark extra c) :
    CommonChain extra C t c ↔ ∀ h j v, SourceLeaf extra h j v c → FixedLocal C t h j v c :=
  common_iff_forall_fixedLocal (source_exists_of_mark mark)

/-- Parametrizations of a fixed chain at the same target have identical physical
hop values. A flat caller has flat hops by `Small`. -/
theorem common_of_same_chain {extra C c}
    (sourceExists : ∃ h j v, SourceLeaf extra h j v c)
    (each : ∀ h j v, SourceLeaf extra h j v c → ∃ t, FixedLocal C t h j v c) :
    ∃ t, CommonChain extra C t c := by
  obtain ⟨h,j,v,source⟩ := sourceExists
  obtain ⟨t,first⟩ := each h j v source
  refine ⟨t,(common_iff_forall_fixedLocal ⟨h,j,v,source⟩).mpr ?_⟩
  intro h' j' v' leaf
  obtain ⟨t',other⟩ := each h' j' v' leaf
  by_cases flat : C.caller.slope=0
  · obtain ⟨_,valid,small,hops⟩ := other
    refine ⟨first.1,valid,small,?_⟩
    intro g mem
    have bound : g.form.constant < C.caller.constant ∧ g.form.slope ≤ C.caller.slope ∧
        g.form.constant%9=1 ∧ g.form.slope%9=0 := of_decide_eq_true (List.all_eq_true.mp small g mem)
    have zero : g.form.slope=0 := by simpa only [flat, Nat.le_zero] using bound.2.1
    have values : value g.form t = value g.form t' := by simp only [value,zero,zero_mul]
    rw [values]
    exact hops g mem
  · have eq : C.caller.constant+C.caller.slope*t' = C.caller.constant+C.caller.slope*t :=
      other.1.symm.trans first.1
    have same : t'=t := Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero flat) (Nat.add_left_cancel eq)
    simpa only [same] using other

theorem eligibility_iff {extra : ℕ → Prop} {C : Chain} {t c : ℕ} :
    (∀ g ∈ C.hops, ∀ h j v, SourceLeaf extra h j v c → Floor (parent h) ∨ ¬Shield (value g.form t)) ↔
      (∀ h j v, SourceLeaf extra h j v c → Floor (parent h)) ∨
        ∀ g ∈ C.hops, ¬Shield (value g.form t) := by
  classical
  constructor
  · intro eligible
    by_cases allFloor : ∀ h j v, SourceLeaf extra h j v c → Floor (parent h)
    · exact Or.inl allFloor
    · exact Or.inr fun g mem shield => allFloor fun h j v source =>
        (eligible g mem h j v source).resolve_right fun outside => outside shield
  · rintro (floor|outside) g mem h j v source
    · exact Or.inl (floor h j v source)
    · exact Or.inr (outside g mem)

theorem common_of_no_hops {extra C t c} (same : c = value C.caller t)
    (valid : C.Valid) (empty : C.hops = []) : CommonChain extra C t c := by
  have small : C.Small := by
    change (C.hops.all _) = true
    rw [empty]
    rfl
  refine ⟨same,valid,small,?_⟩
  intro g mem
  simp only [empty,List.not_mem_nil] at mem

theorem no_hops_of_empty_pool {extra C t c} (common : CommonChain extra C t c)
    (empty : ∀ w, w < c → ¬CommonHop extra c w) : C.hops = [] := by
  cases h : C.hops with
  | nil => rfl
  | cons g gs =>
    have mem : g ∈ C.hops := by rw [h]; exact List.mem_cons_self
    have size := (C.small_values common.2.2.1 t g mem).2.1
    have lt : value g.form t < c := by rw [common.1]; exact size
    exact (empty _ lt (common.2.2.2 g mem)).elim

theorem marked_not_stalled {extra C t c} (mark : Mark extra c)
    (common : CommonChain extra C t c) : ¬Stalled extra c := by
  rintro (⟨off,_⟩|⟨_,h,j,v,source,noLocal⟩)
  · exact off mark
  · exact noLocal (common.fixedLocal source).local

#print axioms FixedLocal.local
#print axioms CommonChain.fixedLocal
#print axioms common_iff_forall_fixedLocal
#print axioms source_exists_of_mark
#print axioms common_iff_of_mark
#print axioms common_of_same_chain
#print axioms eligibility_iff
#print axioms common_of_no_hops
#print axioms no_hops_of_empty_pool
#print axioms marked_not_stalled

end CollatzConjecture.Row314CommonLocalChain
