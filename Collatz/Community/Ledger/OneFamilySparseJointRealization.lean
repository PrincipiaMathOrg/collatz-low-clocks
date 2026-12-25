import Collatz.Community.Ledger.OneFamilySparseActiveSection

namespace CollatzConjecture.OneFamilySparseJointRealization

open OneFamilySparseEqualCapSwitch (Same Earlier Invariant LeastAt indicator)
open OneFamilySparseActiveSection (Smaller Dies Active Minimum sectionEquiv)
open OriginalSparseFirstFailure (Sparse upper)
open TriplingOneFamilySparseRequests (Q)
open OneFamilyChainEndToEnd (V)

def Realizes (b m : ℕ) : Prop :=
  ∃ P : ℕ → Prop, Invariant P ∧ LeastAt P m ∧ TriplingAgreementBelowWith V P b ∧ ¬Q P b

private theorem reflAt (b x : ℕ) : Same b x x := fun _ _ _ => Iff.rfl
private theorem oldOf {b : ℕ} {P : ℕ → Prop} (sb : Sparse b) (below : TriplingAgreementBelowWith V P b) :
    Earlier b P := by
  intro c pc sc lt
  apply below c pc (OneFamilyChainEndToEnd.S_mod_nine sc)
  rw [show V c = c from TriplingOneFamilySparseRequests.rank_at_sparse sc,
    show V b = b from TriplingOneFamilySparseRequests.rank_at_sparse sb]
  exact lt

private theorem name_min {b x : ℕ} (pos : 0 < x) : ∃ n, Minimum b x n := by
  classical
  have h : ∃ n, 0 < n ∧ Same b x n := ⟨x,pos,reflAt b x⟩
  exact ⟨Nat.find h,(Nat.find_spec h).1,(Nat.find_spec h).2,fun y py hy => Nat.find_min' h ⟨py,hy⟩⟩

theorem realizes_iff {b m M : ℕ} (death : Dies b M) :
    Realizes b m ↔ 1 < m ∧ ¬ Smaller b m ∧ m ≤ M := by
  classical
  have active := OneFamilySparseActiveSection.active_of_dies death
  have pb := active.1
  constructor
  · rintro ⟨P, inv, least, below, fail⟩
    have old := oldOf active.2.1 below
    have ne : m ≠ 1 := fun eq => least.2.1 (eq ▸ Iff.rfl)
    have pm := least.1
    refine ⟨by omega, ?_, ?_⟩
    · rintro ⟨y,py,lt,same⟩
      exact least.2.1 ((same P inv old).trans (least.2.2 y py lt))
    · obtain ⟨i,mi⟩ := name_min (b:=b) pb
      obtain ⟨j,mj⟩ := name_min (b:=b) (x:=upper b) (by dsimp only [upper]; omega)
      have cut := (OneFamilySparseActiveSection.larger_minimum active mi mj).mp death
      by_contra h
      have l := (mi.2.1 P inv old).trans (least.2.2 i mi.1 (by omega))
      have u := (mj.2.1 P inv old).trans (least.2.2 j mj.1 (by omega))
      exact fail (l.trans u.symm)
  · rintro ⟨one,early,le⟩
    let L := Same b m
    have root : ¬L 1 := fun h => early ⟨1,by decide,one,h⟩
    have lm : LeastAt L m :=
      ⟨by omega,fun h => root (h.mp (reflAt b m)),
       fun y py lt => iff_of_false (fun h => early ⟨y,py,lt,h⟩) root⟩
    by_cases paid : Q L b
    · have noLower : ¬L b := by
        intro lower
        have high := paid.mp lower
        exact active.2.2 (fun P hp he => (lower P hp he).symm.trans (high P hp he))
      have noUpper : ¬L (upper b) := fun high => noLower (paid.mpr high)
      let D := Same b M
      let U := fun z => L z ∨ D z
      have distinguished := OneFamilySparseActiveSection.original_witness death
      have dleast : LeastAt D M := distinguished.2.2.1
      have droot : ¬D 1 := fun h => dleast.2.1 ⟨fun _ => h,fun _ => reflAt b M⟩
      have dsmall {y : ℕ} (py : 0 < y) (lt : y < m) : ¬D y :=
        fun h => droot ((dleast.2.2 y py (lt_of_lt_of_le lt le)).mp h)
      have uroot : ¬U 1 := fun h => h.elim root droot
      have ui : Invariant U := fun y => or_congr ((indicator b m).1 y) (distinguished.1 y)
      have ue : Earlier b U := fun c pc sc lt =>
        or_congr ((indicator b m).2 c pc sc lt) (distinguished.2.1 c pc sc lt)
      refine ⟨U,ui,⟨by omega,fun h => uroot (h.mp (Or.inl (reflAt b m))),?_⟩,
        OriginalSparseComponentSeparation.below_of_earlier_labels ui active.2.1 ue,?_⟩
      · intro y py lt
        exact iff_of_false (fun h => h.elim (fun l => early ⟨y,py,lt,l⟩) (dsmall py lt)) uroot
      · intro same
        have left : U b ↔ D b := ⟨fun h => h.elim (fun l => False.elim (noLower l)) id,Or.inr⟩
        have right : U (upper b) ↔ D (upper b) :=
          ⟨fun h => h.elim (fun l => False.elim (noUpper l)) id,Or.inr⟩
        exact distinguished.2.2.2.2 (left.symm.trans (same.trans right))
    · exact ⟨L,(indicator b m).1,lm,OriginalSparseComponentSeparation.below_of_earlier_labels
        (indicator b m).1 active.2.1 (indicator b m).2,paid⟩

theorem before_iff {b d m : ℕ} (death : Dies d m) : ¬Smaller b m ↔ b ≤ d := by
  have monotone {v w : ℕ} (le : v ≤ w) (h : Smaller v m) : Smaller w m := by
    obtain ⟨y,py,lt,hit⟩ := h
    exact ⟨y,py,lt,fun P hp he => hit P hp (fun c pc sc cv => he c pc sc (lt_of_lt_of_le cv le))⟩
  constructor
  · intro no
    by_contra late
    exact no (monotone (by omega) death.2.2)
  · intro le h
    exact death.2.1 (monotone le h)

/-- The genuine joint realization region is determined by the single price-to-minimum equivalence. -/
theorem joint_section (b : {x : ℕ // Active x})
    (m : {x : ℕ // 1 < x ∧ OneFamilyComponentMinimum.ComponentMin x}) :
    Realizes b.val m.val ↔ b.val ≤ (sectionEquiv.symm m).val ∧ m.val ≤ (sectionEquiv b).val := by
  have h := OneFamilySparseActiveSection.section_spec (sectionEquiv.symm m)
  rw [sectionEquiv.apply_symm_apply] at h
  rw [realizes_iff (OneFamilySparseActiveSection.section_spec b),before_iff h]
  exact ⟨fun v => v.2,fun v => ⟨m.property.1,v⟩⟩

#print axioms realizes_iff
#print axioms before_iff
#print axioms joint_section

end CollatzConjecture.OneFamilySparseJointRealization
