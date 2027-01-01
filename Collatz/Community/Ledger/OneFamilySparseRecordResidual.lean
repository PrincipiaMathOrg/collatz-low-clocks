import Collatz.Community.Ledger.OneFamilySparsePrefixRecord
import Collatz.Community.Ledger.TriplingFullHorizonResidual

namespace CollatzConjecture.OneFamilySparseRecordResidual

open OneFamilySparsePrefixRecord (face merger record_death record_failure merger_le_face)
open OneFamilySparseEqualCapSwitch (Invariant LeastAt)
open OneFamilyComponentMinimum (joined_step ComponentMin)
open OriginalSparseFirstFailure (Sparse)
open TriplingOneFamilySparseRequests (Q)
open TriplingFullHorizonResidual (Residual4 outside_r4_step r4_iff_collatz)
open OneFamilyResidual (StepOn)

def Record (b : ℕ) : Prop := 0 < face b ∧ ∀ c, c < b → face c < face b

/-- At each original residual record the only predicate tested is the indicator of the
ordinary component of its face minimum. The comparison uses the original rank and Below. -/
def RecordTest : Prop := ∀ b, 0<b → Sparse b → Residual4 b → Record b →
  TriplingAgreementBelowWith OneFamilyChainEndToEnd.V
    (OneFamilyComponentMinimum.Joined (face b)) b →
  Q (OneFamilyComponentMinimum.Joined (face b)) b

private theorem least_component {m : ℕ} (above_one : (1 : ℕ) < m) (minim : ComponentMin m) :
    LeastAt (OneFamilyComponentMinimum.Joined m) m := by
  have rr : OneFamilyComponentMinimum.Joined m m := ⟨0,0,rfl⟩
  have root : ¬OneFamilyComponentMinimum.Joined m 1 :=
    fun j => Nat.not_lt_of_ge (minim 1 (by decide) j) above_one
  refine ⟨by omega,fun eq => root (eq.mp rr),?_⟩
  intro y py lt
  exact iff_of_false (fun j => Nat.not_lt_of_ge (minim y py j) lt) root

/-- The published complement forces every positive strict record into Residual4. -/
theorem record_witness {b : ℕ} (h : Record b) :
    0<b ∧ Sparse b ∧ Residual4 b ∧
    TriplingAgreementBelowWith OneFamilyChainEndToEnd.V
      (OneFamilyComponentMinimum.Joined (face b)) b ∧
    ¬Q (OneFamilyComponentMinimum.Joined (face b)) b := by
  have loss := record_death h.1 h.2
  have act := OneFamilySparseActiveSection.active_of_dies loss
  have min := OneFamilySparseActiveSection.ordinary_min loss
  have inv := joined_step (face b)
  have w := record_failure h.1 h.2 inv (least_component min.1 min.2)
  refine ⟨act.1,act.2.1,?_,w.2.1,w.2.2⟩
  by_contra off
  exact w.2.2 (outside_r4_step _ inv b act.1 act.2.1 off w.2.1)

theorem records_iff_step : RecordTest ↔ StepOn Residual4 := by
  classical
  constructor
  · intro test P inv B pb sb _ below
    by_contra fail
    have active : OneFamilySparseActiveSection.Active B :=
      (OneFamilySparseActiveSection.active_iff_original pb sb).mpr (fun cb => fail (cb P inv below))
    have eq : merger B = (OneFamilySparseActiveSection.sectionEquiv ⟨B,active⟩).val := dite_eq_left active
    have large := (OneFamilySparseActiveSection.sectionEquiv ⟨B,active⟩).property.1
    have le := merger_le_face B
    have ex : ∃ b, 0<face b := ⟨B,by omega⟩
    let c := Nat.find ex
    have pos : 0<face c := Nat.find_spec ex
    have recd : Record c := ⟨pos,fun t lt => by
      have zero : ¬0<face t := Nat.find_min ex lt
      omega⟩
    obtain ⟨pc,sc,on,bc,unpaid⟩ := record_witness recd
    exact unpaid (test c pc sc on recd bc)
  · intro step b pb sb on _ below
    exact step _ (joined_step (face b)) b pb sb on below

theorem records_iff_global : RecordTest ↔ ∀ n, 0<n → ReachesOne n :=
  records_iff_step.trans r4_iff_collatz.symm

theorem official (test : RecordTest) (n : ℕ) (pn : 0<n) :
    ∃ k, collatzStep^[k] n = 1 :=
  OneFamilyResidual.official_of_residual outside_r4_step (records_iff_step.mp test) n pn

/-- A bound on the ordinary record minima and finite ordinary connectivity suffice. -/
theorem bounded_joined (U : ℕ) (bound : ∀ b, Record b → face b ≤ U)
    (small : ∀ n, 0<n → n≤U → OneFamilyComponentMinimum.Joined n 1) :
    StepOn Residual4 ∧ ∀ n, 0<n → ReachesOne n := by
  have test : RecordTest := by
    intro b _ _ _ recd _
    have min := OneFamilySparseActiveSection.ordinary_min (record_death recd.1 recd.2)
    have le := min.2 1 (by decide) (small _ recd.1 (bound b recd))
    exact False.elim (Nat.not_lt_of_ge le min.1)
  exact ⟨records_iff_step.mp test,records_iff_global.mp test⟩

theorem bounded (U : ℕ) (bound : ∀ b, Record b → face b ≤ U)
    (small : ∀ n, 0<n → n≤U → ReachesOne n) :
    StepOn Residual4 ∧ ∀ n, 0<n → ReachesOne n := by
  apply bounded_joined U bound
  intro n pn le
  obtain ⟨k,meet⟩ := (reachesOne_iff_shortcut n).mp (small n pn le)
  exact ⟨k,0,meet⟩

#print axioms record_witness
#print axioms records_iff_step
#print axioms records_iff_global
#print axioms official
#print axioms bounded_joined
#print axioms bounded

end CollatzConjecture.OneFamilySparseRecordResidual
