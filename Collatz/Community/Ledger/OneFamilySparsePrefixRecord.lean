import Collatz.Community.Ledger.OneFamilySparseActiveSection

namespace CollatzConjecture.OneFamilySparsePrefixRecord

open OneFamilySparseActiveSection (Dies Active sectionEquiv)
open OneFamilySparseEqualCapSwitch (LeastAt Invariant Earlier)
open OriginalSparseFirstFailure (Sparse upper)
open TriplingOneFamilySparseRequests (Q)
open OneFamilyComponentMinimum (ComponentMin joined_label joined_step)
private abbrev J := OneFamilyComponentMinimum.Joined

private theorem exists_min {x : ℕ} (px : 0 < x) : ∃ n, 0 < n ∧ J x n :=
  ⟨x,px,0,0,rfl⟩

/-- Least positive number in the ordinary component of x, with value zero at x=0. -/
noncomputable def ordMin (x : ℕ) : ℕ := by
  classical
  exact if hx : 0 < x then Nat.find (exists_min hx) else 0

private theorem min_spec {x : ℕ} (px : 0 < x) :
    0 < ordMin x ∧ J x (ordMin x) ∧ ComponentMin (ordMin x) := by
  classical
  have id : ordMin x = Nat.find (exists_min px) := by simp [ordMin,px]
  rw [id]
  obtain ⟨p,h⟩ := Nat.find_spec (exists_min px)
  refine ⟨p,h,fun y py hy => Nat.find_min' (exists_min px) ⟨py,?_⟩⟩
  exact (joined_label (joined_step x) hy).mp h

open Classical in
/-- Zero at omitted buyers and ordinary loops. -/
noncomputable def face (c : ℕ) : ℕ :=
  if 0 < c ∧ Sparse c ∧ ordMin c ≠ ordMin (upper c)
  then max (ordMin c) (ordMin (upper c)) else 0

open Classical in
noncomputable def merger (c : ℕ) : ℕ :=
  if h : Active c then (sectionEquiv ⟨c,h⟩).val else 0

private theorem upper_pos {c : ℕ} (pc : 0<c) : 0 < upper c := by dsimp [upper]; omega

private theorem paid_below {c m : ℕ} {P : ℕ → Prop} (inv : Invariant P) (hm : LeastAt P m)
    (pc : 0 < c) (sc : Sparse c) (lt : face c < m) : Q P c := by
  classical
  have l := min_spec pc
  have r := min_spec (upper_pos pc)
  have left := joined_label inv l.2.1
  have right := joined_label inv r.2.1
  by_cases eq : ordMin c = ordMin (upper c)
  · rw [eq] at left
    exact left.trans right.symm
  · have form : face c = max (ordMin c) (ordMin (upper c)) := ite_eq_left ⟨pc,sc,eq⟩
    rw [form] at lt
    exact left.trans ((hm.2.2 _ l.1 (lt_of_le_of_lt (le_max_left _ _) lt)).trans
      ((hm.2.2 _ r.1 (lt_of_le_of_lt (le_max_right _ _) lt)).symm.trans right.symm))

private theorem record_data {c : ℕ} (pos : 0 < face c) :
    (0<c ∧ Sparse c) ∧ (1 < face c ∧ ComponentMin (face c)) ∧
    ∀ P, Invariant P → LeastAt P (face c) → ¬ Q P c := by
  classical
  by_cases reg : 0 < c ∧ Sparse c ∧ ordMin c ≠ ordMin (upper c)
  · have l := min_spec reg.1
    have r := min_spec (upper_pos reg.1)
    have form : face c = max (ordMin c) (ordMin (upper c)) := ite_eq_left reg
    rcases lt_or_gt_of_ne reg.2.2 with lt | gt
    · rw [max_eq_right (Nat.le_of_lt lt)] at form
      rw [form]
      refine ⟨⟨reg.1,reg.2.1⟩,⟨by omega,r.2.2⟩,?_⟩
      intro P inv hm q
      exact hm.2.1 (((joined_label inv r.2.1).symm.trans q.symm).trans
        ((joined_label inv l.2.1).trans (hm.2.2 _ l.1 lt)))
    · rw [max_eq_left (Nat.le_of_lt gt)] at form
      rw [form]
      refine ⟨⟨reg.1,reg.2.1⟩,⟨by omega,l.2.2⟩,?_⟩
      intro P inv hm q
      exact hm.2.1 (((joined_label inv l.2.1).symm.trans q).trans
        ((joined_label inv r.2.1).trans (hm.2.2 _ r.1 gt)))
  · simp [face,reg] at pos

/-- Every invariant with this least opposite input has its first genuine separation here. -/
theorem record_failure {c : ℕ} (pos : 0 < face c) (prior : ∀ t, t<c → face t < face c)
    {P : ℕ → Prop} (inv : Invariant P) (hm : LeastAt P (face c)) :
    Earlier c P ∧ TriplingAgreementBelowWith OneFamilyChainEndToEnd.V P c ∧ ¬ Q P c := by
  have data := record_data pos
  have old : Earlier c P := fun t pt st lt => paid_below inv hm pt st (prior t lt)
  exact ⟨old,OriginalSparseComponentSeparation.below_of_earlier_labels inv data.1.2 old,
    data.2.2 P inv hm⟩

/-- At a strict ordinary record the assigned minimum is the ordinary record itself. -/
theorem record_death {c : ℕ} (pos : 0 < face c) (prior : ∀ t, t<c → face t < face c) :
    Dies c (face c) := by
  have data := record_data pos
  obtain ⟨d,death,_⟩ := OneFamilySparseActiveSection.unique_price data.2.1.1 data.2.1.2
  have active := OneFamilySparseActiveSection.active_of_dies death
  have w := OneFamilySparseActiveSection.original_witness death
  have thisRecord := record_failure pos prior w.1 w.2.2.1
  rcases lt_trichotomy d c with lt | eq | gt
  · exact False.elim (w.2.2.2.2 (thisRecord.1 d active.1 active.2.1 lt))
  · exact eq ▸ death
  · exact False.elim (thisRecord.2.2 (w.2.1 c data.1.1 data.1.2 gt))

theorem merger_le_face (c : ℕ) : merger c ≤ face c := by
  classical
  by_cases act : Active c
  · have eq : merger c = (sectionEquiv ⟨c,act⟩).val := dite_eq_left act
    have loss := OneFamilySparseActiveSection.section_spec ⟨c,act⟩
    rw [eq]
    have w := OneFamilySparseActiveSection.original_witness loss
    exact Nat.le_of_not_gt (fun lt => w.2.2.2.2 (paid_below w.1 w.2.2.1 act.1 act.2.1 lt))
  · simp [merger,act]

/-- Inclusive maximum with the empty prefix represented by zero. -/
def peak (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => f 0
  | u+1 => max (peak f u) (f (u+1))

private theorem le_peak (f : ℕ → ℕ) {t u : ℕ} (le : t ≤ u) : f t ≤ peak f u := by
  induction u with
  | zero =>
    obtain rfl : t=0 := by omega
    exact le_rfl
  | succ u ih =>
    rcases Nat.eq_or_lt_of_le le with eq | lt
    · subst t; exact le_max_right _ _
    · exact le_trans (ih (by omega)) (le_max_left _ _)

/-- The two full prefixes have exactly the same maximum, including loops and empty prefixes. -/
theorem peak_eq (u : ℕ) : peak merger u = peak face u := by
  classical
  induction u with
  | zero =>
    have zero : face 0 = 0 := by simp [face]
    have le := merger_le_face 0
    change merger 0 = face 0
    omega
  | succ u ih =>
    change max (peak merger u) (merger (u+1)) = max (peak face u) (face (u+1))
    rw [ih]
    by_cases recd : peak face u < face (u+1)
    · have prior : ∀ t, t<u+1 → face t < face (u+1) :=
        fun t lt => lt_of_le_of_lt (le_peak face (by omega : t ≤ u)) recd
      have death := record_death (lt_of_le_of_lt (Nat.zero_le _) recd) prior
      have act := OneFamilySparseActiveSection.active_of_dies death
      have actual := OneFamilySparseActiveSection.section_spec ⟨u+1,act⟩
      have eq := (OneFamilySparseActiveSection.unique_input act).unique actual death
      rw [show merger (u+1) = (sectionEquiv ⟨u+1,act⟩).val from dite_eq_left act,eq]
    · have le := merger_le_face (u+1)
      omega

/-- The first ordinary record reaching the given least opposite input lies at or below
the failing buyer. The predicate at its assigned minimum can be supplied by original_witness. -/
theorem move_failure {b m : ℕ} {P : ℕ → Prop} (pb : 0 < b) (sb : Sparse b)
    (inv : Invariant P) (hm : LeastAt P m) (fail : ¬Q P b) :
    ∃ c, c ≤ b ∧ m ≤ face c ∧ Dies c (face c) ∧ ∀ t, t<c → face t < face c := by
  classical
  have bound : m ≤ face b :=
    Nat.le_of_not_gt (fun lt => fail (paid_below inv hm pb sb lt))
  have exists' : ∃ t, m ≤ face t := ⟨b,bound⟩
  let c := Nat.find exists'
  have current : m ≤ face c := Nat.find_spec exists'
  have prior : ∀ t, t<c → face t < face c := by
    intro t lt
    have miss : ¬m ≤ face t := Nat.find_min exists' lt
    omega
  exact ⟨c,Nat.find_min' exists' bound,current,record_death (lt_of_lt_of_le hm.1 current) prior,prior⟩

#print axioms move_failure
#print axioms record_failure
#print axioms record_death
#print axioms merger_le_face
#print axioms peak_eq
end CollatzConjecture.OneFamilySparsePrefixRecord
