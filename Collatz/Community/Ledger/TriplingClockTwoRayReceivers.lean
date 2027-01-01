import Collatz.Community.Ledger.TriplingClockThreeJointFourthReduction
import Collatz.Community.Ledger.TriplingClockTwoRayReceiverDataA
import Collatz.Community.Ledger.TriplingClockTwoRayReceiverDataB
import Collatz.Community.Ledger.TriplingClockTwoRayReceiverDataC

namespace CollatzConjecture.TriplingClockTwoRayReceiver.Data

set_option maxRecDepth 24000

def mergeRows : List Row := rowsM0

theorem mergeRows_verified : mergeRows.all check=true := by simp [mergeRows,ok_rowsM0]

theorem mergeRows_length : mergeRows.length=94 := by simp [mergeRows,len_rowsM0]

def intervalRows : List Row := rowsI0 ++ rowsI1 ++ rowsI2 ++ rowsI3 ++ rowsI4 ++ rowsI5 ++ rowsI6 ++ rowsI7 ++ rowsI8 ++ rowsI9

theorem intervalRows_verified : intervalRows.all check=true := by simp [intervalRows,List.all_append,ok_rowsI0,ok_rowsI1,ok_rowsI2,ok_rowsI3,ok_rowsI4,ok_rowsI5,ok_rowsI6,ok_rowsI7,ok_rowsI8,ok_rowsI9]

theorem intervalRows_length : intervalRows.length=2339 := by simp [intervalRows,List.length_append,len_rowsI0,len_rowsI1,len_rowsI2,len_rowsI3,len_rowsI4,len_rowsI5,len_rowsI6,len_rowsI7,len_rowsI8,len_rowsI9]

def catalogue : List Row := mergeRows ++ intervalRows

theorem checked {r : Row} (h : r ∈ catalogue) : check r=true := by
  have ok : catalogue.all check=true := by simp [catalogue,List.all_append,mergeRows_verified,intervalRows_verified]
  exact List.all_eq_true.mp ok r h

theorem catalogue_length : catalogue.length=2433 := by simp [catalogue,List.length_append,mergeRows_length,intervalRows_length]

#print axioms checked

#print axioms catalogue_length

end CollatzConjecture.TriplingClockTwoRayReceiver.Data

namespace CollatzConjecture.TriplingClockTwoRayReceiver.Data
open TriplingChargedClassRank
open TriplingLowClockTree (NCover)
set_option maxRecDepth 24000

theorem mergeFlags : mergeRows.all Row.merge=true := by decide +kernel

/-- All enumerated merge rays give ordinary equivalence for every cofactor. -/
theorem merge_comparison {r : Row} (mem : r∈mergeRows) {P : ℕ→Prop}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (k : ℕ) :
    P (parent r k) ↔ P (9*parent r k-1) :=
  ordinary (checked (List.mem_append_left _ mem)) (List.all_eq_true.mp mergeFlags r mem) hp k

/-- The two-arm comparison at a checked ray uses only the interval at its own parent. -/
theorem cofactor_comparison {r : Row} (mem : r∈catalogue) {P : ℕ→Prop}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (k : ℕ)
    (fund : r.merge=false → Interval P (parent r k)) :
    P ((parent r k)/2) ↔ P ((81*parent r k-2)/8) := cofactor (checked mem) hp k fund

/-- Every catalogued parent comparison holds below that parent at a certified rank. -/
theorem priced_comparison {r : Row} (mem : r∈catalogue) {P : ℕ→Prop}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (k : ℕ)
    {bl : List (ℕ×ℕ)} {t : NCover} (cert : gSafe bl 38 38 t 2 1=true)
    (below : TriplingAgreementBelowWith (rank bl) P (parent r k)) :
    P (parent r k) ↔ P (9*parent r k-1) := priced (checked mem) hp k cert below

#print axioms merge_comparison
#print axioms cofactor_comparison
#print axioms priced_comparison
end CollatzConjecture.TriplingClockTwoRayReceiver.Data

namespace CollatzConjecture.TriplingClockTwoRayReceiver.Data
open TriplingChargedClassRank
open TriplingLowClockTree (NCover)

/-- The 2,433 entries are whole progressions in the physical parameter t. -/
def ReceiverAt (t : ℕ) : Prop :=
  ∃ r ∈ catalogue, ∃ k : ℕ, t = r.A/144 + (r.S/144)*k

theorem receiverAt_iff (t : ℕ) :
    ReceiverAt t ↔ ∃ r ∈ catalogue, ∃ k : ℕ, 10+144*t = parent r k := by
  have uniform {r : Row} (mem : r ∈ catalogue) (k : ℕ) :
      parent r k = 10+144*(r.A/144+(r.S/144)*k) := by
    have sh : r.A%144=10 ∧ r.S%144=0 := of_decide_eq_true (Bool.and_eq_true_iff.mp (checked mem)).1
    have a : r.A=10+144*(r.A/144) := by omega
    have s : r.S=144*(r.S/144) := by omega
    unfold parent
    conv_lhs => rw [a,s]
    ring
  constructor
  · rintro ⟨r,mem,k,eq⟩
    exact ⟨r,mem,k,by rw [uniform mem k,eq]⟩
  · rintro ⟨r,mem,k,eq⟩
    rw [uniform mem k] at eq
    exact ⟨r,mem,k,by omega⟩

/-- Only the target row excludes catalogued parents from the callback. -/
def Uncovered (g d D B : ℕ) : Prop :=
  (g,d,D) = (2,1,4) → ∀ r ∈ catalogue, ∀ k : ℕ, B ≠ parent r k

theorem uncovered_fiber (t : ℕ) :
    Uncovered 2 1 4 (10+144*t) ↔ ¬ ReceiverAt t := by
  rw [receiverAt_iff]
  simp [Uncovered]

/-- Fill the removed callback cases using the same Below at exactly 2^d*u. -/
theorem fill {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {bl : List (ℕ × ℕ)} {tree : NCover} (cert : gSafe bl 38 38 tree 2 1=true)
    {d D g u v : ℕ} (shape : 3^D*u=1+2^g*v)
    (below : TriplingAgreementBelowWith (rank bl) P (2^d*u))
    (rest : Uncovered g d D (2^d*u) → (P u ↔ P v)) : P u ↔ P v := by
  classical
  by_cases which : (g,d,D)=(2,1,4)
  · obtain ⟨rfl,rfl,rfl⟩ : g=2 ∧ d=1 ∧ D=4 := by simpa only [Prod.mk.injEq] using which
    change 81*u=1+4*v at shape
    by_cases hit : ∃ r ∈ catalogue, ∃ k : ℕ, 2*u=parent r k
    · obtain ⟨r,mem,k,hB⟩ := hit
      have hb : TriplingAgreementBelowWith (rank bl) P (parent r k) := by rw [←hB]; exact below
      have floor : parent r k ≤ rank bl (parent r k) := by unfold rank; split <;> omega
      have paid := cofactor_comparison mem hp k (fun _ n pos fee =>
        interval_of cert hp (prices bl) hb pos (fee.trans_le floor))
      rw [←hB,show 2*u/2=u by omega,show (81*(2*u)-2)/8=v by omega] at paid
      exact paid
    · exact rest (fun _ r mem k hB => hit ⟨r,mem,k,hB⟩)
  · exact rest (fun e => (which e).elim)

end CollatzConjecture.TriplingClockTwoRayReceiver.Data

namespace CollatzConjecture.TriplingClockTwoJointFourth
open TriplingClockThreeJointFourthTree (Free rank)
open TriplingClockTwoRayReceiver.Data (Uncovered)

/-- At the landed M36 predecessor, only off-catalogue free parents of (2;1,4) remain. -/
def Remaining (P : ℕ → Prop) : Prop :=
  ∀ d D g u v : ℕ, TriplingClockThreeJointFourthReduction.Profile g d D →
    Free (2^d*u) → (2^d*u)%9=1 → Odd u → Odd v → 3^D*u=1+2^g*v →
    Uncovered g d D (2^d*u) → TriplingAgreementBelowWith rank P (2^d*u) → (P u ↔ P v)

theorem collatz (low : Remaining ReachesOne) (n : ℕ) (pos : 0<n) : ReachesOne n := by
  apply TriplingClockThreeJointFourthReduction.collatz _ n pos
  intro d D g u v prof free adm ou ov shape below
  have hp (x : ℕ) : ReachesOne x ↔ ReachesOne (shortcutStep x) := by
    rw [reachesOne_iff_shortcut x,reachesOne_iff_shortcut (shortcutStep x)]
    exact (shortcutReachesOne_step_iff x).symm
  exact TriplingClockTwoRayReceiver.Data.fill hp TriplingClockThreeJointFourthTree.certificate
    shape below (fun off => low d D g u v prof free adm ou ov shape off below)

#print axioms collatz
end CollatzConjecture.TriplingClockTwoJointFourth
