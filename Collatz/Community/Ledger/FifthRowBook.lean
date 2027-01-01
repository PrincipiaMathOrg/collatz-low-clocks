import Collatz.Community.Ledger.FifthRowSheetA
import Collatz.Community.Ledger.FifthRowSheetB
import Collatz.Community.Ledger.FifthRowSheetC
import Collatz.Community.Ledger.FifthRowSheetD
namespace CollatzConjecture.FifthRowBook
open FifthRowWord
open TriplingAffineRoute (value)
open EightGateMixedRow (source)
set_option maxHeartbeats 6000000
set_option maxRecDepth 48000

def rows := FifthRowSheetA.rows++FifthRowSheetB.rows++FifthRowSheetC.rows++FifthRowSheetD.rows
theorem checked : rows.all verifies=true := by simp only [rows,List.all_append,FifthRowSheetA.checked,FifthRowSheetB.checked,FifthRowSheetC.checked,FifthRowSheetD.checked,Bool.true_and]

def select (q : ℕ) : Sheet :=
  (rows.find? (fun s=>q%486%s.old.step==s.old.first)).getD FifthRowSheetA.row0

theorem chosen (q : ℕ) : select q∈rows ∧ q=(select q).old.first+(select q).old.step*(q/(select q).old.step) := by
  have table : (List.range 486).all (fun r=>rows.any (fun s=>r%s.old.step==s.old.first))=true := by decide +kernel
  obtain ⟨v,mv,hit⟩:=List.any_eq_true.mp (List.all_eq_true.mp table (q%486) (List.mem_range.mpr (Nat.mod_lt _ (by decide))))
  cases ans : rows.find? (fun s=>q%486%s.old.step==s.old.first) with
  | none =>
    have h:=List.find?_eq_none.mp ans v mv
    simp [hit] at h
  | some s =>
    have mem:=List.mem_of_find?_eq_some ans
    have pred : (q%486%s.old.step==s.old.first)=true := List.find?_some (p:=fun r : Sheet=>q%486%r.old.step==r.old.first) ans
    have yes:=beq_iff_eq.mp pred
    have all : rows.all (fun r=>decide (r.old.step∣486))=true := by decide +kernel
    have dv:=of_decide_eq_true (List.all_eq_true.mp all s mem)
    rw [Nat.mod_mod_of_dvd q dv] at yes
    have eq:=Nat.mod_add_div q s.old.step
    rw [yes] at eq
    simpa [select,ans] using And.intro mem eq.symm

def gain (q : ℕ) := (select q).gain
theorem range (q : ℕ) : 5843 ≤ gain q ∧ gain q ≤ 98502 := by
  have table : rows.all (fun r=>decide (5843 ≤ r.gain ∧ r.gain ≤ 98502))=true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp table (select q) (chosen q).1)

theorem extrema : gain 0=7788 ∧ gain 10=98502 ∧ ∃ q < 486,gain q=5843 := by
  exact ⟨by decide +kernel,by decide +kernel,⟨152,by decide,by decide +kernel⟩⟩

private def failedAt (s : Sheet) (f : TriplingAffineRoute.Form) (k : ℕ) : Bool :=
  decide (DeepTypedWords.fifth*source (s.old.first+s.old.step*k) ≤
    (s.gain+1)*DeepTypedWords.units (value f k%576)*value f k)

private def failure (s : Sheet) := s.endpoints.any fun f=>
  failedAt s f 0 || failedAt s f (DeepTypedWords.fifth*source s.old.first+1)

theorem optimal (q : ℕ) : ∃ k f, f∈(select q).endpoints ∧
    DeepTypedWords.fifth*source ((select q).old.first+(select q).old.step*k) ≤
      (gain q+1)*DeepTypedWords.units (value f k%576)*value f k := by
  have table : rows.all failure=true := by decide +kernel
  obtain ⟨f,mem,pass⟩:=List.any_eq_true.mp (List.all_eq_true.mp table _ (chosen q).1)
  rcases Bool.or_eq_true_iff.mp pass with atZero|atFar
  · exact ⟨0,f,mem,of_decide_eq_true atZero⟩
  · exact ⟨_,f,mem,of_decide_eq_true atFar⟩

theorem max_fails (q : ℕ) : bound (select q) (gain q+1)=false := by
  have ok:=List.all_eq_true.mp checked _ (chosen q).1
  have no := (Bool.and_eq_true_iff.mp ok).2
  simpa [gain] using no

theorem exact_endpoints {P : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (q : ℕ)
    (pay : ∀ f∈(select q).endpoints, P (value f (q/(select q).old.step)) ↔ P (9*value f (q/(select q).old.step)-1)) :
    P (source q) ↔ P (9*source q-1) := by
  obtain ⟨mem,eq⟩:=chosen q
  have receipt:=exact_cover inv (select q) (q/(select q).old.step) (List.all_eq_true.mp checked _ mem) pay
  rwa [←eq] at receipt

theorem cover {P : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (q : ℕ)
    (pay : ∀ n,DeepTypedWords.cheap (source q) (gain q) n → (P n ↔ P (9*n-1))) :
    P (source q) ↔ P (9*source q-1) := by
  apply exact_endpoints inv
  intro f mem
  obtain ⟨yes,eq⟩:=chosen q
  have cost:=priced (List.all_eq_true.mp checked _ yes) mem (q/(select q).old.step)
  rw [←eq] at cost
  exact pay _ cost

#print axioms cover
#print axioms optimal
#print axioms max_fails
#print axioms extrema
end CollatzConjecture.FifthRowBook
