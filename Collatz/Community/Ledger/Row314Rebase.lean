import Collatz.Community.Ledger.OneFamilyRetainedSource
import Collatz.Community.Ledger.Row314CriticalTransfer

namespace CollatzConjecture.Row314Rebase
open OneFamilyRetainedSource (Keep live step_odd odd_drop)
open Row314CriticalTransfer (Inv)
open TriplingOneFamilySparseRequests (drops)

set_option maxHeartbeats 12000000
set_option maxRecDepth 30000

def index (n : ℕ) : ℕ :=
  if n%3=2 then (2*n-1)/3 else if n%9=4 then (8*n-5)/9 else n

def Row (u : ℕ) : Prop :=
  u%36=3 ∨ u%36=7 ∨ u%36=15 ∨ u%36=19 ∨ u%36=27

def NoEarlier (P : ℕ → Prop) (n : ℕ) : Prop :=
  ∀ y, 0<y → y < n → Keep y → ¬(P n ↔ P y)

variable {P : ℕ → Prop} {n u : ℕ}

theorem back (inv : Inv P) (e : n%3=2) : P n ↔ P ((2*n-1)/3) := by
  have a := inv ((2*n-1)/3)
  rw [step_odd (by omega : (2*n-1)/3%2=1),show (3*((2*n-1)/3)+1)/2=n by omega] at a
  exact a.symm

theorem twice (inv : Inv P) (e : n%9=4) : P n ↔ P ((8*n-5)/9) := by
  have a := inv (2*n)
  rw [shortcutStep,if_pos (Nat.even_iff.mpr (by omega)),show 2*n/2=n by omega] at a
  have b := back inv (n:=2*n) (by omega)
  have d := back inv (n:=(2*(2*n)-1)/3) (by omega)
  rw [show (2*((2*(2*n)-1)/3)-1)/3=(8*n-5)/9 by omega] at d
  exact a.symm.trans (b.trans d)

theorem entry (inv : Inv P) (four : n%4=3) :
    0 < index n ∧ index n≤n ∧ index n%4=3 ∧ (P n ↔ P (index n)) := by
  unfold index
  split
  · rename_i e
    exact ⟨by omega,by omega,by omega,back inv e⟩
  split
  · rename_i e
    exact ⟨by omega,by omega,by omega,twice inv e⟩
  exact ⟨by omega,le_rfl,four,Iff.rfl⟩

theorem row_of (four : u%4=3) (t : u%3≠2) (v : u%9≠4) : Row u := by
  have cls : ∀ r : Fin 36, r.val%4=3 → r.val%3≠2 → r.val%9≠4 →
      r.val=3 ∨ r.val=7 ∨ r.val=15 ∨ r.val=19 ∨ r.val=27 := by decide +kernel
  have h := cls ⟨u%36,Nat.mod_lt _ (by decide)⟩
  change u%36%4=3 → u%36%3≠2 → u%36%9≠4 → Row u at h
  rw [Nat.mod_mod_of_dvd _ (by decide : 4∣36),
      Nat.mod_mod_of_dvd _ (by decide : 3∣36),
      Nat.mod_mod_of_dvd _ (by decide : 9∣36)] at h
  exact h four t v

theorem position (inv : Inv P) (four : n%4=3) (no : NoEarlier P n) :
    Row (index n) ∧ live (index n) := by
  obtain ⟨p,le,four',eq⟩ := entry inv four
  constructor
  · by_cases smaller : index n < n
    · have div : index n%3=0 := by
        by_contra ne
        exact no _ p smaller (.inr (.inl ne)) eq
      exact row_of four' (by omega) (by omega)
    have same : index n=n := by omega
    rw [same]
    unfold index at same
    split at same
    · omega
    split at same
    · omega
    exact row_of four (by omega) (by omega)
  unfold live
  cases h : drops (index n) (Nat.size (index n)) (index n) with
  | false => rfl
  | true =>
    obtain ⟨y,yp,lt,unit,hit⟩ := odd_drop inv (by omega) h
    exact (no _ yp (lt.trans_le le) (.inr (.inl unit)) (eq.trans hit)).elim

#print axioms back
#print axioms twice
#print axioms entry
#print axioms position
end CollatzConjecture.Row314Rebase
