import Collatz.Community.Ledger.Row314PeriodReceipts
import Collatz.Community.Ledger.Row314IssuerA
import Collatz.Community.Ledger.Row314IssuerC

namespace CollatzConjecture.Row314PeriodCut

open Row314PeriodPrefix (starts Period address)
open Row314PeriodReceipts
open Row314CriticalOriginal (L old original_buyer)
open Row314OrbitRank (Origin)
open Row314UnitSingle (Root)
open Row314OrbitSource (Orbit)
open Row314JointUnit (near_bound)
open Row314UnitContacts (near40 near29 price29)
open Row314Ray29Transfer (B)
open Row314Ray40Price (buyer)
set_option maxHeartbeats 32000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 8192

variable {t b n j : ℕ}

theorem twice (a : Period 138 j n) : Period 138 (j+j) n := by
  intro i le
  rw [Nat.add_assoc]
  exact (a (j+i) (by omega)).trans (a i (by omega))

theorem residues (r : Root n) : n%3=1 ∨ n%9=5 := by
  have big := r.1
  have unit := r.2.1
  by_cases h : n%3=1
  · exact Or.inl h
  by_cases s : n%9=5
  · exact Or.inr s
  let v := (2*n-1)/3
  have p : 0 < v := by unfold v;omega
  have l : v < n := by unfold v;omega
  have odd : v%2=1 := by unfold v;omega
  have u : v%3≠0 := by unfold v;omega
  have e : shortcutStep v=n := by
    rw [OneFamilyRetainedSource.step_odd odd]
    unfold v;omega
  exact (r.2.2 v p u l (show Orbit n v from ⟨0,1,e.symm⟩)).elim

theorem impossible (q : Origin old b n) (fit : L*(136*n) ≤ old b)
    (a : Period 138 6 n) (v : n%64=59) : False := by
  obtain ⟨t,e⟩ := address (k:=67) (v:=2^67-5) a v (by decide +kernel)
  exact (Row314SmallCycles.starting (Row314SmallCycles.avoid q fit)).1
    ⟨t+1,by norm_num at e ⊢ <;> omega⟩

theorem last4 (a : Period 138 4 n) (v : n%16=15) : 2^138 ∣ n+1 := by
  obtain ⟨t,e⟩ := address (k:=138) (v:=2^138-1) a v (by decide +kernel)
  exact ⟨t+1,by norm_num at e ⊢ <;> omega⟩

theorem test4 (q : Origin old b n) (fit : L*(136*n) ≤ old b)
    (a : Period 138 4 n) : 2^138 ∣ n+1 := by
  have s := starts q.root
  have w : n%16=7 ∨ n%16=11 ∨ n%16=15 := by omega
  rcases w with v|v|v
  · exact (noP4_7 q fit a v).elim
  · exact (noP4_11 q fit a v).elim
  · exact last4 a v

theorem last5 (a : Period 138 5 n) (v : n%32=31) : 2^138 ∣ n+1 := by
  obtain ⟨t,e⟩ := address (k:=138) (v:=2^138-1) a v (by decide +kernel)
  exact ⟨t+1,by norm_num at e ⊢ <;> omega⟩

theorem test5 (q : Origin old b n) (fit : L*(136*n) ≤ old b)
    (a : Period 138 5 n) : 2^138 ∣ n+1 := by
  have s := starts q.root
  have w : n%32=7 ∨ n%32=15 ∨ n%32=27 ∨ n%32=31 := by omega
  rcases w with v|v|v|v
  · exact (noP5_7 q fit a v).elim
  · exact (noP5_15 q fit a v).elim
  · exact (noP5_27 q fit a v).elim
  · exact last5 a v

theorem last6 (a : Period 138 6 n) (v : n%64=63) : 2^138 ∣ n+1 := by
  obtain ⟨t,e⟩ := address (k:=138) (v:=2^138-1) a v (by decide +kernel)
  exact ⟨t+1,by norm_num at e ⊢ <;> omega⟩

theorem test6 (q : Origin old b n) (fit : L*(136*n) ≤ old b)
    (a : Period 138 6 n) : 2^138 ∣ n+1 := by
  have s := starts q.root
  have w : n%64=7 ∨ n%64=15 ∨ n%64=27 ∨ n%64=31 ∨ n%64=39 ∨ n%64=47 ∨ n%64=59 ∨ n%64=63 := by omega
  rcases w with v|v|v|v|v|v|v|v
  · exact (noP6_7 q fit a v).elim
  · exact (noP6_15 q fit a v).elim
  · exact (noP6_27 q fit a v).elim
  · exact (noP6_31 q fit a v).elim
  · exact (noP6_39 q fit a v).elim
  · exact (noP6_47 q fit a v).elim
  · exact (impossible q fit a v).elim
  · exact last6 a v

def Short (n : ℕ) := ∃ j, 0 < j ∧ j ≤ 6 ∧ Period 138 j n

theorem short_case (q : Origin old b n) (fit : L*(136*n) ≤ old b) (s : Short n) :
    2^138 ∣ n+1 ∧ n%3=1 := by
  obtain ⟨j,p,l,a⟩ := s
  have dv : 2^138 ∣ n+1 := by
    rcases (show j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 ∨ j=6 by omega) with rfl|rfl|rfl|rfl|rfl|rfl
    · exact test4 q fit (twice (twice a))
    · exact test4 q fit (twice a)
    · exact test6 q fit (twice a)
    · exact test4 q fit a
    · exact test5 q fit a
    exact test6 q fit a
  refine ⟨dv,(residues q.root).resolve_right ?_⟩
  have cash : L*(17*n) ≤ old b := (Nat.mul_le_mul_left _ (by omega : 17*n ≤ 136*n)).trans fit
  intro h
  exact Row314IssuerC.obstruction q cash h
    (dvd_trans (by decide +kernel : (2:ℕ)^70 ∣ 2^138) dv)

theorem exclude (q : Origin old b n) (cash : L*(973*n) ≤ old b) : ¬Short n := by
  intro h
  have fit : L*(136*n) ≤ old b := (Nat.mul_le_mul_left _ (by omega : 136*n ≤ 973*n)).trans cash
  obtain ⟨dv,k⟩ := short_case q fit h
  exact Row314IssuerA.obstruction q cash k
    (dvd_trans (by decide +kernel : (2:ℕ)^76 ∣ 2^138) dv)

theorem on40 (q : Origin old (buyer t) n) : ¬Short n := by
  apply exclude q
  rw [original_buyer]
  have := near_bound q (near40 t)
  exact Nat.mul_le_mul_left _ (by omega)

theorem on29 (q : Origin old (B t) n) (a : Short n) :
    2^138 ∣ n+1 ∧ n%3=1 ∧ 136*n < B t ∧ B t < 973*n := by
  have h := near_bound q (near29 t)
  have f : L*(136*n) ≤ old (B t) := (Nat.mul_le_mul_left _ h.le).trans_eq (price29 t).symm
  obtain ⟨dv,cls⟩ := short_case q f a
  refine ⟨dv,cls,h,lt_of_not_ge ?_⟩
  intro ge
  exact exclude q ((Nat.mul_le_mul_left _ ge).trans_eq (price29 t).symm) a

#print axioms residues
#print axioms impossible
#print axioms short_case
#print axioms exclude
#print axioms on40
#print axioms on29
end CollatzConjecture.Row314PeriodCut
