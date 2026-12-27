import Collatz.Community.Ledger.Row314PeriodCut
import Collatz.Community.Ledger.Row314DyadicAnchor
import Collatz.Community.Ledger.Row314BasinMinimum

namespace CollatzConjecture.Row314Ray29Window
open Row314CriticalTransfer (Valid Inv Active)
open Row314CriticalOriginal (old L)
open Row314Ray29Transfer (B)
open Row314UnitContacts (price29)
open Row314CommonRank (Below)
open Row314OrbitRank (Origin Agree single)
open Row314BasinMinimum (least least_le least_spec path_iff same Along)
open Row314FundedBasin (Path)
open Row314PeriodCut (Short)
open Row314DyadicAnchor (contact)
open Row314CertifiedBudgetRank (Supports)
open ThreeLowPairRank (Q)
set_option maxRecDepth 62000
set_option maxHeartbeats 13000000
set_option exponentiation.threshold 8192

variable {P : ℕ → Prop} {n t z : ℕ}

abbrev x (t : ℕ) := 36609460927+21743271936*t
abbrev y (t : ℕ) := 687202471+408146688*t

theorem exact_size (t : ℕ) :
    16*B t=2187*x t+2923 ∧ 9*B t=65536*y t+76322 ∧
    0<y t ∧ y t<x t ∧ x t%3=1 ∧ y t%3=1 ∧
    7281*y t<B t ∧ B t<7282*y t := by unfold B x y; omega

theorem left (i : Inv P) (t : ℕ) : P (B t) ↔ P (x t) :=
  contact i ⟨5004055690642,2972033482752⟩ ⟨36609460927,21743271936⟩
    24 28 t (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem right (i : Inv P) (t : ℕ) : P (9*B t-1) ↔ P (y t) := by
  rw [show 9*B t-1=45036501215777+26748301344768*t by unfold B;omega]
  exact contact i ⟨45036501215777,26748301344768⟩ ⟨687202471,408146688⟩
    24 8 t (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem arms (i : Inv P) (t : ℕ) : Q P (B t) ↔ (P (x t) ↔ P (y t)) :=
  iff_congr (left i t) (right i t)


noncomputable abbrev lowVal (t : ℕ) := least old (B t) (x t)
noncomputable abbrev highVal (t : ℕ) := least old (B t) (y t)

theorem endpoints (t : ℕ) :
    least old (B t) (B t)=lowVal t ∧ least old (B t) (9*B t-1)=highVal t := by
  obtain ⟨_,_,p,l,_⟩ := exact_size t
  exact ⟨(Row314BasinMinimum.eq_iff (by unfold B;omega : 0<B t) (p.trans l)).mpr
    (fun _ i _ => left i t),
    (Row314BasinMinimum.eq_iff (by unfold B;omega : 0<9*B t-1) p).mpr
      (fun _ i _ => right i t)⟩

theorem origin_iff :
    Origin old (B t) n ↔ lowVal t ≠ highVal t ∧ max (lowVal t) (highVal t)=n := by
  have v : Valid (B t) := ⟨by unfold B;omega,by unfold B;omega⟩
  rw [Row314BasinMinimum.origin_iff v,(endpoints t).1,(endpoints t).2]

theorem costs (t : ℕ) : lowVal t ≤ x t ∧ highVal t ≤ y t := by
  obtain ⟨_,_,p,l,u,v,_⟩ := exact_size t
  exact ⟨least_le (p.trans l) ⟨p.trans l,(show x t%3≠0 by rw [u];decide),same old (B t) _⟩,
    least_le p ⟨p,(show y t%3≠0 by rw [v];decide),same old (B t) _⟩⟩

def Exit (t k : ℕ) : Prop :=
  ∃ z, 0<z ∧ z%3≠0 ∧ z≤k ∧ Path old (old (B t)) (x t) z

theorem exit_iff {k} : Exit t k ↔ lowVal t ≤ k := by
  have p : 0<x t := by unfold x;omega
  constructor
  · rintro ⟨z,q,u,le,path⟩
    exact (least_le (V:=old) (b:=B t) (z:=z) p ⟨q,u,path_iff.mp path⟩).trans le
  intro le
  obtain ⟨q,u,e⟩ := least_spec old (B t) p
  exact ⟨lowVal t,q,u,le,path_iff.mpr e⟩

theorem bounds (q : Origin old (B t) n) : n≤x t ∧ (Exit t (y t) ↔ n≤y t) := by
  have e := (origin_iff.mp q).2
  obtain ⟨a,b⟩ := costs t
  have l := (exact_size t).2.2.2.1
  rw [exit_iff,← e]
  exact ⟨max_le a (b.trans l.le),⟨fun ok => max_le ok b,fun ok => (le_max_left _ _).trans ok⟩⟩

theorem large (q : Origin old (B t) n) (no : ¬ Exit t (y t)) :
    lowVal t = n ∧ highVal t < n ∧ ∀ k, Exit t k ↔ n ≤ k := by
  have lt : y t<lowVal t := lt_of_not_ge (fun h => no (exit_iff.mpr h))
  have e := (origin_iff.mp q).2
  have strict := (costs t).2.trans_lt lt
  rw [max_eq_left strict.le] at e
  refine ⟨e,strict.trans_eq e,fun k => ?_⟩
  rw [exit_iff,e]

theorem narrow (q : Origin old (B t) n) (ok : Exit t (y t)) :
    7281*n < B t ∧ ¬Short n := by
  have le := (bounds q).2.mp ok
  have l : 7281*n<B t := (Nat.mul_le_mul_left 7281 le).trans_lt (exact_size t).2.2.2.2.2.2.1
  have c : 973*n ≤ B t :=
    (Nat.mul_le_mul_right n (by decide : 973 ≤ 7281)).trans l.le
  exact ⟨l,Row314PeriodCut.exclude q ((Nat.mul_le_mul_left L c).trans_eq (price29 t).symm)⟩

theorem short (q : Origin old (B t) n) (s : Short n) :
    lowVal t=n ∧ highVal t<n ∧ 2^138 ∣ n+1 ∧ n%3=1 ∧
    136*n < B t ∧ B t < 973*n := by
  have l := large q (fun ok => (narrow q ok).2 s)
  exact ⟨l.1,l.2.1,Row314PeriodCut.on29 q s⟩

theorem support
    (small : ∀ n, Origin old (B t) n → Exit t (y t) → 7281*n<B t → ¬Short n → False)
    (big : ∀ n, Origin old (B t) n → y t<n → n≤x t → lowVal t=n →
      ∃ k, k<n ∧ Exit t k) :
    Supports old (B t) (old (B t)) := by
  intro P i l
  by_contra bad
  have a : Active old (B t) := ⟨⟨by unfold B;omega,by unfold B;omega⟩,P,i,l,bad⟩
  obtain ⟨n,q,_⟩ := Row314OrbitRank.assigned a
  by_cases ok : Exit t (y t)
  · exact small n q ok (narrow q ok).1 (narrow q ok).2
  have lt : y t<n := lt_of_not_ge (fun le => ok ((bounds q).2.mpr le))
  obtain ⟨k,lt',path⟩ := big n q lt (bounds q).1 (large q ok).1
  exact lt'.not_ge (((large q ok).2.2 k).mp path)

#print axioms exact_size
#print axioms arms
#print axioms endpoints
#print axioms origin_iff
#print axioms costs
#print axioms exit_iff
#print axioms bounds
#print axioms large
#print axioms narrow
#print axioms short
#print axioms support
end CollatzConjecture.Row314Ray29Window
