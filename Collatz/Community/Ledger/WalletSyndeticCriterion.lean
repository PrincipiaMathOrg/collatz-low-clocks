import Collatz.Community.Ledger.WalletThickOrbitBasins
import Collatz.Ledger.BasinDensityBridge
namespace CollatzConjecture.WalletSyndeticCriterion
open WalletWholeWindow (T)
theorem monochrome {P : ℕ → Prop} (inv : ∀ n,P n↔P (T n)) (x : ℕ)
    (xp : 0<x) (L d s H : ℕ) :
    ∃ t,H≤t ∧ t ≡ s [MOD 2^d] ∧ ∀ i≤L,(P (t+i) ↔ P x) :=by
  have eq (j n : ℕ) : P n ↔ P (T^[j] n) :=by
    induction j generalizing n with
    | zero => rfl
    | succ j ih => rw [Function.iterate_succ_apply];exact (inv n).trans (ih _)
  obtain ⟨t,j,k,tb,_,phase,all⟩:=WalletThickOrbitBasins.component x xp L d s H
  refine ⟨t,tb,phase,?_⟩
  intro i hi
  exact (eq j _).trans ((all i hi) ▸ (eq k x).symm)

theorem monochrome_mod {P : ℕ → Prop} (inv : ∀ n,P n↔P (T n)) (x : ℕ)
    (xp : 0<x) (L m s H : ℕ) (mp : 0 < m) :
    ∃ t,H≤t ∧ t ≡ s [MOD m] ∧ ∀ i≤L,(P (t+i) ↔ P x) :=by
  obtain ⟨t,large,_,win⟩:=monochrome inv x xp (L+2*m) 0 0 H
  obtain ⟨v,vs,addr⟩:=WalletThickOrbitBasins.offset t m s mp
  refine ⟨t+v,by omega,addr,?_⟩
  intro i hi
  simpa [Nat.add_assoc] using win (v+i) (by omega)

def BoundedGaps (P : ℕ → Prop) := ∃ m s L H : ℕ,
    0 < m ∧ ∀ t,H≤t → t ≡ s [MOD m] → ∃ i≤L,P (t+i)

theorem bounded_iff {P : ℕ → Prop} (inv : ∀ n,P n↔P (T n)) :
    BoundedGaps P ↔ ∀ n,0<n → P n :=by
  constructor
  · rintro ⟨m,s,L,H,mp,hits⟩ n np
    obtain ⟨t,tb,pre,mono⟩:=monochrome_mod inv n np L m s H mp
    obtain ⟨i,hi,belongs⟩:=hits t tb pre
    exact (mono i hi).mp belongs
  · intro all
    exact ⟨1,0,0,1,by decide,fun t hi _=>⟨0,le_rfl,by simpa using all t hi⟩⟩

theorem open_steps : (NoNontrivialCycle ∧ NoDivergentOrbit) ↔ BoundedGaps ReachesOne :=by
  have inv (n : ℕ) : ReachesOne n↔ReachesOne (T n) :=by
    rw [reachesOne_iff_shortcut,reachesOne_iff_shortcut]
    exact (shortcutReachesOne_step_iff n).symm
  rw [bounded_iff inv]
  exact ⟨fun ⟨cy,di⟩=>collatz_of_open_steps cy di,open_steps_of_collatz⟩
#print axioms monochrome
#print axioms bounded_iff
#print axioms open_steps
end CollatzConjecture.WalletSyndeticCriterion
