import Collatz.Community.Ledger.WalletSyndeticCriterion
import Collatz.Community.Ledger.PairedWalkDensity
namespace CollatzConjecture.WalletInvariantDensity
open PairedWalk (Sparse hits)
open WalletWholeWindow (T)
noncomputable section
open scoped Classical

theorem full_windows {P : ℕ→Prop} (inv : ∀ n,P n↔P (T n)) {x : ℕ} (xp : 0<x)
    (hx : P x) (N m s H : ℕ) (mp : 0 < m) :
    ∃ a,H≤a ∧ a ≡ s [MOD m] ∧ hits P a N=N :=by
  obtain ⟨a,ab,addr,all⟩:=WalletSyndeticCriterion.monochrome_mod inv x xp N m s H mp
  refine ⟨a,ab,addr,?_⟩
  unfold hits
  rw [Finset.filter_true_of_mem]
  · simp
  · intro i hi
    exact (all _ (Finset.mem_range.mp hi).le).mpr hx

theorem sparse_iff {P : ℕ→Prop} (inv : ∀ n,P n↔P (T n)) :
    Sparse P ↔ ∀ n,0<n → ¬P n :=by
  constructor
  · intro sparse n np hit
    obtain ⟨M,cap⟩:=sparse (1/2) (by norm_num)
    obtain ⟨a,_,_,full⟩:=full_windows inv np hit (M+1) 1 0 0 (by decide)
    have bad:=cap (M+1) (by omega) a
    rw [full] at bad;push_cast at bad;linarith [Nat.cast_nonneg (α:=ℝ) M]
  · intro all
    apply (PairedWalk.Sparse.singleton 0).subset
    intro t ht
    by_contra ne
    exact all _ (by omega) ht

def PositiveLower (P : ℕ→Prop) := ∃ δ : ℝ,0<δ ∧ ∃ M : ℕ,∀ N≥M,∀ a,
  δ*N ≤ (hits P a N:ℝ)

theorem lower_iff {P : ℕ→Prop} (inv : ∀ n,P n↔P (T n)) :
    PositiveLower P ↔ ∀ n,0<n → P n :=by
  constructor
  · rintro ⟨δ,dp,M,low⟩ n np
    by_contra! off
    have ni (x : ℕ) : (¬P x)↔¬P (T x) :=(inv x).not
    obtain ⟨a,_,_,absent⟩:=WalletSyndeticCriterion.monochrome_mod ni n np (M+1) 1 0 0 (by decide)
    have zero : hits P a (M+1)=0 :=by
      unfold hits
      rw [Finset.filter_false_of_mem];rfl
      intro i hi
      exact (absent i (Finset.mem_range.mp hi).le).mpr off
    have bad:=low (M+1) (by omega) a
    rw [zero] at bad
    have pos : 0<δ*((M+1:ℕ):ℝ) :=by positivity
    norm_num at bad;push_cast at pos;linarith
  · intro all
    refine ⟨1/2,by norm_num,2,?_⟩
    intro N hn a
    have cap : N-1≤hits P a N :=by
      calc N-1=(Finset.range (N-1)).card :=by simp
           _ ≤ _ :=by
              apply Finset.card_le_card_of_injOn (fun i=>i+1)
              · intro i hi
                have small:=Finset.mem_range.mp hi
                apply Finset.mem_filter.mpr
                change i+1∈Finset.range N ∧ P (a+(i+1))
                exact ⟨Finset.mem_range.mpr (by omega),all _ (by omega)⟩
              · intro i _ j _ eq
                change i+1=j+1 at eq
                omega
    have bd : N≤2*hits P a N :=by omega
    have bd' : (N:ℝ)≤2*(hits P a N:ℝ) :=by exact_mod_cast bd
    linarith

theorem open_steps : (NoNontrivialCycle ∧ NoDivergentOrbit) ↔ PositiveLower ReachesOne :=by
  have inv (n : ℕ) : ReachesOne n↔ReachesOne (T n) :=by
    rw [reachesOne_iff_shortcut,reachesOne_iff_shortcut]
    exact (shortcutReachesOne_step_iff n).symm
  rw [lower_iff inv]
  exact ⟨fun ⟨cy,di⟩=>collatz_of_open_steps cy di,open_steps_of_collatz⟩

#print axioms full_windows
#print axioms sparse_iff
#print axioms lower_iff
#print axioms open_steps
end
end CollatzConjecture.WalletInvariantDensity
