import Collatz.Community.Ledger.SuffixSafeConeBatch
import Collatz.Community.Ledger.SuffixSafeConeFastPrices

namespace CollatzConjecture.SuffixSafeWallet.ConeCertifiedEntry
open ConeBatch ConeSeparation ConeFastPrices

def clear (g : ℕ → ℕ) : ℕ → ℕ → ℕ → Bool
  | 0,_,_ => true
  | k+1,j,x => decide (g x≤j) && clear g k (j+1) (step x)

theorem clear_eq (g : ℕ → ℕ) (k j x : ℕ) : clear g k j x=ConeTable.clear g k j x := by
  induction k generalizing j x with
  | zero => rfl
  | succ k ih => simp only [clear,ConeTable.clear,step_eq,ih]

def entry (eligible : ℕ → Bool) (h g : ℕ → ℕ) (cap : ℕ) (heavy : List (ℕ × ℕ)) (v n : ℕ) :=
  decide (n≤h (step v)+1) &&
    (if 35<n then decide ((v,n)∈heavy) else scan (gate eligible h cap) (n-1) v) &&
    (decide (g v=0) && (if h (step v)=0 then clear g 64 1 (step v) else true))

theorem entry_eq (eligible : ℕ → Bool) (h g : ℕ → ℕ) (cap : ℕ) (heavy : List (ℕ × ℕ)) (v n : ℕ) :
    entry eligible h g cap heavy v n=ConeBatch.entry eligible h g cap heavy v n := by
  simp only [entry,ConeBatch.entry,ConeFrontier.exitTest,step_eq,clear_eq]

theorem facts {eligible : ℕ → Bool} {h g : ℕ → ℕ} {cap : ℕ} {heavy : List (ℕ × ℕ)}
    (valid : ∀ B, TriplingMersenneSupport.S B → eligible B=true)
    (limit : ∀ v, g v≤64)
    (roots : ∀ p∈heavy, scan (gate eligible h cap) (p.2-1) p.1=true)
    (cert : ∀ v, 0<h v → entry eligible h g cap heavy v (h v)=true) :
    (∀ v, h v≤h (shortcutStep v)+1) ∧ GateClosed h cap ∧ (∀ v, 0<h v → ¬Covers g 0 v) := by
  apply ConeBatch.facts valid limit roots
  intro v positive
  rw [←entry_eq]
  exact cert v positive

end CollatzConjecture.SuffixSafeWallet.ConeCertifiedEntry
