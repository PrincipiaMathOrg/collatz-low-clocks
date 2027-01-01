import Mathlib
import Collatz.Community.Ledger.FastSieve20

/-!
# Chunking the sieve tree by roots

`grow B L0 roots k` regrows the residue tree `k` levels above the level-`L0` nodes `roots`
(`surv_eq : surv B (L0 + k) = grow B L0 (surv B L0) k`). `sieve_all` splits the sieved cycle test
root by root, and `all_of_mod` splits a list check into the classes `g r % m = j`, so each
kernel computation stays small.
-/

namespace CollatzConjecture.FastSieveChunk

open CollatzConjecture.SignedPrefixGate CollatzConjecture.FastPeriodChunk
  CollatzConjecture.FastSieve

def grow (B L0 : ℕ) (roots : List ℕ) : ℕ → List ℕ
  | 0 => roots
  | k + 1 => ((grow B L0 roots k).flatMap fun s => [s, s + 2 ^ (L0 + k)]).filter
      fun r => !drops2 B (L0 + k + 1) r

theorem surv_eq (B L0 : ℕ) : ∀ k, surv B (L0 + k) = grow B L0 (surv B L0) k
  | 0 => rfl
  | k + 1 => by
    show surv B (L0 + k + 1) = _
    rw [surv, surv_eq B L0 k]
    rfl

theorem grow_nil (B L0 : ℕ) : ∀ k, grow B L0 [] k = []
  | 0 => rfl
  | k + 1 => by simp [grow, grow_nil B L0 k]

theorem grow_append (B L0 : ℕ) (a b : List ℕ) :
    ∀ k, grow B L0 (a ++ b) k = grow B L0 a k ++ grow B L0 b k
  | 0 => rfl
  | k + 1 => by
    simp only [grow, grow_append B L0 a b k, List.flatMap_append, List.filter_append]

theorem grow_all (B L0 k : ℕ) (F : ℕ → Bool) :
    ∀ roots : List ℕ, (grow B L0 roots k).all F = roots.all (fun r => (grow B L0 [r] k).all F)
  | [] => by simp [grow_nil]
  | r :: rs => by
    rw [show r :: rs = [r] ++ rs from rfl, grow_append, List.all_append, grow_all B L0 k F rs,
      List.all_append]
    simp

theorem sieve_all (B L0 k p : ℕ) :
    (surv B (L0 + k)).all (body p) = (surv B L0).all (fun r => (grow B L0 [r] k).all (body p)) := by
  rw [surv_eq, grow_all]

theorem all_of_mod (F : ℕ → Bool) (l : List ℕ) (g : ℕ → ℕ) (m : ℕ) (hm : 0 < m)
    (h : ∀ j < m, (l.filter fun r => g r % m = j).all F = true) : l.all F = true := by
  rw [List.all_eq_true]
  intro x hx
  have := h (g x % m) (Nat.mod_lt _ hm)
  rw [List.all_eq_true] at this
  exact this x (List.mem_filter.mpr ⟨hx, by simp⟩)

end CollatzConjecture.FastSieveChunk
