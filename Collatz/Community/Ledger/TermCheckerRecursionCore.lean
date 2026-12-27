import Collatz.Community.Ledger.TraceWeightABeta

namespace CollatzConjecture.TermCheckerRecursionCore

/- Abstract recursion-form term checker core for
lean-edfa763eb257 (term checker recursion-form rewrite +
soundness skeleton).

Chat advice noted: the kernel-cap hypothesis for the packed
checker was refuted (2000-term shards landed with the current
checker), so this file only lands the abstract recursion-form
equivalence/soundness skeleton, not a cap fix. Proved:
(1) tail-recursive term evaluation equals accumulator + sum;
(2) tail-recursive node checking is true iff every node
    value is within its bound;
(3) explicit `Nat.rec`-style bounded checking is true iff
    every index below the bound passes, with the resulting
    bound soundness corollary.
NOT proved here: equivalence to the concrete packed-blob
`ev/checkNodes/checkTerms` semantics, shard130 benchmark,
Row314 cell15 identification. Collatz is not proved. -/

def evalTail : List ℤ → ℤ → ℤ
  | [], acc => acc
  | x :: xs, acc => evalTail xs (acc + x)

theorem evalTail_eq (xs : List ℤ) (acc : ℤ) :
    evalTail xs acc = acc + xs.sum := by
  induction xs generalizing acc with
  | nil => simp [evalTail]
  | cons x xs ih =>
      simp only [evalTail, List.sum_cons]
      rw [ih]
      ring

def checkTail : List (ℤ × ℤ) → Bool
  | [] => true
  | p :: ps => decide (p.1 ≤ p.2) && checkTail ps

theorem checkTail_eq_true_iff (ps : List (ℤ × ℤ)) :
    checkTail ps = true ↔ ∀ p ∈ ps, p.1 ≤ p.2 := by
  induction ps with
  | nil => simp [checkTail]
  | cons p ps ih =>
      simp only [checkTail, Bool.and_eq_true, decide_eq_true_eq,
        List.mem_cons, forall_eq_or_imp]
      rw [ih]

def checkNat : ℕ → (ℕ → Bool) → Bool
  | 0, _ => true
  | n + 1, f => f n && checkNat n f

theorem checkNat_eq_true_iff (n : ℕ) (f : ℕ → Bool) :
    checkNat n f = true ↔ ∀ k, k < n → f k = true := by
  induction n with
  | zero => simp [checkNat]
  | succ n ih =>
      simp only [checkNat, Bool.and_eq_true]
      rw [ih]
      constructor
      · rintro ⟨hn, hlt⟩ k hk
        rcases Nat.lt_succ_iff_lt_or_eq.mp hk with h | h
        · exact hlt k h
        · rw [h]; exact hn
      · intro h
        exact ⟨h n (Nat.lt_succ_self n),
          fun k hk => h k (Nat.lt_succ_of_lt hk)⟩

theorem checkNat_sound {n : ℕ} {value bound : ℕ → ℤ}
    (h : checkNat n (fun k => decide (value k ≤ bound k)) = true)
    {k : ℕ} (hk : k < n) : value k ≤ bound k := by
  have hk' := (checkNat_eq_true_iff n _).mp h k hk
  exact of_decide_eq_true hk'

end CollatzConjecture.TermCheckerRecursionCore
