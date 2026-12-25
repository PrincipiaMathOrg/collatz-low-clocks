import Mathlib
import Collatz.Community.Ledger.TopMergeAbstract

/-!
[lean-h] Remainder draft for lean-d614cc3577f7 follow-up (42-class
instantiation). NOT submitted: TopMergeAbstract check 7476a7b1 in flight,
one-in-flight discipline. Syntax not yet Lean-verified; first land check
is the test, proof-only fixes expected at most.

Content: odd-part uniqueness (the merge step: two towers whose merged
values are 2^t * m and 2^s * m' with m, m' odd and equal values have
m = m'), and the ratio-4 corollary matching denX = 4 * denY in 26 of the
42 classes (16 s=7 classes have ratio 1, already theorem-s7 / d846).

Exact table verification (2026-12-22, audit/lean-h-d614-verify.py):
42 rows, all pass s = v2(r)+2, mod = 2^(14-s), oddpart(3^r-1) % mod =
bd_residue, denX = ratio * denY, ratio in {1,4}, denX | A*bd+B,
denY | A*bd+B, oddpart((A*bd+B)/denX) = oddpart((A*bd+B)/denY) for
bd = oddpart(3^r-1) exactly. 11 distinct (s,k,A,B,denX,denY) patterns.
CAUTION: the same A,B with bd' = oddpart(3^(r+2)-1) does NOT give
denY | A*bd'+B in ratio-4 rows; the d+2 tower merge must go through
v2-forcing / congruence, not literal numerator divisibility. Do not
state it that way.
mu/Gamma NOT established.
-/

namespace CollatzConjecture.TopMergeRemainder

/-- Odd-part uniqueness: equal values with odd cofactors of powers of
two have equal cofactors (and equal exponents). -/
theorem odd_cofactor_unique {t s m k : ℕ} (hm : Odd m) (hk : Odd k)
    (h : 2 ^ t * m = 2 ^ s * k) : t = s ∧ m = k := by
  rcases le_total t s with hts | hts
  · obtain ⟨u, rfl⟩ := Nat.le.dest hts
    rw [pow_add] at h
    have h2 : m = 2 ^ u * k := by
      apply Nat.eq_of_mul_eq_mul_left (pow_pos (by norm_num : (0:ℕ) < 2) t)
      rw [h]; ring
    rcases Nat.eq_zero_or_pos u with hu | hu
    · subst hu; simp at h2; exact ⟨rfl, h2⟩
    · obtain ⟨u', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hu)
      obtain ⟨b, hb⟩ : 2 ∣ m := ⟨2 ^ u' * k, by rw [h2, pow_succ]; ring⟩
      obtain ⟨a, ha⟩ := hm
      omega
  · obtain ⟨u, rfl⟩ := Nat.le.dest hts
    rw [pow_add] at h
    have h2 : 2 ^ u * m = k := by
      apply Nat.eq_of_mul_eq_mul_left (pow_pos (by norm_num : (0:ℕ) < 2) s)
      rw [← h]; ring
    rcases Nat.eq_zero_or_pos u with hu | hu
    · subst hu; simp at h2; exact ⟨rfl, h2⟩
    · obtain ⟨u', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hu)
      obtain ⟨b, hb⟩ : 2 ∣ k := ⟨2 ^ u' * m, by rw [← h2, pow_succ]; ring⟩
      obtain ⟨a, ha⟩ := hk
      omega

/-- Ratio-4 merge corollary: if the two merged values are odd cofactors
of powers of two and the values agree after the denX = 4 * denY scaling
(caller supplies the value equality via v2-forcing), the odd merged
values agree, hence peel/word agree by TopMergeAbstract.merge_two_sided. -/
theorem merge_of_odd_cofactors {t s m k : ℕ} (hm : Odd m) (hk : Odd k)
    (h : 2 ^ t * m = 2 ^ s * k) : m = k :=
  (odd_cofactor_unique hm hk h).2

end CollatzConjecture.TopMergeRemainder
