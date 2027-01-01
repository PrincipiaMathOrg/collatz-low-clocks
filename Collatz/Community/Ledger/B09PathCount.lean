import Collatz.Community.Ledger.B09PrefixSurvival

namespace CollatzConjecture.B09PathCount
open Finset Function
set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option maxRecDepth 14000


open B09PrefixSurvival
/-- W-1 and W need not have the same label. Each surviving member gives a
separate prefix constraint, with no independence assumption. -/
def Pass (C d s k n : ℕ) :=
  ∀ h, h ≤ k → 2^(d+h) ≤ C*3^(s+shortcutOddCount h n)

def paths (C : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, d, s => if 2^d ≤ C*3^s then 1 else 0
  | k+1, d, s => if 2^d ≤ C*3^s then paths C k (d+1) s + paths C k (d+1) (s+1) else 0

def test (C : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, d, s, _ => if 2^d ≤ C*3^s then 1 else 0
  | k+1, d, s, n => if 2^d ≤ C*3^s then test C k (d+1) (s+n%2) (shortcutStep n) else 0

theorem next {C d s k n : ℕ} :
    Pass C d s (k+1) n ↔ 2^d ≤ C*3^s ∧ Pass C (d+1) (s+n%2) k (shortcutStep n) := by
  have eq (h : ℕ) :
      (2^(d+(h+1)) ≤ C*3^(s+shortcutOddCount (h+1) n)) ↔
        2^(d+1+h) ≤ C*3^(s+n%2+shortcutOddCount h (shortcutStep n)) := by
    rw [shortcutOddCount_succ_mod,show d+(h+1)=d+1+h by omega,
        show s+(shortcutOddCount h (shortcutStep n)+n%2)=s+n%2+shortcutOddCount h (shortcutStep n) by omega]
  constructor
  · intro u
    exact ⟨by simpa [shortcutOddCount] using u 0 (by omega),
      fun h le => (eq h).mp (u (h+1) (by omega))⟩
  rintro ⟨u,v⟩ h le
  cases h with
  | zero => simpa [shortcutOddCount] using u
  | succ h => exact (eq h).mpr (v h (by omega))

theorem spec (C d s k n : ℕ) : test C k d s n = 1 ↔ Pass C d s k n := by
  induction k generalizing d s n with
  | zero => simp [test,Pass,shortcutOddCount]
  | succ k ih =>
    rw [test,next]
    split_ifs with l <;> simp [l,ih]

theorem step (a b i : ℕ) :
    shortcutStep (a+b*(2*i)) = shortcutStep a + 3^(a%2)*b*i := by
  rw [show a+b*(2*i)=a+2^1*(b*i) by ring]
  have e := shortcutIterate_add_two_pow_mul 1 a (b*i)
  rcases show a%2=0 ∨ a%2=1 by omega with h|h <;> simpa [shortcutOddCount,Nat.even_iff,h,mul_assoc] using e

theorem pairs (f : ℕ → ℕ) (n : ℕ) :
    (∑ i ∈ range (2*n), f i) = ∑ i ∈ range n, (f (2*i)+f (2*i+1)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 2*(n+1)=2*n+1+1 by omega,sum_range_succ,sum_range_succ,sum_range_succ,ih]
    omega

#print axioms next
#print axioms spec
#print axioms step
#print axioms pairs
end CollatzConjecture.B09PathCount
