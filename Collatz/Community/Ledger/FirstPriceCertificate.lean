import Collatz.Community.Ledger.FareyDropClock

/-! A linear certificate for an exact first drop, uniform on a whole
arithmetic progression. The evaluator uses only natural arithmetic. -/
namespace CollatzConjecture.FirstPriceCertificate
open Function Q5InversePrefix PairedTerminalWindow FareyDropClock ProtectedRunReturnAlgebra
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 20000

def step (x : ℕ) := if x%2 = 0 then x/2 else (3*x+1)/2

def test (x h k : ℕ) : ℕ → Bool
  | 0 => decide (485*k ≤ 306*h)
  | d+1 => decide (h = 0 ∨ 306*h < 485*k) &&
      test (step x) (h+1) (k+x%2) d

private theorem pair (r h : ℕ) :
    step (shortcutStep^[h] r) = shortcutStep^[h+1] r ∧
      odds r h + (shortcutStep^[h] r)%2 = odds r (h+1) := by
  have hh := two_mul_step (shortcutStep^[h] r)
  rw [iterate_succ_apply',show odds r (h+1) =
      (if Even (shortcutStep^[h] r) then odds r h else odds r h + 1) by rw [odds]]
  by_cases he : Even (shortcutStep^[h] r)
  · rw [ite_eq_left he] at hh
    rw [ite_eq_left he,step,ite_eq_left (Nat.even_iff.mp he)]
    omega
  · rw [ite_eq_right he] at hh
    rw [ite_eq_right he,step,ite_eq_right (mt Nat.even_iff.mpr he)]
    rw [Nat.even_iff] at he
    omega

theorem sound (r h d : ℕ)
    (ht : test (shortcutStep^[h] r) h (odds r h) d = true) :
    (∀ i, h ≤ i → i < h+d → 0 < i → 306*i < 485*odds r i) ∧
      485*odds r (h+d) ≤ 306*(h+d) := by
  induction d generalizing h with
  | zero =>
    rw [test,decide_eq_true_eq] at ht
    exact ⟨by intros; omega,ht⟩
  | succ d ih =>
    obtain ⟨he,hk⟩ := pair r h
    rw [test,Bool.and_eq_true,decide_eq_true_eq,he,hk] at ht
    obtain ⟨ha,hb⟩ := ih (h+1) ht.2
    rw [show h+(d+1)=h+1+d by omega]
    refine ⟨?_,hb⟩
    intro i hi hi' hp
    rcases eq_or_lt_of_le hi with eq|lt
    · subst i
      exact ht.1.resolve_left hp.ne'
    · exact ha i lt hi' hp

def First (n H : ℕ) : Prop :=
  (∀ i < H, n ≤ shortcutStep^[i] n) ∧ shortcutStep^[H] n < n ∧ MeetsSmaller n

theorem family (r H : ℕ) (hr : 100000 ≤ r) (hH : 0 < H) (hl : H < 1539)
    (ht : test r 0 0 H = true) (t : ℕ) : First (r+2^H*t) H := by
  let n := r+2^H*t
  have hn : 100000 ≤ n := by dsimp [n]; omega
  obtain ⟨ha,hb⟩ := sound r 0 H (by simpa [odds] using ht)
  rw [zero_add] at ha hb
  have hp : 485*odds n H ≤ 306*H := by
    rw [show odds n H = odds r H from odds_periodic r H t H le_rfl]
    exact hb
  have he : ∀ i < H, n ≤ shortcutStep^[i] n := by
    intro i hi
    have hu := (through1538 n i hn (by omega)).mpr
    refine hu ?_ i le_rfl
    intro j hj hj'
    rw [show odds n j = odds r j from odds_periodic r H t j (by omega)]
    exact ha j (Nat.zero_le j) (by omega) hj'
  refine ⟨he,?_,hit485 n H hn hH hp⟩
  change shortcutStep^[H] n < n
  by_contra! hf
  have hall : ∀ i ≤ H, n ≤ shortcutStep^[i] n := by
    intro i hi
    rcases eq_or_lt_of_le hi with eq|lt
    · subst i; exact hf
    · exact he i lt
  exact (not_lt_of_ge hp) ((through1538 n H hn hl).mp hall H le_rfl hH)

theorem first130 (t : ℕ) : First (137438953471+2^130*t) 130 :=
  family 137438953471 130 (by decide) (by decide) (by decide) (by decide +kernel) t

theorem first268 (t : ℕ) : First (2361183241434822606847+2^268*t) 268 :=
  family 2361183241434822606847 268 (by decide) (by decide) (by decide) (by decide +kernel) t

#print axioms family
#print axioms first130
#print axioms first268
end CollatzConjecture.FirstPriceCertificate
