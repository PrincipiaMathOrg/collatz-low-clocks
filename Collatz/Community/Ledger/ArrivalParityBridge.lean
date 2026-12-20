set_option maxRecDepth 10000
/- Arrival-parity bridge for shortcut-invariant predicates.

Abstract interface behind the Guarded Height-1 outstanding-cell
fixed-`j` slices (source table n-9e1770b73d) and the Unified merged
classes: if both arms of a comparison reach 1, then every
shortcut-invariant predicate `P` agrees on the two arms (explicit
`hinv` binder, no `variable (inv ...)`); the arms meet at some equal
clock iff their arrival clocks have the same parity, in the precise
sense that same parity gives a meeting at `max a b` and opposite
parity gives no meeting at any clock `>= max a b` (after arrival the
arms cycle 1, 2, 1, 2, ... out of phase).

This is an interface lemma only.  It exhibits no helpers, pays no
cell for general `j`, does not prove Guarded 40/40 or Unified 40/40,
discharges neither callback, and does not prove Collatz. -/

namespace ArrivalParityBridge

/-- Shortcut Collatz step. -/
def T (n : Nat) : Nat := if n % 2 = 0 then n / 2 else (3 * n + 1) / 2

/-- `iter k n` is the k-fold shortcut iterate. -/
def iter : Nat → Nat → Nat
  | 0, n => n
  | k + 1, n => T (iter k n)

theorem iter_succ (k n : Nat) : iter (k + 1) n = T (iter k n) := rfl

theorem iter_add (m k n : Nat) : iter (m + k) n = iter m (iter k n) := by
  induction m with
  | zero => simp [iter]
  | succ m ih =>
      have e : m + 1 + k = (m + k) + 1 := by omega
      rw [e, iter_succ, ih, ← iter_succ]

theorem iter_one_even (t : Nat) : iter (2 * t) 1 = 1 := by
  induction t with
  | zero => rfl
  | succ t ih =>
      have h : 2 * (t + 1) = 2 + 2 * t := by omega
      rw [h, iter_add, ih]
      rfl

theorem iter_one_odd (t : Nat) : iter (2 * t + 1) 1 = 2 := by
  have h : 2 * t + 1 = 1 + 2 * t := by omega
  rw [h, iter_add, iter_one_even]
  rfl

theorem iter_one_eq (s : Nat) :
    iter s 1 = if s % 2 = 0 then 1 else 2 := by
  rcases Nat.mod_two_eq_zero_or_one s with h | h
  · have hs : s = 2 * (s / 2) := by omega
    rw [hs, iter_one_even]
    simp
  · have hs : s = 2 * (s / 2) + 1 := by omega
    rw [hs, iter_one_odd]
    simp

/-- Invariance propagates along iterates. -/
theorem p_iter {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) (k n : Nat) :
    P (iter k n) ↔ P n := by
  induction k with
  | zero => exact Iff.rfl
  | succ k ih =>
      rw [iter_succ]
      exact (hinv (iter k n)).symm.trans ih

/-- Q bridge: arms that both reach 1 agree on every
shortcut-invariant predicate. -/
theorem q_of_arrivals {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) {x y a b : Nat}
    (hx : iter a x = 1) (hy : iter b y = 1) :
    P x ↔ P y := by
  have h1 : P x ↔ P 1 := by
    rw [← hx]; exact (p_iter hinv a x).symm
  have h2 : P y ↔ P 1 := by
    rw [← hy]; exact (p_iter hinv b y).symm
  exact h1.trans h2.symm

/-- Guarded Height-1 form: buyer `B` against companion `9 * B - 1`. -/
theorem q_guarded_of_arrivals {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) {B a b : Nat}
    (hx : iter a B = 1) (hy : iter b (9 * B - 1) = 1) :
    P B ↔ P (9 * B - 1) :=
  q_of_arrivals hinv hx hy

/-- Tail value after arrival at 1. -/
theorem iter_tail {x a k : Nat} (hx : iter a x = 1) (hk : a ≤ k) :
    iter k x = if (k - a) % 2 = 0 then 1 else 2 := by
  have e : k = (k - a) + a := by omega
  have step : iter k x = iter (k - a) 1 := by
    calc iter k x = iter ((k - a) + a) x := congrArg (fun t => iter t x) e
    _ = iter (k - a) (iter a x) := iter_add (k - a) a x
    _ = iter (k - a) 1 := by rw [hx]
  rw [step, iter_one_eq]

/-- Same-parity arrivals meet at equal clock `max a b`. -/
theorem meet_of_same_parity {x y a b : Nat}
    (hx : iter a x = 1) (hy : iter b y = 1)
    (hpar : a % 2 = b % 2) :
    iter (max a b) x = iter (max a b) y := by
  rw [iter_tail hx (Nat.le_max_left a b),
      iter_tail hy (Nat.le_max_right a b)]
  have h : (max a b - a) % 2 = (max a b - b) % 2 := by omega
  rw [h]

/-- Opposite-parity arrivals never meet at any clock at or after
both arrivals. -/
theorem never_meet_tail_of_opposite_parity {x y a b k : Nat}
    (hx : iter a x = 1) (hy : iter b y = 1)
    (hpar : a % 2 ≠ b % 2) (hk : max a b ≤ k) :
    iter k x ≠ iter k y := by
  rw [iter_tail hx (Nat.le_trans (Nat.le_max_left a b) hk),
      iter_tail hy (Nat.le_trans (Nat.le_max_right a b) hk)]
  have h : (k - a) % 2 ≠ (k - b) % 2 := by
    have ha := Nat.mod_two_eq_zero_or_one a
    have hb := Nat.mod_two_eq_zero_or_one b
    omega
  intro heq
  by_cases h1 : (k - a) % 2 = 0 <;> by_cases h2 : (k - b) % 2 = 0
  · exact h (by rw [h1, h2])
  · simp [h1, h2] at heq
  · simp [h1, h2] at heq
  · have e1 : (k - a) % 2 = 1 := by
      have := Nat.mod_two_eq_zero_or_one (k - a); omega
    have e2 : (k - b) % 2 = 1 := by
      have := Nat.mod_two_eq_zero_or_one (k - b); omega
    exact h (by rw [e1, e2])

/-- Merger-below form: a common value below both arms, with Q. -/
theorem q_and_merge_below {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) {x y a b c : Nat}
    (hx : iter a x = c) (hy : iter b y = c)
    (hcx : c < x) (hcy : c < y) :
    (P x ↔ P y) ∧ c < x ∧ c < y := by
  refine ⟨?_, hcx, hcy⟩
  have h1 : P x ↔ P c := by
    rw [← hx]; exact (p_iter hinv a x).symm
  have h2 : P y ↔ P c := by
    rw [← hy]; exact (p_iter hinv b y).symm
  exact h1.trans h2.symm

end ArrivalParityBridge
