/-!
# The shortcut step for files that import nothing

This file imports nothing, not even Mathlib. It holds the definitions and lemmas that the
ledger's standalone files restate one by one: the step `T`, its iterate `iter`, the cycle
`1 → 2 → 1`, the transport of an invariant label, the payment predicate `Paid` with the
comparison `Q`, the odd count with the affine transport, and the count of a Boolean predicate
below a bound.

To use it, import it, open the namespace and delete the copies:

```
import Collatz.Community.Ledger.StandaloneShortcut

namespace MyFile
open CollatzConjecture.Standalone
```

The names and statements below are the ones the standalone files use most, so the rest of such
a file reads as before. A declaration that a file keeps for itself takes precedence over the
opened one. Remove a copy together with the copies it is stated about: a file that keeps its
own `T` should keep its own `iter` and the lemmas on it. A `#print axioms` line that names a
removed copy by its full name has to go as well.

| what a file needs | here |
| --- | --- |
| the step and its values | `T`, `T_even`, `T_odd`, `T_of_even`, `T_of_odd`, `T_add_even` |
| the iterate, stepping last | `iter`, `iter_succ` (by `rfl`), `iter_add` |
| the iterate, stepping first | `iter_succ'` |
| the orbit of `1` | `iter_one_even`, `iter_one_odd`, `iter_one_eq` |
| a label `∀ n, P n ↔ P (T n)` along an orbit | `p_iter`, `p_iter'`, `p_agree_of_meet` |
| both arms reach `1` | `q_of_arrivals`, and `never_meet_of_arrivals` for equal clocks |
| orbits that intersect | `Meets`, `Meets.symm`, `Meets.trans`, `Meets.label` |
| the comparison at `B` and `9 * B - 1` | `Q`, `Paid`, `ClassPaid`, `q_of_paid`, `q_of_classPaid` |
| what `Paid` says | `paid_iff_meets`: the two arms meet |
| odd steps and the affine transport | `oddCount`, `oddCount_succ'`, `transport`, `iter_add_pow` |
| how many `r < L` satisfy `p` | `count`, `count_le`, `count_eq_iff`, `count_not_add`, … |

`iter` applies the step last. A file whose own iterate applies it first,
`iter (k + 1) n = iter k (T n)`, has that equation here as the lemma `iter_succ'`, so a proof
that used it by `rfl` needs `iter_succ'` in its place. On numerals the two agree by evaluation.

Nothing here mentions the ledger's `shortcutStep`, which lives behind Mathlib. The module
`StandaloneShortcutLink` proves once that `T` and `iter` are `shortcutStep` and its iterate, that
`Paid B` is `ShortcutMeets B (9 * B - 1)`, that `oddCount` is `shortcutOddCount` and that `count`
is Mathlib's `Nat.count`. A file built on this one is therefore linked to the ledger's
definitions without a line of its own.
-/

namespace CollatzConjecture.Standalone

/-! ## The step -/

/-- The shortcut step: an even number is halved, an odd `n` goes to `(3 * n + 1) / 2`. -/
def T (n : Nat) : Nat := if n % 2 = 0 then n / 2 else (3 * n + 1) / 2

theorem T_even {n : Nat} (h : n % 2 = 0) : T n = n / 2 := by
  unfold T
  split
  · rfl
  · omega

theorem T_odd {n : Nat} (h : n % 2 = 1) : T n = (3 * n + 1) / 2 := by
  unfold T
  split
  · omega
  · rfl

theorem T_of_even (y : Nat) : T (2 * y) = y := by
  rw [T_even (by omega)]
  omega

theorem T_of_odd (y : Nat) : T (2 * y + 1) = 3 * y + 2 := by
  rw [T_odd (by omega)]
  omega

theorem T_one : T 1 = 2 := rfl

theorem T_two : T 2 = 1 := rfl

/-- Adding an even number changes the step by that number halved, tripled on an odd start. -/
theorem T_add_even (y t : Nat) : T (y + 2 * t) = T y + (if y % 2 = 1 then 3 * t else t) := by
  rcases Nat.mod_two_eq_zero_or_one y with h | h
  · rw [T_even (n := y + 2 * t) (by omega), T_even h]
    split <;> omega
  · rw [T_odd (n := y + 2 * t) (by omega), T_odd h]
    split <;> omega

/-! ## The iterate -/

/-- `iter k n` applies `T` to `n`, `k` times. The step is applied last:
`iter (k + 1) n = T (iter k n)` holds by `rfl`. -/
def iter : Nat → Nat → Nat
  | 0, n => n
  | k + 1, n => T (iter k n)

theorem iter_zero (n : Nat) : iter 0 n = n := rfl

theorem iter_succ (k n : Nat) : iter (k + 1) n = T (iter k n) := rfl

theorem iter_add (m k n : Nat) : iter (m + k) n = iter m (iter k n) := by
  induction m with
  | zero => rw [Nat.zero_add]; rfl
  | succ m ih =>
    have e : m + 1 + k = (m + k) + 1 := by omega
    rw [e]
    show T (iter (m + k) n) = T (iter m (iter k n))
    rw [ih]

/-- The unfolding with the step applied first. -/
theorem iter_succ' (k n : Nat) : iter (k + 1) n = iter k (T n) :=
  iter_add k 1 n

/-! ## The orbit of `1` -/

theorem iter_one_even (t : Nat) : iter (2 * t) 1 = 1 := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have e : 2 * (t + 1) = 2 + 2 * t := by omega
    rw [e, iter_add, ih]
    rfl

theorem iter_one_odd (t : Nat) : iter (2 * t + 1) 1 = 2 := by
  show T (iter (2 * t) 1) = 2
  rw [iter_one_even]
  rfl

/-- From `1` the orbit is `1` at even times and `2` at odd times. -/
theorem iter_one_eq (s : Nat) : iter s 1 = if s % 2 = 0 then 1 else 2 := by
  rcases Nat.mod_two_eq_zero_or_one s with h | h
  · have hs : iter s 1 = iter (2 * (s / 2)) 1 := by
      congr 1
      omega
    rw [hs, iter_one_even]
    split <;> omega
  · have hs : iter s 1 = iter (2 * (s / 2) + 1) 1 := by
      congr 1
      omega
    rw [hs, iter_one_odd]
    split <;> omega

/-- Once an orbit is at `1`, its later values are the orbit of `1`. -/
theorem iter_tail {x a k : Nat} (hx : iter a x = 1) (hk : a ≤ k) :
    iter k x = iter (k - a) 1 := by
  have e : iter k x = iter ((k - a) + a) x := by
    congr 1
    omega
  rw [e, iter_add, hx]

/-! ## Invariant labels -/

/-- A label that the step preserves is constant along an orbit. -/
theorem p_iter {P : Nat → Prop} (hinv : ∀ n, P n ↔ P (T n)) (k n : Nat) :
    P n ↔ P (iter k n) := by
  induction k with
  | zero => exact Iff.rfl
  | succ k ih => exact ih.trans (hinv (iter k n))

/-- `p_iter` read from the orbit back to its start. -/
theorem p_iter' {P : Nat → Prop} (hinv : ∀ n, P n ↔ P (T n)) (k n : Nat) :
    P (iter k n) ↔ P n :=
  (p_iter hinv k n).symm

/-- Two numbers whose orbits share a value carry the same label. -/
theorem p_agree_of_meet {P : Nat → Prop} (hinv : ∀ n, P n ↔ P (T n)) {x y a c : Nat}
    (h : iter a x = iter c y) : P x ↔ P y := by
  have hx : P x ↔ P (iter a x) := p_iter hinv a x
  have hy : P y ↔ P (iter c y) := p_iter hinv c y
  rw [h] at hx
  exact hx.trans hy.symm

/-- Two numbers that both reach `1` carry the same label. -/
theorem q_of_arrivals {P : Nat → Prop} {x y a b : Nat} (hinv : ∀ n, P n ↔ P (T n))
    (hx : iter a x = 1) (hy : iter b y = 1) : P x ↔ P y :=
  p_agree_of_meet hinv (hx.trans hy.symm)

/-- Arrivals at `1` at clocks of the same parity agree at every later common clock. -/
theorem meet_of_same_parity {x y a b k : Nat} (hx : iter a x = 1) (hy : iter b y = 1)
    (hpar : a % 2 = b % 2) (ha : a ≤ k) (hb : b ≤ k) : iter k x = iter k y := by
  rw [iter_tail hx ha, iter_tail hy hb, iter_one_eq, iter_one_eq]
  have e : (k - a) % 2 = (k - b) % 2 := by omega
  rw [e]

/-- Arrivals at `1` at clocks of opposite parity never agree at equal clocks: after arriving,
the two orbits run through `1, 2, 1, 2, …` out of phase. -/
theorem never_meet_of_arrivals {x y a b : Nat} (hx : iter a x = 1) (hy : iter b y = 1)
    (hpar : a % 2 ≠ b % 2) : ∀ k, iter k x ≠ iter k y := by
  intro k hk
  have hK : iter (a + b + k) x = iter (a + b + k) y := by
    rw [iter_add (a + b) k x, hk, ← iter_add]
  have ex : iter (a + b + k) x = iter (b + k) 1 := iter_tail hx (by omega) |>.trans (by
    congr 1
    omega)
  have ey : iter (a + b + k) y = iter (a + k) 1 := iter_tail hy (by omega) |>.trans (by
    congr 1
    omega)
  rw [ex, ey, iter_one_eq, iter_one_eq] at hK
  split at hK <;> split at hK <;> omega

/-! ## Orbits that meet -/

/-- The orbits of `x` and `y` share a value. -/
def Meets (x y : Nat) : Prop := ∃ a b : Nat, iter a x = iter b y

theorem Meets.refl (x : Nat) : Meets x x := ⟨0, 0, rfl⟩

theorem Meets.symm {x y : Nat} (h : Meets x y) : Meets y x :=
  match h with
  | ⟨a, b, e⟩ => ⟨b, a, e.symm⟩

theorem Meets.trans {x y z : Nat} (h₁ : Meets x y) (h₂ : Meets y z) : Meets x z :=
  match h₁, h₂ with
  | ⟨a, b, e₁⟩, ⟨c, d, e₂⟩ =>
    ⟨c + a, b + d,
      calc iter (c + a) x = iter c (iter a x) := iter_add c a x
        _ = iter c (iter b y) := by rw [e₁]
        _ = iter (c + b) y := (iter_add c b y).symm
        _ = iter (b + c) y := by rw [Nat.add_comm c b]
        _ = iter b (iter c y) := iter_add b c y
        _ = iter b (iter d z) := by rw [e₂]
        _ = iter (b + d) z := (iter_add b d z).symm⟩

theorem meets_iter (k n : Nat) : Meets n (iter k n) := ⟨k, 0, rfl⟩

theorem meets_of_arrivals {x y a b : Nat} (hx : iter a x = 1) (hy : iter b y = 1) :
    Meets x y :=
  ⟨a, b, hx.trans hy.symm⟩

/-- Numbers whose orbits meet carry the same label. -/
theorem Meets.label {P : Nat → Prop} (hinv : ∀ n, P n ↔ P (T n)) {x y : Nat}
    (h : Meets x y) : P x ↔ P y :=
  match h with
  | ⟨_, _, e⟩ => p_agree_of_meet hinv e

/-! ## The comparison at `B` and `9 * B - 1` -/

/-- The comparison at `B`: the label agrees at `B` and at `9 * B - 1`. -/
def Q (P : Nat → Prop) (B : Nat) : Prop :=
  P B ↔ P (9 * B - 1)

/-- `B` is paid: both arms reach `1`, or the arms agree after equally many steps, or both arms
meet the orbit of a helper `H`. By `paid_iff_meets` this says that the two arms meet. -/
def Paid (B : Nat) : Prop :=
  ((∃ a : Nat, iter a B = 1) ∧ (∃ b : Nat, iter b (9 * B - 1) = 1)) ∨
  (∃ k : Nat, iter k B = iter k (9 * B - 1)) ∨
  (∃ H a c b d : Nat,
    iter a B = iter c H ∧ iter b (9 * B - 1) = iter d H)

/-- Every member `f u` of the residue class `u % M = r` is paid. -/
def ClassPaid (f : Nat → Nat) (r M : Nat) : Prop :=
  ∀ u : Nat, u % M = r → Paid (f u)

theorem paid_of_arrivals {B a b : Nat} (ha : iter a B = 1) (hb : iter b (9 * B - 1) = 1) :
    Paid B :=
  Or.inl ⟨⟨a, ha⟩, ⟨b, hb⟩⟩

theorem paid_of_sync {B k : Nat} (h : iter k B = iter k (9 * B - 1)) : Paid B :=
  Or.inr (Or.inl ⟨k, h⟩)

theorem paid_of_helper {B H a c b d : Nat} (ha : iter a B = iter c H)
    (hb : iter b (9 * B - 1) = iter d H) : Paid B :=
  Or.inr (Or.inr ⟨H, a, c, b, d, ha, hb⟩)

/-- **`Paid B` says that the arms `B` and `9 * B - 1` meet.** Each alternative of `Paid` gives a
meeting, and a meeting is the third alternative with the helper `9 * B - 1`. -/
theorem paid_iff_meets (B : Nat) : Paid B ↔ Meets B (9 * B - 1) := by
  constructor
  · intro h
    rcases h with ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ | ⟨k, hk⟩ | ⟨H, a, c, b, d, ha, hb⟩
    · exact ⟨a, b, ha.trans hb.symm⟩
    · exact ⟨k, k, hk⟩
    · exact Meets.trans ⟨a, c, ha⟩ (Meets.symm ⟨b, d, hb⟩)
  · intro h
    rcases h with ⟨a, b, e⟩
    exact paid_of_helper (H := 9 * B - 1) (c := b) (b := 0) (d := 0) e rfl

/-- A paid `B` satisfies the comparison for every invariant label. -/
theorem q_of_paid {P : Nat → Prop} (hinv : ∀ n, P n ↔ P (T n)) {B : Nat} (h : Paid B) :
    Q P B :=
  ((paid_iff_meets B).mp h).label hinv

theorem q_of_classPaid {P : Nat → Prop} (hinv : ∀ n, P n ↔ P (T n)) {f : Nat → Nat}
    {r M : Nat} (h : ClassPaid f r M) {u : Nat} (hu : u % M = r) : Q P (f u) :=
  q_of_paid hinv (h u hu)

/-! ## Odd steps and the affine transport -/

/-- The number of odd values among the first `k` terms `n, T n, …` of the orbit of `n`. -/
def oddCount : Nat → Nat → Nat
  | 0, _ => 0
  | k + 1, x => (if x % 2 = 1 then 1 else 0) + oddCount k (T x)

theorem oddCount_zero (x : Nat) : oddCount 0 x = 0 := rfl

theorem oddCount_succ (k x : Nat) :
    oddCount (k + 1) x = (if x % 2 = 1 then 1 else 0) + oddCount k (T x) := rfl

/-- The odd count with the last term split off. -/
theorem oddCount_succ' (k x : Nat) :
    oddCount (k + 1) x = oddCount k x + (if iter k x % 2 = 1 then 1 else 0) := by
  induction k generalizing x with
  | zero =>
    show (if x % 2 = 1 then 1 else 0) + 0 = 0 + (if x % 2 = 1 then 1 else 0)
    omega
  | succ k ih =>
    rw [oddCount_succ (k + 1) x, ih (T x), oddCount_succ k x, iter_succ' k x]
    omega

theorem oddCount_le (k x : Nat) : oddCount k x ≤ k := by
  induction k generalizing x with
  | zero => exact Nat.le_refl 0
  | succ k ih =>
    have h := ih (T x)
    rw [oddCount_succ]
    split <;> omega

/-- **Affine transport.** The first `k ≤ N` steps act on `a + 2 ^ N * u` as on `a`, and the
offset `2 ^ N * u` loses a factor `2` and gains a factor `3` at each odd step. -/
theorem transport (k N a u : Nat) (hk : k ≤ N) :
    iter k (a + 2 ^ N * u) = iter k a + 3 ^ oddCount k a * 2 ^ (N - k) * u := by
  induction k with
  | zero =>
    show a + 2 ^ N * u = a + 3 ^ 0 * 2 ^ (N - 0) * u
    rw [Nat.pow_zero, Nat.one_mul, Nat.sub_zero]
  | succ k ih =>
    have e : 2 ^ (N - k) = 2 * 2 ^ (N - (k + 1)) := by
      have h : N - k = (N - (k + 1)) + 1 := by omega
      rw [h, Nat.pow_succ, Nat.mul_comm]
    have halve :
        iter k a + 3 ^ oddCount k a * 2 ^ (N - k) * u =
          iter k a + 2 * (3 ^ oddCount k a * 2 ^ (N - (k + 1)) * u) := by
      rw [e]
      congr 1
      ac_rfl
    show T (iter k (a + 2 ^ N * u)) =
      T (iter k a) + 3 ^ oddCount (k + 1) a * 2 ^ (N - (k + 1)) * u
    rw [ih (Nat.le_of_succ_le hk), halve, T_add_even, oddCount_succ']
    by_cases h : iter k a % 2 = 1
    · simp only [h, ↓reduceIte, Nat.pow_succ]
      congr 1
      ac_rfl
    · simp only [h, ↓reduceIte, Nat.add_zero]

/-- `transport` at `N = k`: `k` steps turn the stride `2 ^ k` into `3 ^ oddCount k a`. -/
theorem iter_add_pow (k a u : Nat) :
    iter k (a + 2 ^ k * u) = iter k a + 3 ^ oddCount k a * u := by
  have h := transport k k a u (Nat.le_refl k)
  rw [Nat.sub_self, Nat.pow_zero, Nat.mul_one] at h
  exact h

/-! ## Counting below a bound -/

/-- `count p L` is the number of `r < L` with `p r = true`. -/
def count (p : Nat → Bool) : Nat → Nat
  | 0 => 0
  | L + 1 => count p L + (if p L then 1 else 0)

theorem count_zero (p : Nat → Bool) : count p 0 = 0 := rfl

theorem count_succ (p : Nat → Bool) (L : Nat) :
    count p (L + 1) = count p L + (if p L then 1 else 0) := rfl

theorem count_le (p : Nat → Bool) (L : Nat) : count p L ≤ L := by
  induction L with
  | zero => exact Nat.le_refl 0
  | succ L ih =>
    rw [count_succ]
    split <;> omega

theorem count_congr {p q : Nat → Bool} {L : Nat} (h : ∀ r : Nat, r < L → p r = q r) :
    count p L = count q L := by
  induction L with
  | zero => rfl
  | succ L ih =>
    rw [count_succ, count_succ, ih fun r hr => h r (Nat.lt_succ_of_lt hr),
      h L (Nat.lt_succ_self L)]

theorem count_mono {a b : Nat → Bool} {L : Nat}
    (hsub : ∀ r : Nat, r < L → a r = true → b r = true) : count a L ≤ count b L := by
  induction L with
  | zero => exact Nat.le_refl 0
  | succ L ih =>
    have h := ih fun r hr => hsub r (Nat.lt_succ_of_lt hr)
    have hL := hsub L (Nat.lt_succ_self L)
    rw [count_succ, count_succ]
    cases ha : a L with
    | false => cases hb : b L <;> simp <;> omega
    | true => rw [hL ha]; simp; omega

theorem count_eq_of_all {p : Nat → Bool} {L : Nat} (h : ∀ r : Nat, r < L → p r = true) :
    count p L = L := by
  induction L with
  | zero => rfl
  | succ L ih =>
    rw [count_succ, ih fun r hr => h r (Nat.lt_succ_of_lt hr), h L (Nat.lt_succ_self L)]
    rfl

theorem count_eq_imp_all {p : Nat → Bool} {L : Nat} (h : count p L = L) :
    ∀ r : Nat, r < L → p r = true := by
  induction L with
  | zero => exact fun r hr => absurd hr (Nat.not_lt_zero r)
  | succ L ih =>
    intro r hr
    have hle := count_le p L
    rw [count_succ] at h
    cases hp : p L with
    | false =>
      rw [hp] at h
      simp at h
      omega
    | true =>
      rw [hp] at h
      simp at h
      rcases Nat.lt_succ_iff_lt_or_eq.mp hr with hr' | hr'
      · exact ih h r hr'
      · rw [hr']; exact hp

/-- The count is full exactly when the predicate holds everywhere below the bound. -/
theorem count_eq_iff {p : Nat → Bool} {L : Nat} :
    count p L = L ↔ ∀ r : Nat, r < L → p r = true :=
  ⟨count_eq_imp_all, count_eq_of_all⟩

theorem count_not_add (p : Nat → Bool) (L : Nat) :
    count (fun r => !p r) L + count p L = L := by
  induction L with
  | zero => rfl
  | succ L ih =>
    rw [count_succ, count_succ]
    cases hp : p L <;> simp <;> omega

/-- A count that is not full leaves some `r < L` uncovered. -/
theorem exists_uncovered_of_count_lt {p : Nat → Bool} {L : Nat} (h : count p L < L) :
    ∃ r : Nat, r < L ∧ p r = false := by
  induction L with
  | zero => exact absurd h (Nat.not_lt_zero _)
  | succ L ih =>
    cases hp : p L with
    | false => exact ⟨L, Nat.lt_succ_self L, hp⟩
    | true =>
      rw [count_succ, hp] at h
      simp at h
      rcases ih h with ⟨r, hr, hpr⟩
      exact ⟨r, Nat.lt_succ_of_lt hr, hpr⟩

/-- A positive count has a witness. -/
theorem count_pos_imp_exists {p : Nat → Bool} {L : Nat} (h : 0 < count p L) :
    ∃ r : Nat, r < L ∧ p r = true := by
  induction L with
  | zero => exact absurd h (Nat.lt_irrefl 0)
  | succ L ih =>
    cases hp : p L with
    | true => exact ⟨L, Nat.lt_succ_self L, hp⟩
    | false =>
      rw [count_succ, hp] at h
      simp at h
      rcases ih h with ⟨r, hr, hpr⟩
      exact ⟨r, Nat.lt_succ_of_lt hr, hpr⟩

theorem count_false (L : Nat) : count (fun _ => false) L = 0 := by
  induction L with
  | zero => rfl
  | succ L ih =>
    rw [count_succ, ih]
    rfl

theorem count_true (L : Nat) : count (fun _ => true) L = L :=
  count_eq_of_all fun _ _ => rfl

theorem count_or_le (a b : Nat → Bool) (L : Nat) :
    count (fun r => a r || b r) L ≤ count a L + count b L := by
  induction L with
  | zero => exact Nat.le_refl 0
  | succ L ih =>
    rw [count_succ, count_succ, count_succ]
    cases ha : a L <;> cases hb : b L <;> simp <;> omega

#print axioms T_even
#print axioms T_odd
#print axioms T_of_even
#print axioms T_of_odd
#print axioms T_one
#print axioms T_two
#print axioms T_add_even
#print axioms iter_zero
#print axioms iter_succ
#print axioms iter_add
#print axioms iter_succ'
#print axioms iter_one_even
#print axioms iter_one_odd
#print axioms iter_one_eq
#print axioms iter_tail
#print axioms p_iter
#print axioms p_iter'
#print axioms p_agree_of_meet
#print axioms q_of_arrivals
#print axioms meet_of_same_parity
#print axioms never_meet_of_arrivals
#print axioms Meets.refl
#print axioms Meets.symm
#print axioms Meets.trans
#print axioms meets_iter
#print axioms meets_of_arrivals
#print axioms Meets.label
#print axioms paid_of_arrivals
#print axioms paid_of_sync
#print axioms paid_of_helper
#print axioms paid_iff_meets
#print axioms q_of_paid
#print axioms q_of_classPaid
#print axioms oddCount_zero
#print axioms oddCount_succ
#print axioms oddCount_succ'
#print axioms oddCount_le
#print axioms transport
#print axioms iter_add_pow
#print axioms count_zero
#print axioms count_succ
#print axioms count_le
#print axioms count_congr
#print axioms count_mono
#print axioms count_eq_of_all
#print axioms count_eq_imp_all
#print axioms count_eq_iff
#print axioms count_not_add
#print axioms exists_uncovered_of_count_lt
#print axioms count_pos_imp_exists
#print axioms count_false
#print axioms count_true
#print axioms count_or_le

end CollatzConjecture.Standalone
