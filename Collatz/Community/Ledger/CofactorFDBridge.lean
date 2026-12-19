import Mathlib.Tactic.Ring

set_option exponentiation.threshold 4096
set_option maxRecDepth 8192

/-!
Cofactor `F,D` bridge arithmetic core at `100 + 12k`
(part `lean-5c9f26b4fd3e`, triage classification `n-0b16f3c3b0`,
building on mingying `n-7c72ecb01d`).

After the given entrance, with `L = a + 2^99 * j`,
`a = 74109009642986748141522085892`, this file proves uniformly in `j`:

* `iter 99 L = c + 3^72 * j` (the `B.lower` form), where
  `c = 2634097090817243085614133272256239`;
* `iter 99 (3^62 * (L + 41) - 5) = 3 * (c + 3^72 * j) + 1`
  (the `F.upper` form `3x + 1` for `x = c + 3^72 * j`);
* `iter 99 (L - 50) = 12793640328357307892 + 3^42 * j`
  (the `B.upper` form).

It then formalizes the return/exit mechanism: the pair shape
`(x, 3x + 1)` is preserved by a 12-step return
`x = 1564 + 4096 * v ↦ 31 + 81 * v`, and an odd exit step sends
both `x` and `3x + 1` to `(3x + 1) / 2`.  Hence, for the recursively
defined `Good k x` (k returns followed by an odd exit),

  `iter (12 * k + 1) x = iter (12 * k + 1) (3 * x + 1)`,

i.e. in the note's clocks `B.lower` and `F.upper` meet at
`2265 + 12k` versus `2281 + 12k` (the 16-clock entrance offset plus
the common `99 + 12k + 1` steps proved here).

Explicit remaining inputs, not proved here: the entrance forms
themselves at actual buyers (clocks 2165/2181 and the `u`/`D`
contacts), markedness and old fees of the actual `D, F`, the
`Source.callback` hypotheses, and hence original-price `Q` /
`¬ Source` at the actual rank.  The abstract `q_of_chain` consumer
takes those contacts as explicit hypotheses.  This arithmetic core
alone pays no buyer and discharges neither callback.
-/

namespace CofactorFDBridge

def T (x : Nat) : Nat := if x % 2 = 0 then x / 2 else (3 * x + 1) / 2

def iter : Nat → Nat → Nat
  | 0, x => x
  | n + 1, x => iter n (T x)

def oddCount : Nat → Nat → Nat
  | 0, _ => 0
  | n + 1, x => (if x % 2 = 1 then 1 else 0) + oddCount n (T x)

theorem iter_succ' (k x : Nat) : iter (k + 1) x = T (iter k x) := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih => exact ih (T x)

theorem iter_add (m n x : Nat) : iter (m + n) x = iter n (iter m x) := by
  induction n with
  | zero => simp [iter]
  | succ n ih =>
      have e : m + (n + 1) = (m + n) + 1 := by omega
      rw [e, iter_succ', ih, iter_succ']

theorem oddCount_succ' (k x : Nat) :
    oddCount (k + 1) x
      = oddCount k x + (if iter k x % 2 = 1 then 1 else 0) := by
  induction k generalizing x with
  | zero =>
      by_cases h : x % 2 = 1 <;> simp [oddCount, iter, h]
  | succ k ih =>
      have h := ih (T x)
      show (if x % 2 = 1 then 1 else 0) + oddCount (k + 1) (T x)
          = ((if x % 2 = 1 then 1 else 0) + oddCount k (T x))
            + (if iter k (T x) % 2 = 1 then 1 else 0)
      rw [h]
      omega

theorem T_add_even (y t : Nat) :
    T (y + 2 * t) = T y + (if y % 2 = 1 then 3 * t else t) := by
  unfold T
  by_cases hy : y % 2 = 0
  · have h1 : (y + 2 * t) % 2 = 0 := by omega
    have h2 : ¬ y % 2 = 1 := by omega
    simp [h1, hy]
    omega
  · have h1 : ¬ (y + 2 * t) % 2 = 0 := by omega
    have h2 : y % 2 = 1 := by omega
    simp [h2]
    omega

/-- Exact dyadic transport of a high part through `k ≤ N` steps. -/
theorem transport (k N a u : Nat) (hk : k ≤ N) :
    iter k (a + 2 ^ N * u)
      = iter k a + 3 ^ oddCount k a * 2 ^ (N - k) * u := by
  induction k with
  | zero =>
      simp [iter, oddCount]
  | succ k ih =>
      have hkN : k < N := hk
      have ih' := ih (by omega)
      rw [iter_succ', iter_succ', ih', oddCount_succ']
      have hterm : 3 ^ oddCount k a * 2 ^ (N - k) * u
          = 2 * (3 ^ oddCount k a * 2 ^ (N - (k + 1)) * u) := by
        have hpow : 2 ^ (N - k) = 2 * 2 ^ (N - (k + 1)) := by
          have e : N - k = (N - (k + 1)) + 1 := by omega
          rw [e]
          exact (Nat.pow_succ 2 (N - (k + 1))).trans (Nat.mul_comm _ _)
        rw [hpow]
        simp [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
      rw [hterm, T_add_even]
      by_cases hy : iter k a % 2 = 1
      · have h3 : 3 ^ (oddCount k a + 1) * 2 ^ (N - (k + 1)) * u
            = 3 * (3 ^ oddCount k a * 2 ^ (N - (k + 1)) * u) := by
          rw [Nat.pow_succ]
          simp [Nat.mul_left_comm, Nat.mul_comm]
        simp [hy, h3]
      · have hy0 : ¬ iter k a % 2 = 1 := hy
        simp [hy0]

/-- Entrance constant `a` from `n-7c72ecb01d`. -/
def a0 : Nat := 74109009642986748141522085892

/-- Post-entrance `B.lower` intercept `c` from `n-7c72ecb01d`. -/
def c0 : Nat := 2634097090817243085614133272256239

/-- `B.lower` entrance form, uniformly in `j`:
    `iter 99 (a + 2^99 * j) = c + 3^72 * j`. -/
theorem entrance_lower (j : Nat) :
    iter 99 (a0 + 2 ^ 99 * j) = c0 + 3 ^ 72 * j := by
  have hbase : iter 99 a0 = c0 := by decide +kernel
  have hoc : oddCount 99 a0 = 72 := by decide +kernel
  rw [transport 99 99 a0 j (by norm_num), hbase, hoc]
  simp

/-- `F.upper` entrance form, uniformly in `j`: with
    `L = a + 2^99 * j` and `x = c + 3^72 * j`,
    `iter 99 (3^62 * (L + 41) - 5) = 3 * x + 1`. -/
theorem entrance_upper_F (j : Nat) :
    iter 99 (3 ^ 62 * (a0 + 2 ^ 99 * j + 41) - 5)
      = 3 * (c0 + 3 ^ 72 * j) + 1 := by
  have hbase : iter 99 (3 ^ 62 * (a0 + 41) - 5) = 3 * c0 + 1 := by
    decide +kernel
  have hoc : oddCount 99 (3 ^ 62 * (a0 + 41) - 5) = 11 := by
    decide +kernel
  have hform : 3 ^ 62 * (a0 + 2 ^ 99 * j + 41) - 5
      = (3 ^ 62 * (a0 + 41) - 5) + 2 ^ 99 * (3 ^ 62 * j) := by
    have hge : 5 ≤ 3 ^ 62 * (a0 + 41) := by decide +kernel
    have h1 : 3 ^ 62 * (a0 + 2 ^ 99 * j + 41)
        = 3 ^ 62 * (a0 + 41) + 2 ^ 99 * (3 ^ 62 * j) := by ring
    omega
  rw [hform, transport 99 99 _ _ (by norm_num), hbase, hoc]
  simp
  ring

/-- `B.upper` entrance form, uniformly in `j`:
    `iter 99 (a + 2^99 * j - 50)
      = 12793640328357307892 + 3^42 * j`. -/
theorem entrance_upper_B (j : Nat) :
    iter 99 (a0 + 2 ^ 99 * j - 50)
      = 12793640328357307892 + 3 ^ 42 * j := by
  have hbase : iter 99 (a0 - 50) = 12793640328357307892 := by
    decide +kernel
  have hoc : oddCount 99 (a0 - 50) = 42 := by decide +kernel
  have hform : a0 + 2 ^ 99 * j - 50 = (a0 - 50) + 2 ^ 99 * j := by
    have hge : 50 ≤ a0 := by decide +kernel
    omega
  rw [hform, transport 99 99 _ _ (by norm_num), hbase, hoc]
  simp

/-- One 12-step return on the lower arm, uniformly in `v`. -/
theorem return_lower (v : Nat) :
    iter 12 (1564 + 4096 * v) = 31 + 81 * v := by
  have hbase : iter 12 1564 = 31 := by decide +kernel
  have hoc : oddCount 12 1564 = 4 := by decide +kernel
  have hform : 1564 + 4096 * v = 1564 + 2 ^ 12 * v := by ring
  rw [hform, transport 12 12 _ _ (by norm_num), hbase, hoc]
  simp

/-- One 12-step return on the upper arm `3x + 1`, uniformly in `v`:
    `3 * (1564 + 4096 * v) + 1 = 4693 + 12288 * v` maps to
    `94 + 243 * v = 3 * (31 + 81 * v) + 1`, so the pair shape
    `(x, 3x + 1)` is preserved. -/
theorem return_upper (v : Nat) :
    iter 12 (3 * (1564 + 4096 * v) + 1) = 3 * (31 + 81 * v) + 1 := by
  have hbase : iter 12 4693 = 94 := by decide +kernel
  have hoc : oddCount 12 4693 = 4 := by decide +kernel
  have hform : 3 * (1564 + 4096 * v) + 1 = 4693 + 2 ^ 12 * (3 * v) := by
    ring
  rw [hform, transport 12 12 _ _ (by norm_num), hbase, hoc]
  simp
  ring

/-- Odd exit: one step sends both `x` and `3x + 1` to `(3x + 1) / 2`. -/
theorem exit_meet (x : Nat) (hx : x % 2 = 1) :
    T x = T (3 * x + 1) := by
  unfold T
  have h1 : ¬ x % 2 = 0 := by omega
  have h2 : (3 * x + 1) % 2 = 0 := by omega
  simp [h1, h2]

/-- `Good k x`: `x` admits `k` returns `1564 + 4096 * v ↦ 31 + 81 * v`
    followed by an odd exit. -/
def Good : Nat → Nat → Prop
  | 0, x => x % 2 = 1
  | k + 1, x => ∃ v : Nat, x = 1564 + 4096 * v ∧ Good k (31 + 81 * v)

/-- After `k` returns and the odd exit, the two arms meet:
    `iter (12 * k + 1) x = iter (12 * k + 1) (3 * x + 1)`. -/
theorem meet_of_good (k x : Nat) (h : Good k x) :
    iter (12 * k + 1) x = iter (12 * k + 1) (3 * x + 1) := by
  induction k generalizing x with
  | zero =>
      show iter 1 x = iter 1 (3 * x + 1)
      exact exit_meet x h
  | succ k ih =>
      obtain ⟨v, rfl, hv⟩ := h
      have e1 : 12 * (k + 1) + 1 = 12 + (12 * k + 1) := by ring
      have h1 : iter (12 * (k + 1) + 1) (1564 + 4096 * v)
          = iter (12 * k + 1) (31 + 81 * v) := by
        rw [e1, iter_add, return_lower v]
      have h2 : iter (12 * (k + 1) + 1) (3 * (1564 + 4096 * v) + 1)
          = iter (12 * k + 1) (3 * (31 + 81 * v) + 1) := by
        rw [e1, iter_add, return_upper v]
      rw [h1, h2]
      exact ih (31 + 81 * v) hv

/-- Entrance plus returns plus exit: for `x = c + 3^72 * j` with
    `Good k x`, the `B.lower` form `a + 2^99 * j` and the `F.upper`
    form `3^62 * (a + 2^99 * j + 41) - 5` meet after the common
    `99 + (12 * k + 1)` further steps (note clocks `2265 + 12k`
    versus `2281 + 12k`, the 16-clock entrance offset being part of
    the given entrance forms). -/
theorem entrance_meet (k j : Nat) (h : Good k (c0 + 3 ^ 72 * j)) :
    iter (99 + (12 * k + 1)) (a0 + 2 ^ 99 * j)
      = iter (99 + (12 * k + 1)) (3 ^ 62 * (a0 + 2 ^ 99 * j + 41) - 5) := by
  have h1 : iter (99 + (12 * k + 1)) (a0 + 2 ^ 99 * j)
      = iter (12 * k + 1) (c0 + 3 ^ 72 * j) := by
    rw [iter_add, entrance_lower j]
  have h2 : iter (99 + (12 * k + 1)) (3 ^ 62 * (a0 + 2 ^ 99 * j + 41) - 5)
      = iter (12 * k + 1) (3 * (c0 + 3 ^ 72 * j) + 1) := by
    rw [iter_add, entrance_upper_F j]
  rw [h1, h2]
  exact meet_of_good k (c0 + 3 ^ 72 * j) h

theorem iter_invariant (P : Nat → Prop)
    (hP : ∀ x : Nat, P x ↔ P (T x)) (k x : Nat) :
    P x ↔ P (iter k x) := by
  induction k generalizing x with
  | zero => exact Iff.rfl
  | succ k ih =>
      show P x ↔ P (iter k (T x))
      exact (hP x).trans (ih (T x))

/-- Abstract `Q` composition consumer: given `T`-invariant `P`, a
    contact `iter m B = iter m (9 * F - 1)` (the meeting proved
    above, at the actual entrance), a contact
    `iter n F = iter n u`, a contact `iter p (9 * D - 1) = iter p u`
    (the `u`/`D` links of the note, explicit hypotheses here), and
    the two helper comparisons `P F ↔ P (9 * F - 1)` /
    `P D ↔ P (9 * D - 1)` together with `P D ↔ P (9 * B - 1)`,
    conclude the original comparison `P B ↔ P (9 * B - 1)`. -/
theorem q_of_chain (P : Nat → Prop)
    (hP : ∀ x : Nat, P x ↔ P (T x))
    (B F D u m n p : Nat)
    (hBF : iter m B = iter m (9 * F - 1))
    (hFu : iter n F = iter n u)
    (hDu : iter p (9 * D - 1) = iter p u)
    (hF : P F ↔ P (9 * F - 1))
    (hD : P D ↔ P (9 * D - 1))
    (hDB : P D ↔ P (9 * B - 1)) :
    P B ↔ P (9 * B - 1) := by
  have e1 : P B ↔ P (9 * F - 1) := by
    have h1 := iter_invariant P hP m B
    have h2 := iter_invariant P hP m (9 * F - 1)
    rw [hBF] at h1
    exact h1.trans h2.symm
  have e2 : P F ↔ P u := by
    have h1 := iter_invariant P hP n F
    have h2 := iter_invariant P hP n u
    rw [hFu] at h1
    exact h1.trans h2.symm
  have e3 : P (9 * D - 1) ↔ P u := by
    have h1 := iter_invariant P hP p (9 * D - 1)
    have h2 := iter_invariant P hP p u
    rw [hDu] at h1
    exact h1.trans h2.symm
  exact e1.trans (hF.symm.trans (e2.trans (e3.symm.trans (hD.symm.trans hDB))))

#print axioms entrance_lower
#print axioms entrance_upper_F
#print axioms entrance_upper_B
#print axioms return_lower
#print axioms return_upper
#print axioms meet_of_good
#print axioms entrance_meet
#print axioms q_of_chain

end CofactorFDBridge
