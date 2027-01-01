import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

set_option exponentiation.threshold 4096
set_option maxRecDepth 8192

/-!
Class1 Floor127 caller / Called-helper arithmetic core
(part `lean-db078cab0967`, triage classification `n-0b16f3c3b0`,
building on kelvinleung `n-b123434f14` and tcejvan19's part goal).

For `v : Nat`, `u = 62082 + 1594323 * v`,
`X = 2^1110 * (1 + 81 * u)`, caller `C = 33 * 2^22 * X - 361024718`
and helper `e = (4194304 * C + 3361436392934) / 14348907`, this file
proves the exact arithmetic core uniformly in `v`:

* affine forms `C v = C0 + 4261625379 * 2^1132 * v` and
  `e v = e0 + 297 * 2^1154 * v`, with the divisibility identity
  `14348907 * e v = 4194304 * C v + 3361436392934`;
* `0 < e v`, `e v < C v`, `e v % 9 = 1`, `e v % 2304 = 2098`;
* Called gate form `e v = 24366898 + 18874368 * t` for some `t`
  (the `book729_212[0]` form named in the part goal);
* parent form `C v = 82 + 288 * h` with `h % 32768 = 13471`
  (nonspecial companion-five index);
* both contacts for the shortcut step `T`:
  `iter 60 (e v) = iter 38 (C v)` and
  `iter 101 (9 * e v - 1) = iter 79 (9 * C v - 1)`;
* hence `Q`-equivalence `P (C v) ↔ P (9 * C v - 1)` iff
  `P (e v) ↔ P (9 * e v - 1)` for every `T`-invariant `P`.

Explicit remaining inputs, not proved here: `¬ Raised (e v)`,
`Live (e v)`, Floor `LowDonors (e v)` via the Called definition
(including its Foot caller-form witness), `price (e v) = 1`,
Floor127 `price (C v) = 1`, the weight comparison, and hence
`Row314CommonRank.Paid` at the actual rank.  This arithmetic core
alone pays no buyer and discharges neither callback.
-/

namespace Row314Floor127Class1CalledHelper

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

/-- Caller at `v = 0`: `33 * 2^22 * (2^1110 * (1 + 81 * 62082)) - 361024718`. -/
def C0 : Nat := 33 * 2 ^ 22 * (2 ^ 1110 * (1 + 81 * 62082)) - 361024718

/-- Helper at `v = 0`, as the exact quotient in the part goal. -/
def e0 : Nat := (4194304 * C0 + 3361436392934) / 14348907

/-- Caller affine form. -/
def caller (v : Nat) : Nat := C0 + 4261625379 * 2 ^ 1132 * v

/-- Helper affine form. -/
def helper (v : Nat) : Nat := e0 + 297 * 2 ^ 1154 * v

theorem caller_eq_original (v : Nat) :
    caller v
      = 33 * 2 ^ 22 * (2 ^ 1110 * (1 + 81 * (62082 + 1594323 * v)))
        - 361024718 := by
  have hC0 : 361024718 ≤ 33 * 2 ^ 22 * (2 ^ 1110 * (1 + 81 * 62082)) := by
    decide +kernel
  unfold caller C0
  have hslope : 4261625379 * 2 ^ 1132 * v
      = 33 * 2 ^ 22 * (2 ^ 1110 * (81 * (1594323 * v))) := by
    ring
  rw [hslope]
  omega

theorem helper_mul_eq (v : Nat) :
    14348907 * helper v = 4194304 * caller v + 3361436392934 := by
  have hbase : 14348907 * e0 = 4194304 * C0 + 3361436392934 := by
    decide +kernel
  unfold helper caller
  have hslope : 14348907 * (297 * 2 ^ 1154 * v)
      = 4194304 * (4261625379 * 2 ^ 1132 * v) := by
    ring
  omega

theorem helper_eq_quotient (v : Nat) :
    helper v = (4194304 * caller v + 3361436392934) / 14348907 := by
  rw [← helper_mul_eq v]
  exact (Nat.mul_div_cancel_left (helper v) (by norm_num)).symm

theorem helper_pos (v : Nat) : 0 < helper v := by
  have h : 0 < e0 := by decide +kernel
  unfold helper
  omega

theorem helper_lt_caller (v : Nat) : helper v < caller v := by
  have hbase : e0 < C0 := by decide +kernel
  have h1 : helper v = e0 + 1245708288 * (2 ^ 1132 * v) := by
    unfold helper
    ring
  have h2 : caller v = C0 + 4261625379 * (2 ^ 1132 * v) := by
    unfold caller
    ring
  rw [h1, h2]
  omega

theorem helper_mod_nine (v : Nat) : helper v % 9 = 1 := by
  have hbase : e0 % 9 = 1 := by decide +kernel
  have h1 : helper v = e0 + 9 * (33 * 2 ^ 1154 * v) := by
    unfold helper
    ring
  omega

theorem helper_mod_2304 (v : Nat) : helper v % 2304 = 2098 := by
  have hbase : e0 % 2304 = 2098 := by decide +kernel
  have h1 : helper v = e0 + 2304 * (33 * 2 ^ 1146 * v) := by
    unfold helper
    ring
  omega

/-- Called gate form `book729_212[0]`: `(24366898, 18874368)`. -/
theorem helper_gate_form (v : Nat) :
    ∃ t : Nat, helper v = 24366898 + 18874368 * t := by
  have hbase : e0 % 18874368 = 24366898 % 18874368 := by decide +kernel
  have hge : 24366898 ≤ e0 := by decide +kernel
  refine ⟨(e0 - 24366898) / 18874368 + 33 * 2 ^ 1133 * v, ?_⟩
  have hdiv : 18874368 * ((e0 - 24366898) / 18874368) = e0 - 24366898 := by
    apply Nat.mul_div_cancel'
    omega
  have hslope : 18874368 * (33 * 2 ^ 1133 * v) = 297 * 2 ^ 1154 * v := by
    ring
  unfold helper
  omega

/-- Parent form with nonspecial index `h % 32768 = 13471`. -/
theorem caller_parent_form (v : Nat) :
    ∃ h : Nat, caller v = 82 + 288 * h ∧ h % 32768 = 13471 := by
  have hbase : C0 = 82 + 288 * ((C0 - 82) / 288) := by decide +kernel
  have hmod : ((C0 - 82) / 288) % 32768 = 13471 := by decide +kernel
  refine ⟨(C0 - 82) / 288 + 473513931 * 2 ^ 1127 * v, ?_, ?_⟩
  · have hslope : 288 * (473513931 * 2 ^ 1127 * v)
        = 4261625379 * 2 ^ 1132 * v := by
      ring
    unfold caller
    omega
  · have h1 : (C0 - 82) / 288 + 473513931 * 2 ^ 1127 * v
        = (C0 - 82) / 288 + 32768 * (473513931 * 2 ^ 1112 * v) := by
      ring
    omega

theorem contact_lower (v : Nat) :
    iter 60 (helper v) = iter 38 (caller v) := by
  have hbase : iter 60 e0 = iter 38 C0 := by decide +kernel
  have hoc_e : oddCount 60 e0 = 26 := by decide +kernel
  have hoc_C : oddCount 38 C0 = 11 := by decide +kernel
  have he : helper v = e0 + 2 ^ 1154 * (297 * v) := by
    unfold helper
    ring
  have hC : caller v = C0 + 2 ^ 1132 * (4261625379 * v) := by
    unfold caller
    ring
  rw [he, hC, transport 60 1154 e0 (297 * v) (by norm_num),
    transport 38 1132 C0 (4261625379 * v) (by norm_num),
    hoc_e, hoc_C, hbase]
  have hslope : 3 ^ 26 * 2 ^ (1154 - 60) * (297 * v)
      = 3 ^ 11 * 2 ^ (1132 - 38) * (4261625379 * v) := by
    ring
  omega

theorem contact_upper (v : Nat) :
    iter 101 (9 * helper v - 1) = iter 79 (9 * caller v - 1) := by
  have hbase : iter 101 (9 * e0 - 1) = iter 79 (9 * C0 - 1) := by
    decide +kernel
  have hoc_e : oddCount 101 (9 * e0 - 1) = 50 := by decide +kernel
  have hoc_C : oddCount 79 (9 * C0 - 1) = 35 := by decide +kernel
  have he : 9 * helper v - 1 = (9 * e0 - 1) + 2 ^ 1154 * (2673 * v) := by
    have hpos : 0 < e0 := by decide +kernel
    unfold helper
    have h1 : 9 * (e0 + 297 * 2 ^ 1154 * v) - 1
        = (9 * e0 - 1) + 2673 * 2 ^ 1154 * v := by
      have h2 : 2673 * 2 ^ 1154 * v = 9 * (297 * 2 ^ 1154 * v) := by ring
      omega
    rw [h1]
    ring
  have hC : 9 * caller v - 1
      = (9 * C0 - 1) + 2 ^ 1132 * (38354628411 * v) := by
    have hpos : 0 < C0 := by decide +kernel
    unfold caller
    have h1 : 9 * (C0 + 4261625379 * 2 ^ 1132 * v) - 1
        = (9 * C0 - 1) + 38354628411 * 2 ^ 1132 * v := by
      have h2 : 38354628411 * 2 ^ 1132 * v
          = 9 * (4261625379 * 2 ^ 1132 * v) := by ring
      omega
    rw [h1]
    ring
  rw [he, hC, transport 101 1154 (9 * e0 - 1) (2673 * v) (by norm_num),
    transport 79 1132 (9 * C0 - 1) (38354628411 * v) (by norm_num),
    hoc_e, hoc_C, hbase]
  have hslope : 3 ^ 50 * 2 ^ (1154 - 101) * (2673 * v)
      = 3 ^ 35 * 2 ^ (1132 - 79) * (38354628411 * v) := by
    ring
  omega

theorem iter_invariant (P : Nat → Prop)
    (hP : ∀ x : Nat, P x ↔ P (T x)) (k x : Nat) :
    P x ↔ P (iter k x) := by
  induction k generalizing x with
  | zero => exact Iff.rfl
  | succ k ih =>
      show P x ↔ P (iter k (T x))
      exact (hP x).trans (ih (T x))

/-- `Q`-equivalence consumer: paying the helper comparison is
    exactly paying the caller comparison, for `T`-invariant `P`. -/
theorem q_equiv (P : Nat → Prop)
    (hP : ∀ x : Nat, P x ↔ P (T x)) (v : Nat) :
    (P (caller v) ↔ P (9 * caller v - 1))
      ↔ (P (helper v) ↔ P (9 * helper v - 1)) := by
  have hlow : P (helper v) ↔ P (caller v) := by
    have h1 := iter_invariant P hP 60 (helper v)
    have h2 := iter_invariant P hP 38 (caller v)
    rw [contact_lower v] at h1
    exact h1.trans h2.symm
  have hup : P (9 * helper v - 1) ↔ P (9 * caller v - 1) := by
    have h1 := iter_invariant P hP 101 (9 * helper v - 1)
    have h2 := iter_invariant P hP 79 (9 * caller v - 1)
    rw [contact_upper v] at h1
    exact h1.trans h2.symm
  rw [hlow, hup]

#print axioms caller_eq_original
#print axioms helper_mul_eq
#print axioms helper_eq_quotient
#print axioms helper_lt_caller
#print axioms helper_mod_2304
#print axioms helper_gate_form
#print axioms caller_parent_form
#print axioms contact_lower
#print axioms contact_upper
#print axioms q_equiv

end Row314Floor127Class1CalledHelper
