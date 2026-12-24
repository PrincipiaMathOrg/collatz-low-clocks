import Mathlib

/-!
# B17 free-bit parity bijection + R_j formula

Source: delegate `lean-d89908bce628`, paper `n-48925979a1`
sec. 1-2. Accelerated Collatz step
`step n = n/2` if `n` even, `(3n+1)/2` if `n` odd.
For `a0(t) = Alpha + 2^19 * 3^e * t` (any `Alpha, e`;
the 230 mod 256 arms are `e = 7, 9`):

1. `parity_indep`: parities of `step^[j] (a0 t)` for
   `j < 19` are independent of `t`.
2. `parityWord_bijective`: `t mod 2^k` maps bijectively
   onto the parity word
   `(parity (step^[19] (a0 t)), ..., parity (step^[18+k] (a0 t)))`.
3. `R_eq`: with slope evolving by `*3/2` on odd steps and
   `*1/2` on even steps along a parity word `w`,
   `R = C * slope / (256 * Nw)` satisfies
   `R = R_0 * 3^(#odd in w) / 2^(length w)`.

Not proved: discharge/coverage of the 230 class,
survival decay, MarkedRows i=16, Collatz.
Mirror: `audit/verify_lean_f_b17_freebit.py` ALL PASS
(both arms, o_19 = 11, bijection k <= 8).
No axioms beyond the standard ones.
-/

namespace CollatzConjecture.B17FreeBit

/-- Accelerated Collatz step. -/
def step (n : ℕ) : ℕ := if n % 2 = 0 then n / 2 else (3 * n + 1) / 2

theorem step_add_two_mul_of_even {A m s : ℕ} (hA : A % 2 = 0) :
    step (A + 2 * m * s) = A / 2 + m * s := by
  have hpar : (A + 2 * m * s) % 2 = 0 := by
    rw [show A + 2 * m * s = A + 2 * (m * s) by ring,
      Nat.add_mul_mod_self_left, hA]
  unfold step
  rw [if_pos hpar]
  have h : A + 2 * m * s = A + 2 * (m * s) := by ring
  rw [h, Nat.add_mul_div_left _ _ (by norm_num : 0 < 2)]

theorem step_add_two_mul_of_odd {A m s : ℕ} (hA : A % 2 = 1) :
    step (A + 2 * m * s) = (3 * A + 1) / 2 + 3 * m * s := by
  have hpar : ¬ (A + 2 * m * s) % 2 = 0 := by
    rw [show A + 2 * m * s = A + 2 * (m * s) by ring,
      Nat.add_mul_mod_self_left, hA]
    norm_num
  unfold step
  rw [if_neg hpar]
  have h : 3 * (A + 2 * m * s) + 1 = (3 * A + 1) + 2 * (3 * m * s) := by ring
  rw [h, Nat.add_mul_div_left _ _ (by norm_num : 0 < 2)]

/-- Affine form of the first `j <= 19` iterates. -/
theorem affine_iter (Alpha e j : ℕ) (hj : j ≤ 19) :
    ∃ A o, ∀ t, step^[j] (Alpha + 2 ^ 19 * 3 ^ e * t)
      = A + 2 ^ (19 - j) * 3 ^ (e + o) * t := by
  induction j with
  | zero => exact ⟨Alpha, 0, fun t => by simp⟩
  | succ j ih =>
      have hj19 : j < 19 := by omega
      obtain ⟨A, o, hA⟩ := ih (by omega)
      have hcoeff : ∀ t, 2 ^ (19 - j) * 3 ^ (e + o) * t
          = 2 * (2 ^ (19 - (j + 1)) * 3 ^ (e + o)) * t := by
        intro t
        rw [show 19 - j = (19 - (j + 1)) + 1 by omega, pow_succ]
        ring
      by_cases hpar : A % 2 = 0
      · refine ⟨A / 2, o, fun t => ?_⟩
        rw [Function.iterate_succ_apply', hA t, hcoeff t,
          step_add_two_mul_of_even hpar]
      · have hpar1 : A % 2 = 1 := by omega
        refine ⟨(3 * A + 1) / 2, o + 1, fun t => ?_⟩
        rw [Function.iterate_succ_apply', hA t, hcoeff t,
          step_add_two_mul_of_odd hpar1]
        rw [show e + (o + 1) = (e + o) + 1 by ring, pow_succ]
        ring

/-- (1) Parities before step 19 are `t`-independent. -/
theorem parity_indep (Alpha e j t t' : ℕ) (hj : j < 19) :
    (step^[j] (Alpha + 2 ^ 19 * 3 ^ e * t)) % 2
      = (step^[j] (Alpha + 2 ^ 19 * 3 ^ e * t')) % 2 := by
  obtain ⟨A, o, hA⟩ := affine_iter Alpha e j (by omega)
  rw [hA t, hA t']
  have h1 : 2 ^ (19 - j) * 3 ^ (e + o) * t
      = 2 * (2 ^ (19 - j - 1) * 3 ^ (e + o) * t) := by
    conv_lhs => rw [show 19 - j = (19 - j - 1) + 1 by omega, pow_succ]
    ring
  have h2 : 2 ^ (19 - j) * 3 ^ (e + o) * t'
      = 2 * (2 ^ (19 - j - 1) * 3 ^ (e + o) * t') := by
    conv_lhs => rw [show 19 - j = (19 - j - 1) + 1 by omega, pow_succ]
    ring
  rw [h1, h2]
  omega

/-- Affine form at step `19 + i` with the first `i` bits
of `t` fixed to `u`: the remaining variable `s` enters
with odd coefficient `3^(e+o)`. -/
theorem affine_free (Alpha e : ℕ) :
    ∀ i u, ∃ A o, ∀ s,
      step^[19 + i] (Alpha + 2 ^ 19 * 3 ^ e * (u + 2 ^ i * s))
        = A + 3 ^ (e + o) * s := by
  intro i
  induction i with
  | zero =>
      intro u
      obtain ⟨A, o, hA⟩ :=
        affine_iter (Alpha + 2 ^ 19 * 3 ^ e * u) e 19 (by norm_num)
      refine ⟨A, o, fun s => ?_⟩
      have harg : Alpha + 2 ^ 19 * 3 ^ e * (u + 2 ^ 0 * s)
          = (Alpha + 2 ^ 19 * 3 ^ e * u) + 2 ^ 19 * 3 ^ e * s := by
        ring
      rw [harg]
      have := hA s
      simpa using this
  | succ i ih =>
      intro u
      obtain ⟨A, o, hA⟩ := ih u
      have hstep : ∀ s, step^[19 + (i + 1)]
            (Alpha + 2 ^ 19 * 3 ^ e * (u + 2 ^ (i + 1) * s))
          = step (A + 2 * 3 ^ (e + o) * s) := by
        intro s
        have harg : u + 2 ^ (i + 1) * s = u + 2 ^ i * (2 * s) := by
          rw [pow_succ]
          ring
        have hiter : step^[19 + (i + 1)]
              (Alpha + 2 ^ 19 * 3 ^ e * (u + 2 ^ (i + 1) * s))
            = step (step^[19 + i]
                (Alpha + 2 ^ 19 * 3 ^ e * (u + 2 ^ (i + 1) * s))) := by
          rw [show 19 + (i + 1) = (19 + i) + 1 by ring,
            Function.iterate_succ_apply']
        rw [hiter, harg, hA (2 * s)]
        congr 1
        ring
      by_cases hpar : A % 2 = 0
      · exact ⟨A / 2, o, fun s => by
          rw [hstep s, step_add_two_mul_of_even hpar]⟩
      · have hpar1 : A % 2 = 1 := by omega
        refine ⟨(3 * A + 1) / 2, o + 1, fun s => ?_⟩
        rw [hstep s, step_add_two_mul_of_odd hpar1,
          show e + (o + 1) = (e + o) + 1 by ring, pow_succ]
        ring

/-- The free parity word of length `k`. -/
def parityWord (Alpha e k : ℕ) (t : Fin (2 ^ k)) : Fin k → Fin 2 :=
  fun i => ⟨(step^[19 + i.val]
    (Alpha + 2 ^ 19 * 3 ^ e * t.val)) % 2,
    Nat.mod_lt _ (by norm_num)⟩

/-- (2) The free-bit parity word is a bijection. -/
theorem parityWord_bijective (Alpha e k : ℕ) :
    Function.Bijective (parityWord Alpha e k) := by
  refine Function.Injective.bijective_of_nat_card_le ?_ ?_
  · intro t t' h
    apply Fin.ext
    have hmod : ∀ i, i ≤ k → t.val % 2 ^ i = t'.val % 2 ^ i := by
      intro i
      induction i with
      | zero => intro _; rw [pow_zero, Nat.mod_one, Nat.mod_one]
      | succ i ih =>
          intro hi
          have hik : i < k := by omega
          have hprev := ih (by omega)
          obtain ⟨A, o, hA⟩ := affine_free Alpha e i (t.val % 2 ^ i)
          have ht : t.val = t.val % 2 ^ i + 2 ^ i * (t.val / 2 ^ i) :=
            (Nat.mod_add_div t.val (2 ^ i)).symm
          have ht' : t'.val = t.val % 2 ^ i + 2 ^ i * (t'.val / 2 ^ i) := by
            conv_lhs => rw [← Nat.mod_add_div t'.val (2 ^ i), ← hprev]
          have hpar := congrFun h ⟨i, hik⟩
          simp only [parityWord, Fin.mk.injEq] at hpar
          rw [ht] at hpar
          rw [ht'] at hpar
          rw [hA (t.val / 2 ^ i), hA (t'.val / 2 ^ i)] at hpar
          have hodd : 3 ^ (e + o) % 2 = 1 := by
            have hodd' : Odd (3 ^ (e + o)) := Odd.pow (by norm_num)
            obtain ⟨q, hq⟩ := hodd'
            omega
          have hbit : (t.val / 2 ^ i) % 2 = (t'.val / 2 ^ i) % 2 := by
            have e1 : (A + 3 ^ (e + o) * (t.val / 2 ^ i)) % 2
                = (A + t.val / 2 ^ i) % 2 := by
              rw [Nat.add_mod, Nat.mul_mod, hodd]
              simp [Nat.add_mod]
            have e2 : (A + 3 ^ (e + o) * (t'.val / 2 ^ i)) % 2
                = (A + t'.val / 2 ^ i) % 2 := by
              rw [Nat.add_mod, Nat.mul_mod, hodd]
              simp [Nat.add_mod]
            rw [e1, e2] at hpar
            omega
          have hd : 0 < 2 ^ i := by positivity
          have hdecomp : ∀ x : ℕ, x % 2 ^ (i + 1)
              = x % 2 ^ i + 2 ^ i * ((x / 2 ^ i) % 2) := by
            intro x
            obtain ⟨q, hq⟩ : ∃ q, x / 2 ^ i = 2 * q + (x / 2 ^ i) % 2 :=
              ⟨(x / 2 ^ i) / 2, by rw [Nat.div_add_mod]⟩
            have hx : x = (x % 2 ^ i + 2 ^ i * ((x / 2 ^ i) % 2))
                + 2 ^ (i + 1) * q := by
              rw [pow_succ]
              linear_combination -(Nat.mod_add_div x (2 ^ i)) + (2 ^ i) * hq
            conv_lhs => rw [hx, Nat.add_mul_mod_self_left]
            apply Nat.mod_eq_of_lt
            have h1 : x % 2 ^ i < 2 ^ i := Nat.mod_lt _ hd
            have h2 : (x / 2 ^ i) % 2 < 2 := Nat.mod_lt _ (by norm_num)
            rw [pow_succ]
            have hb : (x / 2 ^ i) % 2 = 0
                ∨ (x / 2 ^ i) % 2 = 1 := by omega
            rcases hb with hb | hb <;> rw [hb] <;> omega
          rw [hdecomp t.val, hdecomp t'.val, hprev, hbit]
    have hk := hmod k (le_refl k)
    rwa [Nat.mod_eq_of_lt t.isLt, Nat.mod_eq_of_lt t'.isLt] at hk
  · simp [Nat.card_eq_fintype_card]

/-- Slope after a parity word: `*3/2` on odd steps,
`*1/2` on even steps. -/
def slopeSeq (s0 : ℚ) : List Bool → ℚ
  | [] => s0
  | true :: rest => slopeSeq (s0 * 3 / 2) rest
  | false :: rest => slopeSeq (s0 / 2) rest

theorem slopeSeq_eq (s0 : ℚ) (w : List Bool) :
    slopeSeq s0 w = s0 * 3 ^ (w.count true) / 2 ^ w.length := by
  induction w generalizing s0 with
  | nil => simp [slopeSeq]
  | cons b rest ih =>
      cases b with
      | true =>
          have hc : (true :: rest).count true = rest.count true + 1 :=
            List.count_cons_self
          rw [show slopeSeq s0 (true :: rest) = slopeSeq (s0 * 3 / 2) rest
              from rfl, ih, hc]
          simp only [List.length_cons]
          rw [pow_succ, pow_succ]
          ring
      | false =>
          have hc : (false :: rest).count true = rest.count true :=
            List.count_cons_of_ne (by decide)
          rw [show slopeSeq s0 (false :: rest) = slopeSeq (s0 / 2) rest
              from rfl, ih, hc]
          simp only [List.length_cons]
          rw [pow_succ]
          ring

/-- (3) `R_j = R_0 * 3^(o_j) / 2^j`. -/
theorem R_eq (C Nw s0 : ℚ) (w : List Bool) :
    C * slopeSeq s0 w / (256 * Nw)
      = (C * s0 / (256 * Nw)) * 3 ^ (w.count true) / 2 ^ w.length := by
  rw [slopeSeq_eq]
  ring

/-- Arm 1 instance (`e = 7`). -/
theorem parityWord_bijective_arm1 (k : ℕ) :
    Function.Bijective (parityWord 1031606578 7 k) :=
  parityWord_bijective _ _ _

/-- Arm 2 instance (`e = 9`). -/
theorem parityWord_bijective_arm2 (k : ℕ) :
    Function.Bijective (parityWord 9284459201 9 k) :=
  parityWord_bijective _ _ _

end CollatzConjecture.B17FreeBit
