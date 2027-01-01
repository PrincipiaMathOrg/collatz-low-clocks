import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Field.ZMod

/-!
# Drop-(P)(D) tau=1 solvability ingredients

Abstract formalization of jackrichardson's note `n-a7908ea7f2`
(verification/formalization of his argument, not a new mechanism),
building on the licence setup of `n-4b343ed185` / `n-bd6e9a97cb`.

A licence word `w` (true = odd step, false = even step) acts on the
starting point `x₀ = 9c - 1` by `x ↦ (3x+1)/2` / `x ↦ x/2`, giving
`alpha w x₀`; the landing equation is
`3^r (alpha + beta * n + 1) = 2^r (2^e * R(h) + 1)` with
`beta = 9 * S * 3^o / 2^L`, `o` the odd count, `L` the word length.

Proved here, abstractly:
* `alpha_eq` / `alpha_sub`: `alpha w x = (3^o * x + K w) / 2^L`, so
  changing `c` moves the cleared numerator by a multiple of `9 * 3^o`;
  for `o ≥ 2` the cleared alpha is `c`-independent mod 81.
* `necessary_of_o_ge_two`: for `o ≥ 2` an upper-arm licence
  (`R(h) = 737 + 2592h`) forces the necessary congruence
  `3^r (A(1) + 2^L) ≡ 2^L 2^r (2^e * 737 + 1)` in `ZMod 81`, for any
  `r`, `e`, `S`, `n`, `h` (the beta and `h` terms vanish mod 81).
* `types_unsolvable` / `no_upper_of_mem_types`: the 10 priced tau=1
  `o < 2` types satisfying (E) (listed in `types`, each checked priced
  and (E) in `types_priced`) are unsolvable mod 81 for every `c` and
  every cleared beta term divisible by `3^(r+2+o)` (the union over
  `q = v₃(S) ≥ 0` of multiples of `3^(r+2+q+o)`); hence no upper-arm
  licence of those types exists at all.
* `lower_unsolvable`: lower arm (`R(h) = 82 + 288h`), `r ≥ 1`, `e`
  even: the landing equation is unsolvable mod 3.
* `crossed_bound`: the DP sums of `n-a7908ea7f2`, taken as explicit
  numeric hypotheses, give the crossed bound `< 0.89`.

Explicit remaining links (not proved here): completeness of the
10-type list as *all* priced tau=1 `o < 2` (E) types (exact-verified
in `verify.py`, not in Lean), the DP sums `S_solv` themselves and the
per-word density bounds turning solvability into a density cap,
identification of `alpha`/`beta` with an actual licence family with
transfer (T'), concentration (C'), and composition toward
`Remaining` / either row-314 callback.  Neither callback is
discharged; Collatz is not proved.

Connection to Collatz: this kernel-checks the solvability ingredients
capping drop-(P)(D) licences at tau=1 in jackrichardson's argument,
which supports the row-314 callback route
(`Row314Ray40ThreeGates.open_steps_iff` at
`Row314ResidualBuyerRank.rank`, toward `noDivergentOrbit` and
`noNontrivialCycle`) only through the unproved links above.
-/

namespace TauOneSolvability

/-- Odd-step count of a licence word. -/
def oddCount : List Bool → ℕ
  | [] => 0
  | true :: w => oddCount w + 1
  | false :: w => oddCount w

/-- Cleared constant: `alpha w x = (3^o * x + K w) / 2^L`. -/
def K : List Bool → ℤ
  | [] => 0
  | true :: w => 3 ^ oddCount w + 2 * K w
  | false :: w => 2 * K w

/-- Word action on a starting point: odd step `(3x+1)/2`, even `x/2`. -/
def alpha : List Bool → ℚ → ℚ
  | [], x => x
  | true :: w, x => alpha w ((3 * x + 1) / 2)
  | false :: w, x => alpha w (x / 2)

/-- Cleared alpha numerator at donor class `c`: `2^L * alpha w (9c-1)`. -/
def A (w : List Bool) (c : ℤ) : ℤ :=
  3 ^ oddCount w * (9 * c - 1) + K w

theorem alpha_eq (w : List Bool) (x : ℚ) :
    alpha w x = (3 ^ oddCount w * x + K w) / 2 ^ w.length := by
  induction w generalizing x with
  | nil => simp [alpha, oddCount, K]
  | cons a w ih =>
    cases a <;> simp only [alpha, oddCount, K, List.length_cons] <;>
      rw [ih] <;> push_cast <;> field_simp <;> ring

/-- Changing the starting point moves alpha by `3^o (x - y) / 2^L`;
in particular changing `c` moves the cleared numerator by a multiple
of `9 * 3^o`, hence not at all mod 81 when `o ≥ 2`. -/
theorem alpha_sub (w : List Bool) (x y : ℚ) :
    alpha w x - alpha w y
      = 3 ^ oddCount w * (x - y) / 2 ^ w.length := by
  rw [alpha_eq, alpha_eq]
  field_simp
  ring

theorem A_sub (w : List Bool) (c : ℤ) :
    A w c - A w 1 = 9 * 3 ^ oddCount w * (c - 1) := by
  simp [A]
  ring

/-- The landing equation, cleared of denominators.  `R + D * h` is the
landing progression (`737 + 2592h` upper, `82 + 288h` lower). -/
theorem cleared_eq {w : List Bool} {c S n h R D : ℤ} {r e : ℕ}
    (heq : (3 : ℚ) ^ r
        * (alpha w (9 * c - 1)
            + (9 * S * 3 ^ oddCount w / 2 ^ w.length) * n + 1)
      = 2 ^ r * (2 ^ e * (R + D * h) + 1)) :
    3 ^ r * (A w c + 2 ^ w.length) + 9 * 3 ^ (r + oddCount w) * S * n
      = 2 ^ w.length * 2 ^ r * (2 ^ e * (R + D * h) + 1) := by
  have hq : ((3 ^ r * (A w c + 2 ^ w.length)
        + 9 * 3 ^ (r + oddCount w) * S * n : ℤ) : ℚ)
      = ((2 ^ w.length * 2 ^ r * (2 ^ e * (R + D * h) + 1) : ℤ) : ℚ) := by
    rw [alpha_eq] at heq
    push_cast
    simp only [A]
    push_cast
    field_simp at heq ⊢
    rw [pow_add]
    linear_combination heq
  exact_mod_cast hq

/-- Cast to `ZMod 81` only sees the residue: differing by a multiple
of 81 is invisible. -/
theorem zmod81_eq_of_dvd {a b : ℤ} (h : ∃ k : ℤ, a = b + 81 * k) :
    (a : ZMod 81) = (b : ZMod 81) := by
  obtain ⟨k, rfl⟩ := h
  push_cast
  simp [show (81 : ZMod 81) = 0 by decide]

/-- (i) Upper arm, `o ≥ 2`: alpha mod 81 is `c`-independent and any
licence forces the necessary congruence mod 81, for any `r`, `e`,
`S` (any `q = v₃(S)`), `n`, `h`.  `A w 1` is the representative
`x₀ = 8`. -/
theorem necessary_of_o_ge_two {w : List Bool} {c S n h : ℤ} {r e : ℕ}
    (ho : 2 ≤ oddCount w)
    (heq : (3 : ℚ) ^ r
        * (alpha w (9 * c - 1)
            + (9 * S * 3 ^ oddCount w / 2 ^ w.length) * n + 1)
      = 2 ^ r * (2 ^ e * (737 + 2592 * h) + 1)) :
    ((3 ^ r * (A w 1 + 2 ^ w.length) : ℤ) : ZMod 81)
      = ((2 ^ w.length * 2 ^ r * (2 ^ e * 737 + 1) : ℤ) : ZMod 81) := by
  have hcleared := cleared_eq heq
  have hcast := congrArg (fun z : ℤ => (z : ZMod 81)) hcleared
  have hpow : (3 : ℤ) ^ oddCount w = 9 * 3 ^ (oddCount w - 2) := by
    conv_lhs => rw [← Nat.sub_add_cancel ho]
    rw [pow_add]
    ring
  have hL : ((3 ^ r * (A w c + 2 ^ w.length)
        + 9 * 3 ^ (r + oddCount w) * S * n : ℤ) : ZMod 81)
      = ((3 ^ r * (A w 1 + 2 ^ w.length) : ℤ) : ZMod 81) := by
    apply zmod81_eq_of_dvd
    refine ⟨3 ^ r * 3 ^ (oddCount w - 2) * (c - 1)
      + 3 ^ (r + oddCount w - 2) * S * n, ?_⟩
    have hA : A w c = A w 1 + 81 * (3 ^ (oddCount w - 2) * (c - 1)) := by
      have := A_sub w c
      rw [hpow] at this
      linarith [this]
    have hbeta : (9 : ℤ) * 3 ^ (r + oddCount w) = 81 * 3 ^ (r + oddCount w - 2) := by
      have : r + oddCount w = (r + oddCount w - 2) + 2 := by omega
      conv_lhs => rw [this]
      rw [pow_add]
      ring
    rw [hA]
    linear_combination S * n * hbeta
  have hR : ((2 ^ w.length * 2 ^ r * (2 ^ e * ((737 : ℕ) + (2592 : ℕ) * h) + 1) : ℤ)
        : ZMod 81)
      = ((2 ^ w.length * 2 ^ r * (2 ^ e * 737 + 1) : ℤ) : ZMod 81) := by
    apply zmod81_eq_of_dvd
    exact ⟨2 ^ w.length * 2 ^ r * 2 ^ e * 32 * h, by ring⟩
  rw [hL, hR] at hcast
  exact hcast

/-- (E) e-congruences for `r ≤ 3` (`n-4b343ed185`). -/
@[reducible] def Econd (r e : ℕ) : Prop :=
  r = 0 ∨ (r = 1 ∧ Even e) ∨ (r = 2 ∧ 6 ∣ e) ∨ (r = 3 ∧ e % 18 = 6)

/-- Priced at tau=1: `2^(L+r+e) < 3^(r+o)`. -/
@[reducible] def Priced (t : List Bool × ℕ × ℕ) : Prop :=
  2 ^ (t.1.length + t.2.1 + t.2.2) < 3 ^ (t.2.1 + oddCount t.1)

/-- The 10 priced tau=1, `o < 2`, (E) types of `n-a7908ea7f2`
(word, r, e); all have `e = 0`.  Completeness of this list is
exact-verified in `verify.py`, not proved in Lean. -/
def types : List (List Bool × ℕ × ℕ) :=
  [([], 1, 0), ([], 2, 0), ([false], 2, 0),
   ([true], 0, 0), ([true], 1, 0), ([true], 2, 0),
   ([false, true], 1, 0), ([false, true], 2, 0),
   ([true, false], 1, 0), ([true, false], 2, 0)]

theorem types_priced :
    ∀ t ∈ types, oddCount t.1 < 2 ∧ t.2.1 ≤ 3 ∧ Priced t ∧ Econd t.2.1 t.2.2 := by
  intro t ht
  simp only [types, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    refine ⟨by decide, by decide, by decide, by decide⟩

theorem types_e_zero : ∀ t ∈ types, t.2.2 = 0 := by
  decide

/-- (ii) Finite check: each of the 10 types is unsolvable mod 81 for
every `c` and every cleared beta term `T` divisible by
`3^(r+2+o)` — the union over `q ≥ 0` of the ranges
`3^(r+2+q+o) ∣ T`. -/
theorem types_unsolvable :
    ∀ t ∈ types, ∀ c T : ℤ,
      3 ^ (t.2.1 + 2 + oddCount t.1) ∣ T →
      ¬ ((3 ^ t.2.1 * (A t.1 c + 2 ^ t.1.length) + T : ℤ) : ZMod 81)
        = ((2 ^ t.1.length * 2 ^ t.2.1 * 738 : ℤ) : ZMod 81) := by
  intro t ht c T hT hEq
  rw [ZMod.intCast_eq_intCast_iff, Int.modEq_iff_dvd] at hEq
  obtain ⟨k, hk⟩ := hEq
  obtain ⟨m, hm⟩ := hT
  simp only [types, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [A, K, oddCount] at hk hm <;> omega

/-- Hence no upper-arm licence of any of the 10 types exists, for any
`c`, `S`, `n`, `h`. -/
theorem no_upper_of_mem_types {t : List Bool × ℕ × ℕ} (ht : t ∈ types)
    {c S n h : ℤ}
    (heq : (3 : ℚ) ^ t.2.1
        * (alpha t.1 (9 * c - 1)
            + (9 * S * 3 ^ oddCount t.1 / 2 ^ t.1.length) * n + 1)
      = 2 ^ t.2.1 * (2 ^ t.2.2 * (737 + 2592 * h) + 1)) : False := by
  have he0 : t.2.2 = 0 := types_e_zero t ht
  rw [he0] at heq
  have hcleared := cleared_eq heq
  have hcast := congrArg (fun z : ℤ => (z : ZMod 81)) hcleared
  have hR : ((2 ^ t.1.length * 2 ^ t.2.1 * (2 ^ 0 * ((737 : ℕ) + (2592 : ℕ) * h) + 1) : ℤ)
        : ZMod 81)
      = ((2 ^ t.1.length * 2 ^ t.2.1 * 738 : ℤ) : ZMod 81) := by
    apply zmod81_eq_of_dvd
    exact ⟨2 ^ t.1.length * 2 ^ t.2.1 * 32 * h, by ring⟩
  rw [hR] at hcast
  exact types_unsolvable t ht c (9 * 3 ^ (t.2.1 + oddCount t.1) * S * n)
    ⟨S * n, by ring⟩ hcast

/-- (iii) Lower arm, `r ≥ 1`, `e` even: unsolvable mod 3. -/
theorem lower_unsolvable {w : List Bool} {c S n h : ℤ} {r e : ℕ}
    (hr : 1 ≤ r) (he : Even e)
    (heq : (3 : ℚ) ^ r
        * (alpha w (9 * c - 1)
            + (9 * S * 3 ^ oddCount w / 2 ^ w.length) * n + 1)
      = 2 ^ r * (2 ^ e * (82 + 288 * h) + 1)) : False := by
  have hcleared := cleared_eq heq
  have hcast := congrArg (fun z : ℤ => (z : ZMod 3)) hcleared
  have hL : ((3 ^ r * (A w c + 2 ^ w.length)
        + 9 * 3 ^ (r + oddCount w) * S * n : ℤ) : ZMod 3) = 0 := by
    obtain ⟨r', rfl⟩ := Nat.exists_eq_add_of_le hr
    push_cast
    rw [pow_add]
    simp [show (3 : ZMod 3) = 0 by decide, show (9 : ZMod 3) = 0 by decide]
  have hR : ((2 ^ w.length * 2 ^ r * (2 ^ e * ((82 : ℕ) + (288 : ℕ) * h) + 1) : ℤ)
        : ZMod 3)
      = (2 : ZMod 3) ^ w.length * 2 ^ r * 2 := by
    obtain ⟨k, hk⟩ := he
    push_cast
    have h2e : (2 : ZMod 3) ^ e = 1 := by
      rw [hk, show k + k = 2 * k by ring, pow_mul,
        show ((2 : ZMod 3) ^ 2) = 1 by decide, one_pow]
    have h288 : (288 : ZMod 3) = 0 := by decide
    have h82 : (82 : ZMod 3) = 1 := by decide
    rw [h2e, h288, h82]
    ring
  rw [hL, hR] at hcast
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  have h2 : (2 : ZMod 3) ≠ 0 := by decide +revert
  have hne : (2 : ZMod 3) ^ w.length * 2 ^ r * 2 ≠ 0 :=
    mul_ne_zero (mul_ne_zero (pow_ne_zero _ h2) (pow_ne_zero _ h2)) h2
  exact hne hcast.symm

/-- DP-sum consumer: with the upper/lower solvability sums of
`n-a7908ea7f2` as explicit numeric hypotheses (upper density
`≤ 9 * S_solv`, lower `≤ S_solv`), the crossed bound is `< 0.89`.
The sums and the density identification are not proved here. -/
theorem crossed_bound {U L : ℚ}
    (hU : U ≤ 9 * 0.05152144) (hL : L ≤ 0.42616660) :
    U + L < 0.89 := by
  norm_num at hU hL ⊢
  linarith

#print axioms alpha_eq
#print axioms alpha_sub
#print axioms necessary_of_o_ge_two
#print axioms types_priced
#print axioms types_unsolvable
#print axioms no_upper_of_mem_types
#print axioms lower_unsolvable
#print axioms crossed_bound

end TauOneSolvability
