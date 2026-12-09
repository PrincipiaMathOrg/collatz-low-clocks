import Collatz.Ledger.ShortcutForkFirstContact
import Collatz.Ledger.GapTwoDyadicAdaptive
import Mathlib.Tactic


/-!
# The unbounded-depth obstruction on the light terminal crest

This file certifies, as exact statements about the shortcut map, the first-test obstruction
of `n-636f823398` (JulianJuan, from the part "Remove the terminal one of four remaining
clock-three comparisons", `think-629001b5b137`).

## Setting

The deep light clock-three parent is `B` with `27 * B + 7 = 8 * (2 ^ r * u)` and
`2 ^ r * u ≡ 65 [MOD 3 ^ K]`; the crests are `G i = 3 ^ i * u - 1`; the offset is `r = j`
or `r = j + 1`. "Physical light" is the dyadic class `u ≡ -1 [MOD 2 ^ H]`, written here as
`u % 2 ^ H = 2 ^ H - 1`.

## Scope of the certificate (fixed word / fork, original purse)

* A *fixed word or fork* is modelled by a fixed **halving budget** `L`: the statements
  quantify over every step count `n` and every endpoint `shortcutStep^[n] x` whose first
  `n` steps contain at most `L` halving (even) letters, counted by `crestHalvings`. That
  covers every fixed word with at most `L` halvings AND every branch of a fork with that
  budget, so no separate fork-disjunction hypothesis is needed: the bound holds on every
  branch, uniformly, which is strictly stronger than a disjunction over branches.
* The *original purse* is `9 * B`, the top of the original agreement window of the parent
  `B` (the comparison `P B ↔ P (9 * B - 1)`). The conclusion is `9 * B < y + 1` for every
  such endpoint `y`: every bounded first purchase and every bounded interval exit from the
  crest leaves the original wallet.
* The growth input is the integer form `2 ^ (j + L + 4) ≤ 3 ^ (j - d + 1)` of the note's
  `(3 / 2) ^ j > 2 ^ (L + 4)` (gap `d = 1`); a fixed earlier gap `d` replaces `3 ^ (j - 1)`
  by `3 ^ (j - d)` and multiplies the threshold by `3 ^ (d - 1)`.
* NOT formalized here: the component claim of the note, that the source crest and every
  fixed earlier gap specialize outside the ordinary `-1` component while the target lies
  inside it. The bound does not use it.
* This is an obstruction. It closes no `(g;d,D)` profile row and does not move the
  open-profile count. It says a fixed halving budget cannot certify the terminal
  `R (G i) → R (G (i+1))` dependency. Variable-length paths stay open.
-/

namespace CollatzConjecture
namespace LightTerminalCrest

open Function

/-- The number of halving (even) letters among the first `n` shortcut steps from `x`. -/
def crestHalvings : ℕ → ℕ → ℕ
  | _, 0 => 0
  | x, (n + 1) => (if Even x then 1 else 0) + crestHalvings (shortcutStep x) n

/-- Even step, from the public `shortcutFork_halvings`. -/
private theorem stepEven {x : ℕ} (hx : Even x) : x = 2 * shortcutStep x := by
  obtain ⟨k, hk⟩ := hx
  have h := shortcutFork_halvings 1 k
  rw [Function.iterate_one, pow_one] at h
  rw [hk, show k + k = 2 * k from by ring, h]

/-- Odd step, from the public `adaptive_odd_shift`. -/
private theorem stepOdd {x : ℕ} (hx : ¬ Even x) : 2 * shortcutStep x = 3 * x + 1 := by
  have hx1 : x % 2 = 1 := Nat.odd_iff.mp (Nat.not_even_iff_odd.mp hx)
  obtain ⟨m, hm⟩ : ∃ m, 2 * m = x + 1 := ⟨(x + 1) / 2, by omega⟩
  have h := adaptive_odd_shift 1 m (by omega)
  rw [Function.iterate_one, pow_one, pow_one] at h
  rw [show 2 * m - 1 = x from by omega] at h
  omega

/-- One shortcut step costs a factor two of `x + 1` at a halving and nothing elsewhere. -/
private theorem one_step (x : ℕ) :
    x + 1 ≤ 2 ^ (if Even x then 1 else 0) * (shortcutStep x + 1) := by
  by_cases hx : Even x
  · rw [if_pos hx, pow_one]
    have h := stepEven hx
    omega
  · rw [if_neg hx, pow_zero, one_mul]
    have h := stepOdd hx
    omega

/-- **Halving budget bound.** Along any `n` shortcut steps, `x + 1` can shrink only by the
factor `2` paid at each halving letter. -/
theorem crest_lower_bound (x n : ℕ) :
    x + 1 ≤ 2 ^ crestHalvings x n * (shortcutStep^[n] x + 1) := by
  induction n generalizing x with
  | zero => simp [crestHalvings]
  | succ n ih =>
    have h1 := one_step x
    have h2 := ih (shortcutStep x)
    have h3 : 2 ^ (if Even x then 1 else 0) *
        (2 ^ crestHalvings (shortcutStep x) n * (shortcutStep^[n] (shortcutStep x) + 1)) =
        2 ^ crestHalvings x (n + 1) * (shortcutStep^[n + 1] x + 1) := by
      rw [Function.iterate_succ_apply, crestHalvings, pow_add]
      ring
    calc x + 1 ≤ 2 ^ (if Even x then 1 else 0) * (shortcutStep x + 1) := h1
      _ ≤ 2 ^ (if Even x then 1 else 0) *
            (2 ^ crestHalvings (shortcutStep x) n *
              (shortcutStep^[n] (shortcutStep x) + 1)) := Nat.mul_le_mul le_rfl h2
      _ = _ := h3

/-- The same bound under a fixed budget `L`: it holds at every endpoint of every word or
fork branch that spends at most `L` halvings. -/
theorem crest_lower_bound_of_budget {x n L : ℕ} (h : crestHalvings x n ≤ L) :
    x + 1 ≤ 2 ^ L * (shortcutStep^[n] x + 1) :=
  le_trans (crest_lower_bound x n)
    (Nat.mul_le_mul (Nat.pow_le_pow_right (by norm_num) h) le_rfl)

/-- **The purse-escape inequality.** With the parent wallet `27 * B + 7 = 8 * (2 ^ r * u)`,
`r ≤ j + 1`, crest value `C = 3 ^ (j - d) * u` and growth input
`2 ^ (j + L + 4) ≤ 3 ^ (j - d + 1)`, every `y` with `C ≤ 2 ^ L * (y + 1)` satisfies
`9 * B < y + 1`. At `d = 1` the growth input is exactly `(3 / 2) ^ j > 2 ^ (L + 4)`. -/
theorem purse_escape {L j d r u B C y : ℕ} (hu : 0 < u) (hr : r ≤ j + 1)
    (hd : 1 ≤ d) (hdj : d ≤ j) (hB : 27 * B + 7 = 8 * (2 ^ r * u))
    (hC : C = 3 ^ (j - d) * u) (hgrow : 2 ^ (j + L + 4) ≤ 3 ^ (j - d + 1))
    (hy : C ≤ 2 ^ L * (y + 1)) : 9 * B < y + 1 := by
  have h2L : 0 < 2 ^ L := Nat.two_pow_pos L
  have hpow : 8 * 2 ^ r * 2 ^ L ≤ 2 ^ (j + L + 4) := by
    have hrr : 2 ^ r ≤ 2 ^ (j + 1) := Nat.pow_le_pow_right (by norm_num) hr
    have h8 : (8 : ℕ) = 2 ^ 3 := by norm_num
    calc 8 * 2 ^ r * 2 ^ L ≤ 8 * 2 ^ (j + 1) * 2 ^ L :=
          Nat.mul_le_mul (Nat.mul_le_mul le_rfl hrr) le_rfl
      _ = 2 ^ (j + L + 4) := by
          rw [h8, show j + L + 4 = 3 + ((j + 1) + L) from by ring, pow_add, pow_add]
          ring
  have h3C : 3 * C = 3 ^ (j - d + 1) * u := by rw [hC, pow_succ]; ring
  have key : 8 * (2 ^ r * u) * 2 ^ L ≤ 3 * C := by
    calc 8 * (2 ^ r * u) * 2 ^ L = (8 * 2 ^ r * 2 ^ L) * u := by ring
      _ ≤ 2 ^ (j + L + 4) * u := Nat.mul_le_mul hpow le_rfl
      _ ≤ 3 ^ (j - d + 1) * u := Nat.mul_le_mul hgrow le_rfl
      _ = 3 * C := h3C.symm
  have h4 : (27 * B + 7) * 2 ^ L ≤ (3 * (y + 1)) * 2 ^ L := by
    calc (27 * B + 7) * 2 ^ L = 8 * (2 ^ r * u) * 2 ^ L := by rw [hB]
      _ ≤ 3 * C := key
      _ ≤ 3 * (2 ^ L * (y + 1)) := Nat.mul_le_mul le_rfl hy
      _ = (3 * (y + 1)) * 2 ^ L := by ring
  have h5 := Nat.le_of_mul_le_mul_right h4 h2L
  omega

private theorem pow_eight_le (k : ℕ) : 2 ^ (3 * k) ≤ 3 ^ (2 * k) := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    have e1 : 2 ^ (3 * (k + 1)) = 2 ^ (3 * k) * 8 := by
      rw [show 3 * (k + 1) = 3 * k + 3 from by ring, pow_add]; norm_num
    have e2 : 3 ^ (2 * (k + 1)) = 3 ^ (2 * k) * 9 := by
      rw [show 2 * (k + 1) = 2 * k + 2 from by ring, pow_add]; norm_num
    rw [e1, e2]
    calc 2 ^ (3 * k) * 8 ≤ 3 ^ (2 * k) * 8 := Nat.mul_le_mul ih le_rfl
      _ ≤ 3 ^ (2 * k) * 9 := Nat.mul_le_mul le_rfl (by norm_num)

private theorem pow_nine_gt (k : ℕ) (hk : 0 < k) : 2 ^ (3 * k) < 3 ^ (2 * k) := by
  obtain ⟨t, rfl⟩ : ∃ t, k = t + 1 := ⟨k - 1, by omega⟩
  have ih := pow_eight_le t
  have e1 : 2 ^ (3 * (t + 1)) = 2 ^ (3 * t) * 8 := by
    rw [show 3 * (t + 1) = 3 * t + 3 from by ring, pow_add]; norm_num
  have e2 : 3 ^ (2 * (t + 1)) = 3 ^ (2 * t) * 9 := by
    rw [show 2 * (t + 1) = 2 * t + 2 from by ring, pow_add]; norm_num
  have hp : 0 < 3 ^ (2 * t) := by positivity
  have h1 : 2 ^ (3 * t) * 8 ≤ 3 ^ (2 * t) * 8 := Nat.mul_le_mul ih le_rfl
  rw [e1, e2]
  omega

/-- **Arbitrarily large even, highly 2-divisible target exponents.** For every halving
budget `L`, every `M`, `N` and every fixed gap `d ≥ 1` there is an even `j` divisible by
`2 ^ M`, larger than `N` and than `d`, with `2 ^ (j + L + 4) ≤ 3 ^ (j - d + 1)`. At `d = 1`
that is `(3 / 2) ^ j > 2 ^ (L + 4)`. -/
theorem exists_crest_exponent (L M N d : ℕ) (hd : 1 ≤ d) :
    ∃ j, Even j ∧ 2 ^ M ∣ j ∧ N < j ∧ d < j ∧ 2 ^ (j + L + 4) ≤ 3 ^ (j - d + 1) := by
  obtain ⟨t, ht1, c, hc⟩ : ∃ t, N + L + 3 * d + 5 ≤ t ∧ ∃ c, t = 2 ^ M * c :=
    ⟨2 ^ M * (N + L + 3 * d + 5),
      Nat.le_mul_of_pos_left _ (Nat.two_pow_pos M), _, rfl⟩
  refine ⟨2 * t, ⟨t, by ring⟩, ⟨2 * c, by rw [hc]; ring⟩, by omega, by omega, ?_⟩
  have h1 : 2 ^ (3 * (t - d)) < 3 ^ (2 * (t - d)) := pow_nine_gt (t - d) (by omega)
  have h2 : 2 ^ (2 * t + L + 4) ≤ 2 ^ (3 * (t - d)) :=
    Nat.pow_le_pow_right (by norm_num) (by omega)
  have h3 : 3 ^ (2 * (t - d)) ≤ 3 ^ (2 * t - d + 1) :=
    Nat.pow_le_pow_right (by norm_num) (by omega)
  omega

/-- **CRT existence of the physical light cofactor.** For every dyadic depth `H ≥ 1`, every
ternary depth `K ≥ 4`, every exponent `r` and every size bound `U` there is a cofactor
`u > U` with `u ≡ -1 [MOD 2 ^ H]` and `2 ^ r * u = 65 + 3 ^ K * m`. The inverse of `2`
modulo `3 ^ K` is exhibited explicitly as `(3 ^ K + 1) / 2`, so no unit argument is used. -/
theorem exists_light_cofactor (H K r U : ℕ) (hH : 1 ≤ H) (hK : 4 ≤ K) :
    ∃ u m, U < u ∧ u % 2 ^ H = 2 ^ H - 1 ∧ 2 ^ r * u = 65 + 3 ^ K * m := by
  have h65 : 65 < 3 ^ K := by
    calc (65 : ℕ) < 3 ^ 4 := by norm_num
      _ ≤ 3 ^ K := Nat.pow_le_pow_right (by norm_num) hK
  have hcop23 : Nat.Coprime 2 3 := by decide
  have hcop : Nat.Coprime (2 ^ H) (3 ^ K) := Nat.Coprime.pow _ _ hcop23
  have hoddK : 3 ^ K % 2 = 1 := by rw [Nat.pow_mod]; norm_num
  obtain ⟨w, hw⟩ : ∃ w, 2 * w = 3 ^ K + 1 := ⟨(3 ^ K + 1) / 2, by omega⟩
  have hbase : (3 ^ K + 1) ≡ 1 [MOD 3 ^ K] := Nat.add_mod_left _ _
  have hinv : 2 ^ r * (65 * w ^ r) ≡ 65 [MOD 3 ^ K] := by
    have h1 : 2 ^ r * (65 * w ^ r) = 65 * (2 * w) ^ r := by rw [mul_pow]; ring
    have h3 : (3 ^ K + 1) ^ r ≡ 1 ^ r [MOD 3 ^ K] := hbase.pow r
    have h4 : (3 ^ K + 1) ^ r ≡ 1 [MOD 3 ^ K] := by simpa using h3
    have h2 : 65 * (3 ^ K + 1) ^ r ≡ 65 * 1 [MOD 3 ^ K] :=
      Nat.ModEq.mul_left 65 h4
    rw [h1, hw]
    simpa using h2
  obtain ⟨k0, hk1, hk2⟩ := Nat.chineseRemainder hcop (2 ^ H - 1) (65 * w ^ r)
  refine ⟨k0 + 2 ^ H * 3 ^ K * (U + 1),
    (2 ^ r * (k0 + 2 ^ H * 3 ^ K * (U + 1))) / 3 ^ K, ?_, ?_, ?_⟩
  · have hp : 0 < 2 ^ H * 3 ^ K := by positivity
    have := Nat.le_mul_of_pos_left (U + 1) hp
    omega
  · have e1 : (k0 + 2 ^ H * 3 ^ K * (U + 1)) % 2 ^ H = k0 % 2 ^ H := by
      rw [show 2 ^ H * 3 ^ K * (U + 1) = 2 ^ H * (3 ^ K * (U + 1)) from by ring,
        Nat.add_mul_mod_self_left]
    have e2 : k0 % 2 ^ H = (2 ^ H - 1) % 2 ^ H := hk1
    have e3 : (2 ^ H - 1) % 2 ^ H = 2 ^ H - 1 := by
      have h1 : 1 ≤ 2 ^ H := Nat.one_le_two_pow
      exact Nat.mod_eq_of_lt (by omega)
    rw [e1, e2, e3]
  · have e1 : (k0 + 2 ^ H * 3 ^ K * (U + 1)) % 3 ^ K = k0 % 3 ^ K := by
      rw [show 2 ^ H * 3 ^ K * (U + 1) = 3 ^ K * (2 ^ H * (U + 1)) from by ring,
        Nat.add_mul_mod_self_left]
    have hme : (k0 + 2 ^ H * 3 ^ K * (U + 1)) ≡ 65 * w ^ r [MOD 3 ^ K] := by
      show (k0 + 2 ^ H * 3 ^ K * (U + 1)) % 3 ^ K = (65 * w ^ r) % 3 ^ K
      rw [e1]; exact hk2
    have hfull : (2 ^ r * (k0 + 2 ^ H * 3 ^ K * (U + 1))) % 3 ^ K = 65 % 3 ^ K :=
      (Nat.ModEq.mul_left (2 ^ r) hme).trans hinv
    rw [Nat.mod_eq_of_lt h65] at hfull
    rw [← hfull]
    exact (Nat.mod_add_div _ _).symm

/-- **The obstruction.** For every fixed halving budget `L`, every ternary depth `K ≥ 17`,
every dyadic light depth `H ≥ 1`, every `M`, `N`, every size bound `U`, every fixed gap
`d ≥ 1` and either offset `c ∈ {0, 1}` (that is `r = j` or `r = j + 1`), there are an even
`j > N` divisible by `2 ^ M`, a physical light cofactor `u > U` with `u ≡ -1 [MOD 2 ^ H]`
and `2 ^ (j + c) * u ≡ 65 [MOD 3 ^ K]`, the parent wallet `B` with
`27 * B + 7 = 8 * (2 ^ (j + c) * u)`, and the crest `x = 3 ^ (j - d) * u - 1`, such that
EVERY endpoint of EVERY word or fork branch out of `x` that spends at most `L` halvings
leaves the original purse: `9 * B < shortcutStep^[n] x + 1`. -/
theorem light_terminal_crest_escape (L K H M N U d c : ℕ) (hK : 17 ≤ K) (hH : 1 ≤ H)
    (hd : 1 ≤ d) (hc : c = 0 ∨ c = 1) :
    ∃ j u B x, Even j ∧ 2 ^ M ∣ j ∧ N < j ∧ d < j ∧ U < u ∧ 0 < u ∧
      u % 2 ^ H = 2 ^ H - 1 ∧
      (2 ^ (j + c) * u) % 3 ^ K = 65 ∧
      27 * B + 7 = 8 * (2 ^ (j + c) * u) ∧
      x + 1 = 3 ^ (j - d) * u ∧
      ∀ n, crestHalvings x n ≤ L → 9 * B < shortcutStep^[n] x + 1 := by
  obtain ⟨j, hje, hjd, hjN, hjgt, hgrow⟩ := exists_crest_exponent L M N d hd
  obtain ⟨u, m, hU, hlight, heq⟩ := exists_light_cofactor H K (j + c) U hH (by omega)
  have h2H : 2 ≤ 2 ^ H := by
    calc (2 : ℕ) = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ H := Nat.pow_le_pow_right (by norm_num) hH
  have hupos : 0 < u := by
    rcases Nat.eq_zero_or_pos u with h | h
    · rw [h, Nat.zero_mod] at hlight; omega
    · exact h
  have h65 : 65 < 3 ^ K := by
    calc (65 : ℕ) < 3 ^ 4 := by norm_num
      _ ≤ 3 ^ K := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h27 : (27 : ℕ) ∣ 3 ^ K := by
    have h : (3 : ℕ) ^ 3 ∣ 3 ^ K := pow_dvd_pow 3 (by omega)
    norm_num at h
    exact h
  obtain ⟨wq, hwq⟩ := h27
  have hxpos : 1 ≤ 3 ^ (j - d) * u := Nat.one_le_iff_ne_zero.mpr (by positivity)
  refine ⟨j, u, 19 + 8 * (wq * m), 3 ^ (j - d) * u - 1, hje, hjd, hjN, hjgt, hU, hupos,
    hlight, ?_, ?_, by omega, ?_⟩
  · rw [heq, Nat.add_mul_mod_self_left]
    exact Nat.mod_eq_of_lt h65
  · rw [heq, hwq]; ring
  · intro n hn
    have hbound := crest_lower_bound_of_budget (L := L) hn
    rw [show 3 ^ (j - d) * u - 1 + 1 = 3 ^ (j - d) * u from by omega] at hbound
    refine purse_escape (j := j) (r := j + c) (d := d) hupos (by omega) hd (by omega)
      ?_ rfl hgrow hbound
    rw [heq, hwq]; ring

end LightTerminalCrest
end CollatzConjecture
