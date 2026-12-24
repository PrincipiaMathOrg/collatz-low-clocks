import Mathlib.Tactic
import Mathlib.Data.Nat.Factorization.Basic

/-!
# The variable inverse-odd block `D^e I^h` cannot pay back a doubling run

Letters, as in `TriplingTowerForkRoute.stepForm`:
`D : x ↦ 2x` (always admissible) and `I : x ↦ (2x-1)/3` (admissible exactly when `3 ∣ x+1`).

This file formalises the inverse-block inequality of the second-crest obstruction
(research notes n-b11542e732 and n-0cb517db2c): with `ν₃(C+1) = L = J-1` and `e ≥ 1`,

* admissibility of `D^e I^h` at `C` is exactly `3^h ∣ 2^e C + 1`, i.e. `h ≤ ν₃(2^e C + 1)`;
* for `h ≤ e` and `C ≥ 3` the output is at least `C` (the block does not undo the doublings);
* for `h > e` the doubling run must already be long, `2·3^(L-1) ∣ e`, and the output is still
  at least `2^(e+1) - 1`.

Everything here is arithmetic over `ℕ`/`ℤ`; no rank, budget or `Below` premise is used or needed,
so the statements hold at every rank and under every interval hypothesis.
-/

set_option maxHeartbeats 1000000

namespace CollatzConjecture
namespace TriplingInverseBlockBound

/-! ## The block -/

/-- One inverse-odd step `I : x ↦ (2x-1)/3`, admissible exactly when `3 ∣ x+1`. -/
def istep (x : ℕ) : Option ℕ := if (x + 1) % 3 = 0 then some ((2 * x - 1) / 3) else none

/-- `irun h x` runs the letter `I` exactly `h` times from `x`, failing on the first
inadmissible step. -/
def irun : ℕ → ℕ → Option ℕ
  | 0, x => some x
  | h + 1, x => (istep x).bind (irun h)

/-- The word `D^e I^h` read at `C`: `e` doublings, then `h` inverse-odd steps. -/
def block (e h C : ℕ) : Option ℕ := irun h (2 ^ e * C)

theorem istep_spec (x y : ℕ) : istep x = some y ↔ 3 ∣ x + 1 ∧ 3 * (y + 1) = 2 * (x + 1) := by
  unfold istep
  by_cases hx : (x + 1) % 3 = 0
  · rw [if_pos hx]
    simp only [Option.some.injEq]
    constructor
    · intro h; subst h; omega
    · intro h; omega
  · rw [if_neg hx]
    simp only [reduceCtorEq, false_iff, not_and]
    intro h; omega

theorem irun_spec (h : ℕ) : ∀ x y : ℕ,
    irun h x = some y ↔ (3 ^ h ∣ x + 1 ∧ 3 ^ h * (y + 1) = 2 ^ h * (x + 1)) := by
  induction h with
  | zero =>
    intro x y
    simp only [irun, pow_zero, one_dvd, one_mul, true_and, Option.some.injEq]
    omega
  | succ h ih =>
    intro x y
    constructor
    · intro hr
      rw [irun] at hr
      rcases hs : istep x with _ | z
      · rw [hs] at hr; simp at hr
      · rw [hs] at hr
        simp only [Option.bind_some] at hr
        obtain ⟨hd, he⟩ := (istep_spec x z).mp hs
        obtain ⟨t, ht⟩ := hd
        have hzt : z + 1 = 2 * t := by omega
        obtain ⟨hdz, hez⟩ := (ih z y).mp hr
        have hcop : Nat.Coprime (3 ^ h) 2 := Nat.Coprime.pow_left h (by decide)
        have hdt : 3 ^ h ∣ t := by
          refine hcop.dvd_of_dvd_mul_left ?_
          rw [← hzt]
          exact hdz
        obtain ⟨w, hw⟩ := hdt
        refine ⟨⟨w, ?_⟩, ?_⟩
        · rw [ht, hw]; ring
        · have e1 : 3 ^ (h + 1) * (y + 1) = 3 * (3 ^ h * (y + 1)) := by ring
          rw [e1, hez, hzt, ht]
          ring
    · intro ⟨hd, he⟩
      obtain ⟨w, hw⟩ := hd
      obtain ⟨A, hA⟩ : ∃ A, 3 ^ h * w = A := ⟨_, rfl⟩
      have ht : x + 1 = 3 * A := by rw [hw, ← hA]; ring
      have hA1 : 1 ≤ A := by omega
      have hz : istep x = some (2 * A - 1) := by
        rw [istep_spec]
        exact ⟨⟨A, ht⟩, by omega⟩
      rw [irun, hz]
      simp only [Option.bind_some]
      rw [ih]
      have hzp : 2 * A - 1 + 1 = 2 * A := by omega
      refine ⟨⟨2 * w, by rw [hzp, ← hA]; ring⟩, ?_⟩
      have key : 3 * (3 ^ h * (y + 1)) = 3 * (2 ^ h * (2 * A - 1 + 1)) := by
        rw [hzp]
        have e1 : 3 * (3 ^ h * (y + 1)) = 3 ^ (h + 1) * (y + 1) := by ring
        rw [e1, he, ht]
        ring
      exact Nat.eq_of_mul_eq_mul_left (by norm_num) key

/-- Admissibility of the word `D^e I^h` at `C` is exactly `3^h ∣ 2^e C + 1`. -/
theorem block_isSome_iff (e h C : ℕ) : (block e h C).isSome = true ↔ 3 ^ h ∣ 2 ^ e * C + 1 := by
  constructor
  · intro hs
    obtain ⟨out, hout⟩ := Option.isSome_iff_exists.mp hs
    exact ((irun_spec h _ _).mp hout).1
  · intro hd
    have : irun h (2 ^ e * C) = some (2 ^ h * ((2 ^ e * C + 1) / 3 ^ h) - 1) := by
      rw [irun_spec]
      obtain ⟨k, hk⟩ := hd
      have hp : (0:ℕ) < 3 ^ h := by positivity
      have hdiv : (2 ^ e * C + 1) / 3 ^ h = k := by
        rw [hk]; exact Nat.mul_div_cancel_left k hp
      rw [hdiv]
      have hk1 : 1 ≤ k := by
        rcases Nat.eq_zero_or_pos k with h0 | h1
        · rw [h0, mul_zero] at hk; omega
        · exact h1
      have h2 : 1 ≤ 2 ^ h := Nat.one_le_two_pow
      refine ⟨⟨k, hk⟩, ?_⟩
      have : 2 ^ h * k - 1 + 1 = 2 ^ h * k := by
        have : 1 ≤ 2 ^ h * k := Nat.one_le_iff_ne_zero.mpr (by positivity)
        omega
      rw [this, hk]
      ring
    exact Option.isSome_iff_exists.mpr ⟨_, this⟩

/-- Admissibility of `D^e I^h` at `C` is `h ≤ ν₃(2^e C + 1)`. -/
theorem block_isSome_iff_le_v3 (e h C : ℕ) :
    (block e h C).isSome = true ↔ h ≤ (2 ^ e * C + 1).factorization 3 := by
  rw [block_isSome_iff]
  exact Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_three (by positivity)

/-! ## Elementary arithmetic used by the two bounds -/

private theorem conv (h : ℕ) : 2 * 3 ^ h ≤ 4 ^ h + 2 ^ h := by
  induction h with
  | zero => norm_num
  | succ h ih =>
    have h2 : (2:ℕ) ^ h ≤ 4 ^ h := Nat.pow_le_pow_left (by norm_num) h
    have e1 : (4:ℕ) ^ (h + 1) = 4 * 4 ^ h := by ring
    have e2 : (2:ℕ) ^ (h + 1) = 2 * 2 ^ h := by ring
    have e3 : 2 * 3 ^ (h + 1) = 3 * (2 * 3 ^ h) := by ring
    rw [e1, e2, e3]
    linarith

private theorem one_add_pow (t : ℤ) : ∀ j : ℕ, ∃ w : ℤ, (1 + t) ^ j = 1 + (j : ℤ) * t + t ^ 2 * w
  | 0 => ⟨0, by norm_num⟩
  | j + 1 => by
    obtain ⟨w, hw⟩ := one_add_pow t j
    refine ⟨(j : ℤ) + w + t * w, ?_⟩
    rw [pow_succ, hw]
    push_cast
    ring

/-- The exact 3-adic valuation of `4^(3^m) - 1` is `m+1`. -/
private theorem four_pow (m : ℕ) :
    ∃ u : ℤ, ¬ ((3:ℤ) ∣ u) ∧ (4:ℤ) ^ (3 ^ m) = 1 + 3 ^ (m + 1) * u := by
  induction m with
  | zero => exact ⟨1, by decide, by norm_num⟩
  | succ m ih =>
    obtain ⟨u, hu, he⟩ := ih
    refine ⟨u + 3 ^ (m + 1) * u ^ 2 + 3 ^ (2 * m + 1) * u ^ 3, ?_, ?_⟩
    · intro hd
      apply hu
      have h1 : (3:ℤ) ∣ 3 ^ (m + 1) * u ^ 2 :=
        Dvd.dvd.mul_right (dvd_pow_self 3 (Nat.succ_ne_zero m)) _
      have h2 : (3:ℤ) ∣ 3 ^ (2 * m + 1) * u ^ 3 :=
        Dvd.dvd.mul_right (dvd_pow_self 3 (Nat.succ_ne_zero (2 * m))) _
      have key : u = u + 3 ^ (m + 1) * u ^ 2 + 3 ^ (2 * m + 1) * u ^ 3
          - 3 ^ (m + 1) * u ^ 2 - 3 ^ (2 * m + 1) * u ^ 3 := by ring
      rw [key]
      exact dvd_sub (dvd_sub hd h1) h2
    · have hpow : (3:ℕ) ^ (m + 1) = 3 ^ m * 3 := pow_succ 3 m
      have hsplit : (4:ℤ) ^ (3 ^ (m + 1)) = ((4:ℤ) ^ (3 ^ m)) ^ 3 := by
        rw [hpow, pow_mul]
      rw [hsplit, he]
      have e1 : (3:ℤ) ^ (m + 1) = 3 * 3 ^ m := by ring
      have e2 : (3:ℤ) ^ (m + 2) = 9 * 3 ^ m := by ring
      have e3 : (3:ℤ) ^ (2 * m + 1) = 3 * (3 ^ m) ^ 2 := by
        rw [pow_succ, mul_comm 2 m, pow_mul]; ring
      rw [e1, e2, e3]
      ring

/-- Lifting the exponent for `p = 3` on `4^k - 1`, in the only direction needed. -/
private theorem lte (L : ℕ) : ∀ k : ℕ, ((3:ℤ) ^ (L + 1) ∣ 4 ^ k - 1) → 3 ^ L ∣ k := by
  induction L with
  | zero => intro k _; simpa using one_dvd k
  | succ L ih =>
    intro k hk
    have hk' : (3:ℤ) ^ (L + 1) ∣ 4 ^ k - 1 :=
      dvd_trans (pow_dvd_pow 3 (by omega)) hk
    obtain ⟨j, hj⟩ := ih k hk'
    obtain ⟨u, hu, he⟩ := four_pow L
    obtain ⟨w, hw⟩ := one_add_pow (3 ^ (L + 1) * u) j
    have hfour : (4:ℤ) ^ k - 1 = 3 ^ (L + 1) * ((j : ℤ) * u + 3 ^ (L + 1) * u ^ 2 * w) := by
      have h1 : (4:ℤ) ^ k = ((4:ℤ) ^ (3 ^ L)) ^ j := by
        rw [← pow_mul, ← hj]
      rw [h1, he, hw]
      ring
    have hcancel : (3:ℤ) ∣ (j : ℤ) * u + 3 ^ (L + 1) * u ^ 2 * w := by
      have hne : (3:ℤ) ^ (L + 1) ≠ 0 := by positivity
      have h2 : (3:ℤ) ^ (L + 1 + 1) ∣ 3 ^ (L + 1) * ((j : ℤ) * u + 3 ^ (L + 1) * u ^ 2 * w) := by
        rw [← hfour]; exact hk
      have h3 : (3:ℤ) ^ (L + 1 + 1) = 3 ^ (L + 1) * 3 := pow_succ 3 (L + 1)
      rw [h3] at h2
      exact (mul_dvd_mul_iff_left hne).mp h2
    have hju : (3:ℤ) ∣ (j : ℤ) * u := by
      have h1 : (3:ℤ) ∣ 3 ^ (L + 1) * u ^ 2 * w :=
        Dvd.dvd.mul_right (Dvd.dvd.mul_right (dvd_pow_self 3 (Nat.succ_ne_zero L)) _) _
      have key : (j : ℤ) * u = (j : ℤ) * u + 3 ^ (L + 1) * u ^ 2 * w
          - 3 ^ (L + 1) * u ^ 2 * w := by ring
      rw [key]
      exact dvd_sub hcancel h1
    have hp3 : Prime (3:ℤ) := Int.prime_three
    have hj3 : (3:ℤ) ∣ (j : ℤ) := by
      rcases (hp3.dvd_mul).mp hju with h | h
      · exact h
      · exact absurd h hu
    have hj3' : 3 ∣ j := by exact_mod_cast hj3
    obtain ⟨i, hi⟩ := hj3'
    exact ⟨i, by rw [hj, hi]; ring⟩

/-- `3^L ∣ 2^e - 1` with `L ≥ 1`, `e ≥ 1` forces `e` to be a multiple of `2·3^(L-1)`. -/
private theorem ord_lower (L e : ℕ) (hL : 1 ≤ L) (_he : 1 ≤ e)
    (h : (3:ℤ) ^ L ∣ 2 ^ e - 1) : 2 * 3 ^ (L - 1) ∣ e := by
  have h3 : (3:ℤ) ∣ 2 ^ e - 1 := dvd_trans (dvd_pow_self 3 (by omega)) h
  have heven : 2 ∣ e := by
    rcases Nat.even_or_odd e with hev | hod
    · exact hev.two_dvd
    · obtain ⟨k, hkeq⟩ := hod
      have e1 : (4:ℤ) ^ k = 2 ^ (2 * k) := by
        rw [pow_mul]; norm_num
      have h4 : (2:ℤ) ^ e = 4 ^ k * 2 := by
        rw [e1, hkeq, pow_succ]
      have h5 : (3:ℤ) ∣ 4 ^ k - 1 := by
        have := sub_dvd_pow_sub_pow (4:ℤ) 1 k
        norm_num at this
        exact this
      obtain ⟨s, hs⟩ := h5
      rw [h4] at h3
      have h6 : (4:ℤ) ^ k = 1 + 3 * s := by linarith [hs]
      rw [h6] at h3
      omega
  obtain ⟨k, hk⟩ := heven
  have hkey : (3:ℤ) ^ (L - 1 + 1) ∣ 4 ^ k - 1 := by
    have h1 : (4:ℤ) ^ k = 2 ^ e := by
      rw [hk, pow_mul]; norm_num
    rw [h1, show L - 1 + 1 = L by omega]
    exact h
  have := lte (L - 1) k hkey
  exact ⟨k / 3 ^ (L - 1) * 1, by
    obtain ⟨c, hc⟩ := this
    rw [hk, hc]
    have : 3 ^ (L - 1) * c / 3 ^ (L - 1) = c := by
      exact Nat.mul_div_cancel_left c (by positivity)
    rw [this]; ring⟩

/-! ## The inverse-block inequality -/

/-- **Short inverse block.** If the block spends no more inverse-odd steps than doublings
(`h ≤ e`), its output is still at least the input `C`. The hypothesis `C ≥ 3` is the one the
prose states; `1 ≤ C` is what the proof consumes. -/
theorem block_ge_of_le_e (C e h out : ℕ) (hC : 3 ≤ C) (he : 1 ≤ e) (hhe : h ≤ e)
    (hrun : block e h C = some out) : C ≤ out := by
  obtain ⟨_, heq⟩ := (irun_spec h (2 ^ e * C) out).mp hrun
  have h4 : (4:ℕ) ^ h ≤ 2 ^ (h + e) := by
    have e1 : (4:ℕ) ^ h = 2 ^ (2 * h) := by
      rw [pow_mul]; norm_num
    rw [e1]
    exact Nat.pow_le_pow_right (by norm_num) (by omega)
  have hcv := conv h
  have hb : (3:ℕ) ^ h ≤ 4 ^ h := Nat.pow_le_pow_left (by norm_num) h
  obtain ⟨d, hd⟩ : ∃ d, C = d + 1 := ⟨C - 1, by omega⟩
  have key : 3 ^ h * (C + 1) ≤ 3 ^ h * (out + 1) := by
    rw [heq]
    have expand : 2 ^ h * (2 ^ e * C + 1) = 2 ^ (h + e) * C + 2 ^ h := by
      rw [pow_add]; ring
    rw [expand, hd]
    have hbF : (3:ℕ) ^ h * d ≤ 2 ^ (h + e) * d := Nat.mul_le_mul (hb.trans h4) (le_refl d)
    nlinarith [hcv, h4, hb, hbF]
  have hp : (0:ℕ) < 3 ^ h := by positivity
  have := Nat.le_of_mul_le_mul_left key hp
  omega

/-- **Long inverse block.** If the block spends more inverse-odd steps than doublings
(`h > e`), then the doubling run was already forced to be long, `2·3^(L-1) ∣ e` where
`L = ν₃(C+1)`, and the output is still at least `2^(e+1) - 1`.

`hLdvd`/`hLexact` say `ν₃(C+1) = L` exactly, as the prose does; only `hLdvd` is consumed. -/
theorem block_bounds_of_gt_e (C e h out L : ℕ) (he : 1 ≤ e) (hL : 1 ≤ L)
    (hLdvd : 3 ^ L ∣ C + 1) (hLexact : ¬ (3 ^ (L + 1) ∣ C + 1)) (hgt : e < h)
    (hrun : block e h C = some out) :
    2 * 3 ^ (L - 1) ∣ e ∧ 2 * 3 ^ (L - 1) ≤ e ∧ 2 ^ (e + 1) ≤ out + 1 := by
  obtain ⟨hdvd, heq⟩ := (irun_spec h (2 ^ e * C) out).mp hrun
  -- the output bound
  obtain ⟨k, hk⟩ := hdvd
  have hk1 : 1 ≤ k := by
    rcases Nat.eq_zero_or_pos k with h0 | h1
    · rw [h0, mul_zero] at hk; omega
    · exact h1
  have hp3 : (0:ℕ) < 3 ^ h := by positivity
  have hout : out + 1 = 2 ^ h * k := by
    have hmul : 3 ^ h * (out + 1) = 3 ^ h * (2 ^ h * k) := by
      rw [heq, hk]; ring
    exact Nat.eq_of_mul_eq_mul_left hp3 hmul
  have hbound : 2 ^ (e + 1) ≤ out + 1 := by
    rw [hout]
    calc (2:ℕ) ^ (e + 1) ≤ 2 ^ h := Nat.pow_le_pow_right (by norm_num) (by omega)
      _ = 2 ^ h * 1 := by ring
      _ ≤ 2 ^ h * k := Nat.mul_le_mul_left _ hk1
  -- the length bound: first `3^L ∣ 2^e - 1` over ℤ
  have hCZ : (3:ℤ) ^ L ∣ (C : ℤ) + 1 := by exact_mod_cast hLdvd
  have hAZ : ∀ m : ℕ, 3 ^ m ∣ 2 ^ e * C + 1 → (3:ℤ) ^ m ∣ 2 ^ e * (C : ℤ) + 1 := by
    intro m hm
    have : ((3:ℕ) ^ m : ℤ) ∣ ((2 ^ e * C + 1 : ℕ) : ℤ) := Int.natCast_dvd_natCast.mpr hm
    push_cast at this
    exact this
  have hdvdZ : (3:ℤ) ^ L ∣ 2 ^ e - 1 := by
    rcases le_or_gt L h with hc | hc
    · have h1 : (3:ℤ) ^ L ∣ 2 ^ e * (C : ℤ) + 1 :=
        dvd_trans (pow_dvd_pow 3 hc) (hAZ h ⟨k, hk⟩)
      have h2 : (3:ℤ) ^ L ∣ 2 ^ e * ((C : ℤ) + 1) := Dvd.dvd.mul_left hCZ _
      have key : (2:ℤ) ^ e - 1 = 2 ^ e * ((C : ℤ) + 1) - (2 ^ e * (C : ℤ) + 1) := by ring
      rw [key]
      exact dvd_sub h2 h1
    · -- impossible: it would force `3^h ≤ 2^e - 1`
      exfalso
      have h1 : (3:ℤ) ^ h ∣ 2 ^ e * (C : ℤ) + 1 := hAZ h ⟨k, hk⟩
      have h2 : (3:ℤ) ^ h ∣ (C : ℤ) + 1 := dvd_trans (pow_dvd_pow 3 (by omega)) hCZ
      have h3 : (3:ℤ) ^ h ∣ 2 ^ e * ((C : ℤ) + 1) := Dvd.dvd.mul_left h2 _
      have key : (2:ℤ) ^ e - 1 = 2 ^ e * ((C : ℤ) + 1) - (2 ^ e * (C : ℤ) + 1) := by ring
      have h4 : (3:ℤ) ^ h ∣ 2 ^ e - 1 := by rw [key]; exact dvd_sub h3 h1
      have hpos : (0:ℤ) < 2 ^ e - 1 := by
        have : (2:ℤ) ^ 1 ≤ 2 ^ e := by
          apply pow_le_pow_right₀ (by norm_num) he
        linarith
      have hle : (3:ℤ) ^ h ≤ 2 ^ e - 1 := Int.le_of_dvd hpos h4
      have hgt2 : (2:ℤ) ^ e < 3 ^ h := by
        have s1 : (2:ℤ) ^ e < 3 ^ e := by
          apply pow_lt_pow_left₀ (by norm_num) (by norm_num) (by omega)
        have s2 : (3:ℤ) ^ e ≤ 3 ^ h := pow_le_pow_right₀ (by norm_num) (by omega)
        linarith
      linarith
  have hdiv := ord_lower L e hL he hdvdZ
  exact ⟨hdiv, Nat.le_of_dvd (by omega) hdiv, hbound⟩

/-- The same statement with the second height `J = L + 1` of the obstruction written out. -/
theorem block_bounds_of_gt_e' (C e h out L J : ℕ) (he : 1 ≤ e) (hL : 1 ≤ L) (hJ : L = J - 1)
    (hJ1 : 1 ≤ J) (hLdvd : 3 ^ L ∣ C + 1) (hLexact : ¬ (3 ^ (L + 1) ∣ C + 1)) (hgt : e < h)
    (hrun : block e h C = some out) :
    2 * 3 ^ (J - 2) ∣ e ∧ 2 * 3 ^ (J - 2) ≤ e ∧ 2 ^ (e + 1) ≤ out + 1 := by
  have h1 : J - 2 = L - 1 := by omega
  rw [h1]
  exact block_bounds_of_gt_e C e h out L he hL hLdvd hLexact hgt hrun

/-- The output bound of the long block in subtracted form. -/
theorem block_ge_of_gt_e (C e h out L : ℕ) (he : 1 ≤ e) (hL : 1 ≤ L)
    (hLdvd : 3 ^ L ∣ C + 1) (hLexact : ¬ (3 ^ (L + 1) ∣ C + 1)) (hgt : e < h)
    (hrun : block e h C = some out) : 2 ^ (e + 1) - 1 ≤ out := by
  have := (block_bounds_of_gt_e C e h out L he hL hLdvd hLexact hgt hrun).2.2
  omega

/-- Combined form: for every admissible block with `e ≥ 1` and `ν₃(C+1) = L ≥ 1`, either the
block is short and the output has not come back below `C`, or the doubling run has length at
least `2·3^(L-1)` and the output is at least `2^(e+1) - 1`. -/
theorem inverse_block_dichotomy (C e h out L : ℕ) (hC : 3 ≤ C) (he : 1 ≤ e) (hL : 1 ≤ L)
    (hLdvd : 3 ^ L ∣ C + 1) (hLexact : ¬ (3 ^ (L + 1) ∣ C + 1))
    (hrun : block e h C = some out) :
    (h ≤ e ∧ C ≤ out) ∨ (e < h ∧ 2 * 3 ^ (L - 1) ≤ e ∧ 2 ^ (e + 1) - 1 ≤ out) := by
  rcases le_or_gt h e with hc | hc
  · exact Or.inl ⟨hc, block_ge_of_le_e C e h out hC he hc hrun⟩
  · refine Or.inr ⟨hc, ?_, ?_⟩
    · exact (block_bounds_of_gt_e C e h out L he hL hLdvd hLexact hc hrun).2.1
    · exact block_ge_of_gt_e C e h out L he hL hLdvd hLexact hc hrun

/-! ## Cross-check of the block against its closed form -/

example : block 2 4 20 = some 15 := by decide
example : block 2 2 20 = some 35 := by decide
example : block 1 0 5 = some 10 := by decide
example : block 3 1 5 = none := by decide
example : block 2 3 20 = some 23 := by decide
example : block 2 5 20 = none := by decide
example : block 1 1 11 = none := by decide
example : block 4 2 8 = none := by decide
example : block 2 1 2 = some 5 := by decide
example : block 4 1 5 = some 53 := by decide
example : block 6 3 7 = none := by decide
example : block 2 4 101 = some 79 := by decide

#print axioms block_ge_of_le_e
#print axioms block_bounds_of_gt_e
#print axioms block_bounds_of_gt_e'
#print axioms block_ge_of_gt_e
#print axioms inverse_block_dichotomy
#print axioms block_isSome_iff
#print axioms block_isSome_iff_le_v3
#print axioms irun_spec
#print axioms istep_spec

end TriplingInverseBlockBound
end CollatzConjecture
