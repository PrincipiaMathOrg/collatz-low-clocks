import Mathlib
import Collatz.Community.Ledger.LockstepStay

/-!
# Pair rigidity (mix-real §2.1, Lemma H′) and the stall lemma (mix-real §1.2, Lemma Z)

Both confirmed by critic-129 (§§2–3).

## (A) Lemma H′
A formal reference path of length `t` from offset `i` is a word `p : ℕ → Step` (only `p 0, …, p (t-1)`
matter) in four step types, with reference constants `u_j = 3^j` at relative level `j`:

| step  | β at level j   | slope | level |
|-------|----------------|-------|-------|
| hold0 | 0              | 1     | j     |
| hold1 | 1 − 3^j        | 3     | j     |
| up    | 1              | 3     | j + 1 |
| down  | −3^{j−1}       | 1     | j − 1 |

`G_t = Σ_{u<t} 2^u 3^{−A_{u+1}} β_{u+1}` (0-indexed steps), `A_u` = number of slope-3 steps among the first `u`.

* `key`: `3^{A_u} G_u = N_u + M_u 3^{j_u}` with explicit integers `N_u ≥ 0 ≥ M_u`
  (`N` collects the slope-3 steps, `M` the hold1/down steps). This gives integrality without the
  "followed by ups" bookkeeping: at `j_t = 0`, `C = 3^A G = N + M ∈ ℤ` (`three_pow_mul_G`).
* `abs_C_le`: `|C| ≤ 3^t − 2^t`.
* `three_mul_abs_C_le`: for `A ≤ E ≤ t`, `E + i ≤ t`: `3·3^{E−A}|C| ≤ (2^t − 1)3^t`.
* `pairD_eq`, `abs_pairD_le`: for two paths from the same `i` ending at level 0 and `E = max(A, A′)`,
  the integer `D = 3^{E−A}C − 3^{E−A′}C′` equals `3^E (G − G′)` and `3|D| ≤ 2(2^t − 1)3^t`,
  i.e. `|3^Ā(G − G′)| ≤ 2(2^t − 1)3^{t−1}`.
* `G_eq_of_dvd`, `G_eq_of_cong` (**Lemma H′(c)**): if `G ≡ G′ mod 2^w` (as an integer congruence on `D`,
  or as `G − G′ ∈ 2^w ℤ_(2)`) and `2(2^t − 1)3^t < 3·2^w` (i.e. `2(2^t−1)3^{t−1} < 2^w`,
  roughly `w ≥ 2.585t − .585`), then `G = G′`.

## (B) Lemma Z (deterministic core)
A chain on `α × ℤ` (level, q): if `q` is even it holds (level fixed, `q ↦ q/2` or `(3q + 1 − u_level)/2`
by the coin), otherwise it moves by an arbitrary `move`. A step is an arrival iff it is a move.
* `stall`: if `2^w ∣ u J − 1` and `2^k ∣ q`, then for `s ≤ min k w` the chain is still at `J` and
  `2^{min k w − s} ∣ q_s`; `no_move`: steps `1..min k w` are holds for every coin string.
* `beta_eq_zero`: the arrival-weighted average `β_t = 2^{−t} Σ_c 1{step t is a move}·ψ(X_t)`
  vanishes for `1 ≤ t ≤ min(k, w)` (any weight ψ, so in particular the even-arrival ψ-weight).
* `stall_three_pow`: the instance `u J = 3^J` with `w = v₂(J) + 2` (J even, via
  `LockstepStay.two_pow_dvd_three_pow_sub_one_iff`).
-/

namespace CollatzConjecture.PairRigidity

/-- The four step types of a formal reference path. -/
inductive Step
  | hold0 | hold1 | up | down
  deriving DecidableEq

namespace Step

/-- Level change. -/
def dj : Step → ℤ
  | hold0 => 0 | hold1 => 0 | up => 1 | down => -1

/-- `1` for slope-3 steps (hold1, up). -/
def a : Step → ℕ
  | hold0 => 0 | hold1 => 1 | up => 1 | down => 0

/-- `1` for hold1 and down steps (the steps carrying a `3^j` term). -/
def b : Step → ℕ
  | hold0 => 0 | hold1 => 1 | up => 0 | down => 1

/-- The increment `β` of a step taken at level `j` (reference constant `u_j = 3^j`). -/
def beta : Step → ℤ → ℚ
  | hold0, _ => 0
  | hold1, j => 1 - (3 : ℚ) ^ j
  | up, _ => 1
  | down, j => -(3 : ℚ) ^ (j - 1)

end Step

open Step

variable (p : ℕ → Step) (i : ℤ)

/-- Level after `u` steps. -/
def lev : ℕ → ℤ
  | 0 => i
  | u + 1 => lev u + (p u).dj

/-- Number of slope-3 steps among the first `u`. -/
def A : ℕ → ℕ
  | 0 => 0
  | u + 1 => A u + (p u).a

/-- Number of hold1/down steps among the first `u`. -/
def B : ℕ → ℕ
  | 0 => 0
  | u + 1 => B u + (p u).b

/-- The reference sum `G_u = Σ_{v<u} 2^v 3^{−A_{v+1}} β_{v+1}`. -/
def G : ℕ → ℚ
  | 0 => 0
  | u + 1 => G u + 2 ^ u * (p u).beta (lev p i u) / 3 ^ A p (u + 1)

/-- Integer part collecting the slope-3 steps. -/
def N : ℕ → ℤ
  | 0 => 0
  | u + 1 => if (p u).a = 1 then 3 * N u + 2 ^ u else N u

/-- Integer coefficient of `3^{j_u}`, collecting the hold1/down steps. -/
def M : ℕ → ℤ
  | 0 => 0
  | u + 1 => if (p u).b = 1 then 3 * M u - 2 ^ u else M u

/-- `C = N + M`, which is `3^A G` once the path is back at level 0. -/
def C (t : ℕ) : ℤ := N p t + M p t

theorem lev_eq (u : ℕ) : lev p i u = i + A p u - B p u := by
  induction u with
  | zero => simp [lev, A, B]
  | succ u ih =>
    simp only [lev, A, B, ih]; push_cast
    cases p u <;> simp [Step.dj, Step.a, Step.b] <;> ring

theorem A_le (u : ℕ) : A p u ≤ u := by
  induction u with
  | zero => simp [A]
  | succ u ih => simp only [A]; cases p u <;> simp [Step.a] <;> omega

theorem B_le (u : ℕ) : B p u ≤ u := by
  induction u with
  | zero => simp [B]
  | succ u ih => simp only [B]; cases p u <;> simp [Step.b] <;> omega

/-- The exact decomposition `3^{A_u} G_u = N_u + M_u 3^{j_u}`. -/
theorem key (u : ℕ) :
    (3 : ℚ) ^ A p u * G p i u = N p u + M p u * (3 : ℚ) ^ lev p i u := by
  induction u with
  | zero => simp [A, G, N, M]
  | succ u ih =>
    have h3 : (3 : ℚ) ^ A p u ≠ 0 := pow_ne_zero _ (by norm_num)
    have h30 : (3 : ℚ) ≠ 0 := by norm_num
    simp only [G, A, N, M, lev]
    cases hp : p u with
    | hold0 =>
      simp [Step.a, Step.b, Step.dj, Step.beta, ih]
    | hold1 =>
      simp only [Step.a, Step.b, Step.dj, Step.beta, ↓reduceIte, add_zero]
      push_cast
      rw [pow_succ, mul_add, mul_div_assoc', mul_div_cancel_left₀ _ (mul_ne_zero h3 h30)]
      linear_combination 3 * ih
    | up =>
      simp only [Step.a, Step.b, Step.dj, Step.beta, ↓reduceIte]
      norm_num
      rw [pow_succ, mul_add, mul_div_assoc', mul_div_cancel_left₀ _ (mul_ne_zero h3 h30),
        zpow_add_one₀ h30]
      linear_combination 3 * ih
    | down =>
      simp only [Step.a, Step.b, Step.dj, Step.beta, ↓reduceIte, add_zero,
        show lev p i u + -1 = lev p i u - 1 by ring]
      norm_num
      have hz : (3 : ℚ) ^ lev p i u = 3 ^ (lev p i u - 1) * 3 := by
        rw [← zpow_add_one₀ h30, sub_add_cancel]
      rw [mul_add, mul_div_assoc', mul_div_cancel_left₀ _ h3]
      rw [hz] at ih
      linear_combination ih

theorem N_nonneg (u : ℕ) : 0 ≤ N p u := by
  induction u with
  | zero => simp [N]
  | succ u ih => simp only [N]; split_ifs <;> positivity

theorem M_nonpos (u : ℕ) : M p u ≤ 0 := by
  induction u with
  | zero => simp [M]
  | succ u ih =>
    simp only [M]; split_ifs
    · have : (0 : ℤ) ≤ 2 ^ u := by positivity
      linarith
    · exact ih

theorem N_le (u : ℕ) : N p u ≤ 3 ^ u - 2 ^ u := by
  induction u with
  | zero => simp [N]
  | succ u ih =>
    have h23 : (2 : ℤ) ^ u ≤ 3 ^ u := pow_le_pow_left₀ (by norm_num) (by norm_num) u
    have h2p : (0 : ℤ) ≤ 2 ^ u := by positivity
    simp only [N]; split_ifs
    · rw [pow_succ, pow_succ]; linarith
    · rw [pow_succ, pow_succ]; linarith

theorem neg_M_le (u : ℕ) : -M p u ≤ 3 ^ u - 2 ^ u := by
  induction u with
  | zero => simp [M]
  | succ u ih =>
    have h23 : (2 : ℤ) ^ u ≤ 3 ^ u := pow_le_pow_left₀ (by norm_num) (by norm_num) u
    have h2p : (0 : ℤ) ≤ 2 ^ u := by positivity
    simp only [M]; split_ifs
    · rw [pow_succ, pow_succ]; linarith
    · rw [pow_succ, pow_succ]; linarith

/-- Finer bound: `N_u ≤ (2^u − 1)·3^{A_u − 1}`. -/
theorem three_mul_N_le (u : ℕ) : 3 * N p u ≤ (2 ^ u - 1) * 3 ^ A p u := by
  induction u with
  | zero => simp [N]
  | succ u ih =>
    have h1 : (1 : ℤ) ≤ 3 ^ A p u := one_le_pow₀ (by norm_num)
    have h2 : (1 : ℤ) ≤ 2 ^ u := one_le_pow₀ (by norm_num)
    have h0 := N_nonneg p u
    simp only [N, A]
    cases p u <;> simp only [Step.a, ↓reduceIte, add_zero, pow_succ] <;> norm_num
    · nlinarith
    · nlinarith
    · nlinarith
    · nlinarith

/-- Finer bound: `−M_u ≤ (2^u − 1)·3^{B_u − 1}`. -/
theorem three_mul_neg_M_le (u : ℕ) : 3 * (-M p u) ≤ (2 ^ u - 1) * 3 ^ B p u := by
  induction u with
  | zero => simp [M]
  | succ u ih =>
    have h1 : (1 : ℤ) ≤ 3 ^ B p u := one_le_pow₀ (by norm_num)
    have h2 : (1 : ℤ) ≤ 2 ^ u := one_le_pow₀ (by norm_num)
    have h0 := M_nonpos p u
    simp only [M, B]
    cases p u <;> simp only [Step.b, ↓reduceIte, add_zero, pow_succ] <;> norm_num
    · nlinarith
    · nlinarith
    · nlinarith
    · nlinarith

/-- **Integrality (Lemma H′(a)).** Back at level 0, `3^A G = C ∈ ℤ`. -/
theorem three_pow_mul_G {t : ℕ} (h0 : lev p i t = 0) :
    (3 : ℚ) ^ A p t * G p i t = C p t := by
  rw [key, h0, C]; push_cast; ring

theorem abs_le_of_nonneg_nonpos {x y m : ℤ} (hx : 0 ≤ x) (hy : y ≤ 0) (hxm : x ≤ m) (hym : -y ≤ m) :
    |x + y| ≤ m := by
  rw [abs_le]; constructor <;> linarith

/-- **Size (Lemma H′(a)).** `|C| ≤ 3^t − 2^t`. -/
theorem abs_C_le (t : ℕ) : |C p t| ≤ 3 ^ t - 2 ^ t :=
  abs_le_of_nonneg_nonpos (N_nonneg p t) (M_nonpos p t) (N_le p t) (neg_M_le p t)

/-- **Weighted size (Lemma H′(b), one path).** For `A ≤ E ≤ t` and `E + i ≤ t`,
`3^{E−A}|C| ≤ (2^t − 1)3^{t−1}`. -/
theorem three_mul_abs_C_le {t E : ℕ} (h0 : lev p i t = 0) (hAE : A p t ≤ E) (hEt : E ≤ t)
    (hEi : (E : ℤ) + i ≤ t) :
    3 * (3 ^ (E - A p t) * |C p t|) ≤ (2 ^ t - 1) * 3 ^ t := by
  have hB : (B p t : ℤ) = A p t + i := by have := lev_eq p i t; omega
  have h2 : (0 : ℤ) ≤ 2 ^ t - 1 := by have : (1 : ℤ) ≤ 2 ^ t := one_le_pow₀ (by norm_num); linarith
  have hpos : (0 : ℤ) < 3 ^ (E - A p t) := by positivity
  have hN : 3 * (3 ^ (E - A p t) * N p t) ≤ (2 ^ t - 1) * 3 ^ t := by
    have := mul_le_mul_of_nonneg_left (three_mul_N_le p t) hpos.le
    calc 3 * (3 ^ (E - A p t) * N p t) = 3 ^ (E - A p t) * (3 * N p t) := by ring
      _ ≤ 3 ^ (E - A p t) * ((2 ^ t - 1) * 3 ^ A p t) := this
      _ = (2 ^ t - 1) * 3 ^ E := by
          rw [show E = E - A p t + A p t by omega, pow_add]; simp only [Nat.sub_add_cancel hAE]; ring
      _ ≤ (2 ^ t - 1) * 3 ^ t :=
          mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) hEt) h2
  have hM : 3 * (3 ^ (E - A p t) * -M p t) ≤ (2 ^ t - 1) * 3 ^ t := by
    have := mul_le_mul_of_nonneg_left (three_mul_neg_M_le p t) hpos.le
    have hle : E - A p t + B p t ≤ t := by omega
    calc 3 * (3 ^ (E - A p t) * -M p t) = 3 ^ (E - A p t) * (3 * -M p t) := by ring
      _ ≤ 3 ^ (E - A p t) * ((2 ^ t - 1) * 3 ^ B p t) := this
      _ = (2 ^ t - 1) * 3 ^ (E - A p t + B p t) := by rw [pow_add]; ring
      _ ≤ (2 ^ t - 1) * 3 ^ t :=
          mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) hle) h2
  have hNn := N_nonneg p t
  have hMn := M_nonpos p t
  have habs : 3 ^ (E - A p t) * |C p t| = |3 ^ (E - A p t) * N p t + 3 ^ (E - A p t) * M p t| := by
    rw [C, ← mul_add, abs_mul, abs_of_pos hpos]
  rw [habs]
  have := abs_le_of_nonneg_nonpos (x := 3 ^ (E - A p t) * N p t) (y := 3 ^ (E - A p t) * M p t)
    (m := 3 ^ (E - A p t) * N p t + 3 ^ (E - A p t) * -M p t) (by positivity)
    (mul_nonpos_of_nonneg_of_nonpos hpos.le hMn) (by nlinarith) (by nlinarith)
  rcases le_total (3 ^ (E - A p t) * N p t) (3 ^ (E - A p t) * -M p t) with h | h
  · have hle : |3 ^ (E - A p t) * N p t + 3 ^ (E - A p t) * M p t| ≤ 3 ^ (E - A p t) * -M p t :=
      abs_le_of_nonneg_nonpos (by positivity) (mul_nonpos_of_nonneg_of_nonpos hpos.le hMn) h (by linarith)
    linarith
  · have hle : |3 ^ (E - A p t) * N p t + 3 ^ (E - A p t) * M p t| ≤ 3 ^ (E - A p t) * N p t :=
      abs_le_of_nonneg_nonpos (by positivity) (mul_nonpos_of_nonneg_of_nonpos hpos.le hMn) le_rfl
        (by linarith)
    linarith

/-- `A + i ≤ t` for a path ending at level 0. -/
theorem A_add_le {t : ℕ} (h0 : lev p i t = 0) : (A p t : ℤ) + i ≤ t := by
  have := lev_eq p i t; have := B_le p t; omega

variable (p' : ℕ → Step)

/-- The pair integer `D = 3^{E−A}C − 3^{E−A′}C′`, `E = max(A, A′)`. -/
def pairD (t : ℕ) : ℤ :=
  3 ^ (max (A p t) (A p' t) - A p t) * C p t - 3 ^ (max (A p t) (A p' t) - A p' t) * C p' t

theorem pairD_eq {t : ℕ} (h0 : lev p i t = 0) (h0' : lev p' i t = 0) :
    (pairD p p' t : ℚ) = (3 : ℚ) ^ max (A p t) (A p' t) * (G p i t - G p' i t) := by
  have e1 := three_pow_mul_G p i h0
  have e2 := three_pow_mul_G p' i h0'
  have s1 : max (A p t) (A p' t) = max (A p t) (A p' t) - A p t + A p t := by omega
  have s2 : max (A p t) (A p' t) = max (A p t) (A p' t) - A p' t + A p' t := by omega
  rw [pairD]; push_cast
  rw [← e1, ← e2, mul_sub]
  congr 1
  · conv_rhs => rw [s1, pow_add]
    ring
  · conv_rhs => rw [s2, pow_add]
    ring

/-- **Lemma H′(b).** `3|3^Ā(G − G′)| ≤ 2(2^t − 1)3^t`, i.e. `|3^Ā(G − G′)| ≤ 2(2^t − 1)3^{t−1}`. -/
theorem abs_pairD_le {t : ℕ} (h0 : lev p i t = 0) (h0' : lev p' i t = 0) :
    3 * |pairD p p' t| ≤ 2 * ((2 ^ t - 1) * 3 ^ t) := by
  have hE : max (A p t) (A p' t) ≤ t := max_le (A_le p t) (A_le p' t)
  have hEi : ((max (A p t) (A p' t) : ℕ) : ℤ) + i ≤ t := by
    rcases le_total (A p t) (A p' t) with h | h
    · rw [max_eq_right h]; exact A_add_le p' i h0'
    · rw [max_eq_left h]; exact A_add_le p i h0
  have b1 := three_mul_abs_C_le p i h0 (le_max_left _ _) hE hEi
  have b2 := three_mul_abs_C_le p' i h0' (le_max_right _ _) hE hEi
  have hp1 : (0 : ℤ) < 3 ^ (max (A p t) (A p' t) - A p t) := by positivity
  have hp2 : (0 : ℤ) < 3 ^ (max (A p t) (A p' t) - A p' t) := by positivity
  have := abs_sub (3 ^ (max (A p t) (A p' t) - A p t) * C p t)
    (3 ^ (max (A p t) (A p' t) - A p' t) * C p' t)
  rw [abs_mul, abs_mul, abs_of_pos hp1, abs_of_pos hp2] at this
  rw [pairD]; linarith

/-- **Lemma H′(c), integer form.** If `2^w ∣ D` and `2(2^t − 1)3^t < 3·2^w`, then `G = G′`. -/
theorem G_eq_of_dvd {t w : ℕ} (h0 : lev p i t = 0) (h0' : lev p' i t = 0)
    (hdvd : (2 : ℤ) ^ w ∣ pairD p p' t) (hw : 2 * ((2 ^ t - 1) * 3 ^ t) < 3 * (2 : ℤ) ^ w) :
    G p i t = G p' i t := by
  have hD : pairD p p' t = 0 := by
    by_contra hne
    have hle := Int.le_of_dvd (abs_pos.2 hne) ((dvd_abs _ _).2 hdvd)
    have := abs_pairD_le p i p' h0 h0'
    linarith
  have := pairD_eq p i p' h0 h0'
  rw [hD] at this; push_cast at this
  have h3 : (3 : ℚ) ^ max (A p t) (A p' t) ≠ 0 := pow_ne_zero _ (by norm_num)
  have := (mul_eq_zero.1 this.symm).resolve_left h3
  linarith

/-- **Lemma H′(c), 2-adic form.** If `G − G′ = 2^w r` with `r ∈ ℤ_(2)` (odd denominator) and
`2(2^t − 1)3^t < 3·2^w`, then `G = G′`. -/
theorem G_eq_of_cong {t w : ℕ} (h0 : lev p i t = 0) (h0' : lev p' i t = 0)
    (hcong : ∃ r : ℚ, G p i t - G p' i t = 2 ^ w * r ∧ Odd r.den)
    (hw : 2 * ((2 ^ t - 1) * 3 ^ t) < 3 * (2 : ℤ) ^ w) :
    G p i t = G p' i t := by
  obtain ⟨r, hr, hodd⟩ := hcong
  apply G_eq_of_dvd p i p' h0 h0' _ hw
  have hq := pairD_eq p i p' h0 h0'
  rw [hr] at hq
  set E := max (A p t) (A p' t)
  have hint : pairD p p' t * (r.den : ℤ) = 3 ^ E * 2 ^ w * r.num := by
    have hden : (r.den : ℚ) ≠ 0 := by exact_mod_cast r.den_nz
    have : (r.num : ℚ) = r * r.den := by rw [Rat.mul_den_eq_num]
    have h : ((pairD p p' t * (r.den : ℤ) : ℤ) : ℚ) = ((3 ^ E * 2 ^ w * r.num : ℤ) : ℚ) := by
      push_cast; rw [hq, this]; ring
    exact_mod_cast h
  have hcop : IsCoprime ((2 : ℤ) ^ w) (r.den : ℤ) := by
    have : Nat.Coprime (2 ^ w) r.den := Nat.Coprime.pow_left w (Nat.coprime_two_left.2 hodd)
    have := Nat.isCoprime_iff_coprime.2 this
    exact_mod_cast this
  exact hcop.dvd_of_dvd_mul_right ⟨3 ^ E * r.num, by rw [hint]; ring⟩

/-! ## (B) Lemma Z: a stall has no arrivals -/

section Stall

variable {α : Type*} (u : α → ℤ) (move : Bool → α × ℤ → α × ℤ)

/-- One step: hold (`q/2` or `(3q + 1 − u)/2` by the coin) if `q` is even, else a move. -/
def chainStep (c : Bool) (x : α × ℤ) : α × ℤ :=
  if Even x.2 then (x.1, if c then (3 * x.2 + 1 - u x.1) / 2 else x.2 / 2) else move c x

/-- The chain driven by the coin string `c`. -/
def chain (c : ℕ → Bool) (x : α × ℤ) : ℕ → α × ℤ
  | 0 => x
  | s + 1 => chainStep u move (c s) (chain c x s)

theorem half_dvd {n : ℕ} {x : ℤ} (h : (2 : ℤ) ^ (n + 1) ∣ x) : (2 : ℤ) ^ n ∣ x / 2 := by
  obtain ⟨y, rfl⟩ := h
  refine ⟨y, ?_⟩
  rw [pow_succ, show (2 : ℤ) ^ n * 2 * y = 2 * (2 ^ n * y) by ring,
    Int.mul_ediv_cancel_left _ (by norm_num)]

/-- **Lemma Z (stall).** At a level `J` with `2^w ∣ u J − 1`, starting from `q` with `2^k ∣ q`,
for `s ≤ min k w` the chain is still at `J` and `2^{min k w − s} ∣ q_s`. -/
theorem stall {w k : ℕ} {J : α} {q : ℤ} (hw : (2 : ℤ) ^ w ∣ u J - 1) (hk : (2 : ℤ) ^ k ∣ q)
    (c : ℕ → Bool) :
    ∀ s ≤ min k w, (chain u move c (J, q) s).1 = J ∧
      (2 : ℤ) ^ (min k w - s) ∣ (chain u move c (J, q) s).2 := by
  intro s
  induction s with
  | zero =>
    intro _
    refine ⟨rfl, ?_⟩
    show (2 : ℤ) ^ (min k w - 0) ∣ q
    simpa using (pow_dvd_pow 2 (min_le_left k w)).trans hk
  | succ s ih =>
    intro hs
    obtain ⟨hJ, hd⟩ := ih (by omega)
    set x := chain u move c (J, q) s with hx
    have hm : min k w - s = (min k w - (s + 1)) + 1 := by omega
    rw [hm] at hd
    have hev : Even x.2 := by
      rw [even_iff_two_dvd]; exact (dvd_pow_self 2 (by omega)).trans hd
    have hstep : chain u move c (J, q) (s + 1) = chainStep u move (c s) x := rfl
    rw [hstep, chainStep, ite_eq_left hev]
    refine ⟨hJ, ?_⟩
    split_ifs
    · apply half_dvd
      have hu : (2 : ℤ) ^ (min k w - (s + 1) + 1) ∣ u x.1 - 1 := by
        rw [hJ]; exact (pow_dvd_pow 2 (by omega)).trans hw
      have : 3 * x.2 + 1 - u x.1 = 3 * x.2 - (u x.1 - 1) := by ring
      rw [this]; exact dvd_sub (dvd_mul_of_dvd_right hd 3) hu
    · exact half_dvd hd

/-- Steps `1, …, min k w` are holds: `q_s` is even for `s < min k w`, for every coin string. -/
theorem no_move {w k : ℕ} {J : α} {q : ℤ} (hw : (2 : ℤ) ^ w ∣ u J - 1) (hk : (2 : ℤ) ^ k ∣ q)
    (c : ℕ → Bool) {s : ℕ} (hs : s < min k w) : Even (chain u move c (J, q) s).2 := by
  obtain ⟨-, hd⟩ := stall u move hw hk c s hs.le
  rw [even_iff_two_dvd]; exact (dvd_pow_self 2 (by omega)).trans hd

/-- Extend a finite coin string by `false`. -/
def ext {t : ℕ} (c : Fin t → Bool) : ℕ → Bool := fun n => if h : n < t then c ⟨n, h⟩ else false

/-- The arrival-weighted average `β_t(x) = 2^{−t} Σ_c 1{step t is a move}·ψ(X_t)`. -/
def beta (ψ : α × ℤ → ℚ) (x : α × ℤ) (t : ℕ) : ℚ :=
  (∑ c : Fin t → Bool,
    if Even (chain u move (ext c) x (t - 1)).2 then 0 else ψ (chain u move (ext c) x t)) / 2 ^ t

/-- **Lemma Z.** `β_t(J, q) = 0` for `1 ≤ t ≤ min(k, w)`. -/
theorem beta_eq_zero {w k : ℕ} {J : α} {q : ℤ} (hw : (2 : ℤ) ^ w ∣ u J - 1)
    (hk : (2 : ℤ) ^ k ∣ q) (ψ : α × ℤ → ℚ) {t : ℕ} (ht1 : 1 ≤ t) (ht : t ≤ min k w) :
    beta u move ψ (J, q) t = 0 := by
  unfold beta
  rw [Finset.sum_eq_zero, zero_div]
  intro c _
  rw [ite_eq_left (no_move u move hw hk (ext c) (by omega))]

end Stall

/-- Lemma Z at `u J = 3^J`: for `J` even, nonzero, and `w = v₂(J) + 2` (so `v₂(3^J − 1) = w`). -/
theorem stall_three_pow (move : Bool → ℕ × ℤ → ℕ × ℤ) {J k : ℕ} (hJ : J ≠ 0) (he : Even J) {q : ℤ}
    (hk : (2 : ℤ) ^ k ∣ q) (c : ℕ → Bool) {s : ℕ} (hs : s < min k (multiplicity 2 J + 2)) :
    Even (chain (fun j => (3 : ℤ) ^ j) move c (J, q) s).2 :=
  no_move (fun j => (3 : ℤ) ^ j) move
    ((LockstepStay.two_pow_dvd_three_pow_sub_one_iff hJ he _).2 le_rfl) hk c hs

end CollatzConjecture.PairRigidity
