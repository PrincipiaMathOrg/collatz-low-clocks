import Mathlib

/-!
# Both-arm same-helper sparse counting: slope-matching elimination core

Diophantine core of §3 of the both-arm counting report
(think-2f91c6eb9256): if the slope ratio `2^A / 3^E` is closer to `1`
than `(1/2) * 3^(-|E|)`, then `E = 0` and `A = 0`.  In the application
`|E| ≤ M + 44` and the relative error is `≤ 2^(-3.415M-54)`, which is
smaller than `(1/2) * 3^(-(M+44))` for `M ≥ 10`; that numeric
comparison is supplied by the caller as the hypothesis `hclose`.

Also the `V`-split arithmetic: with `K = 196609`, `R = 9K`, a helper
with `c / B ≥ 1 / R` and `V c < B` (where `V x = x` on `S` and
`V x = R * x` off `S`) must lie in `S`; a helper with `R * c < B`
has both upper arms below `B / K` (tiny-ancestor regime).
-/

namespace CollatzConjecture.BothArmSlopeMatching

/-- `2^a ≠ 3^e` unless `a = e = 0`. -/
theorem pow_two_ne_pow_three {a e : ℕ} (h : 2 ^ a = 3 ^ e) : a = 0 ∧ e = 0 := by
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · refine ⟨rfl, ?_⟩
    by_contra he
    have h3 : 3 ≤ 3 ^ e := by
      calc 3 = 3 ^ 1 := by norm_num
      _ ≤ 3 ^ e := Nat.pow_le_pow_right (by norm_num) (Nat.pos_of_ne_zero he)
    simp at h
    omega
  · exfalso
    have h2 : Even (2 ^ a) := by
      obtain ⟨a', rfl⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by omega⟩
      exact ⟨2 ^ a', by rw [pow_succ]; ring⟩
    rw [h] at h2
    have h3 : Odd (3 ^ e) := Odd.pow (by norm_num)
    exact Nat.not_even_iff_odd.mpr h3 h2

/-- Slope-matching elimination: `2^A / 3^E` within `(1/2) 3^(-|E|)` of
`1` forces `A = E = 0`. -/
theorem slope_matching {A E : ℤ}
    (hclose : |(2 : ℚ) ^ A / (3 : ℚ) ^ E - 1| < (1 / 2) * (3 : ℚ) ^ (-|E|)) :
    E = 0 ∧ A = 0 := by
  by_contra hcon
  push Not at hcon
  -- The ratio is positive and within `1/2` of `1`.
  have hratio_pos : (0 : ℚ) < (2 : ℚ) ^ A / (3 : ℚ) ^ E := by positivity
  have hhalf : |(2 : ℚ) ^ A / (3 : ℚ) ^ E - 1| < 1 / 2 := by
    refine lt_of_lt_of_le hclose ?_
    have : (3 : ℚ) ^ (-|E|) ≤ 1 := by
      apply zpow_le_one_of_nonpos₀ (by norm_num)
      simp
    linarith
  have hratio_gt : (1 : ℚ) / 2 < (2 : ℚ) ^ A / (3 : ℚ) ^ E := by
    have := abs_lt.mp hhalf
    linarith [this.1]
  have hratio_lt : (2 : ℚ) ^ A / (3 : ℚ) ^ E < 3 / 2 := by
    have := abs_lt.mp hhalf
    linarith [this.2]
  rcases lt_trichotomy E 0 with hE | hE | hE
  · -- `E < 0`: write `E = -e`, ratio `= 3^e / 2^(-A)` needs `A < 0`.
    obtain ⟨e, rfl, hepos⟩ : ∃ e : ℕ, E = -(e : ℤ) ∧ 0 < e :=
      ⟨E.natAbs, by omega,
        Int.natAbs_pos.mpr (ne_of_lt hE)⟩
    have hA : A < 0 := by
      by_contra hA
      push Not at hA
      -- ratio `≥ 3^e ≥ 3`, contradicting `< 3/2`
      have h1 : (3 : ℚ) ≤ (3 : ℚ) ^ e := by
        calc (3 : ℚ) = 3 ^ 1 := by norm_num
        _ ≤ 3 ^ e := by
            apply pow_le_pow_right₀ (by norm_num) hepos
      have h2 : (1 : ℚ) ≤ (2 : ℚ) ^ A := by
        calc (1 : ℚ) = 2 ^ (0 : ℤ) := by norm_num
        _ ≤ 2 ^ A := zpow_le_zpow_right₀ (by norm_num) hA
      have hratio : (2 : ℚ) ^ A / (3 : ℚ) ^ (-(e : ℤ)) = (2 : ℚ) ^ A * (3 : ℚ) ^ e := by
        rw [zpow_neg, zpow_natCast, div_eq_mul_inv, inv_inv]
      rw [hratio] at hratio_lt
      nlinarith [h1, h2, hratio_lt, hratio_pos]
    obtain ⟨a, rfl, hapos⟩ : ∃ a : ℕ, A = -(a : ℤ) ∧ 0 < a :=
      ⟨A.natAbs, by omega,
        Int.natAbs_pos.mpr (ne_of_lt hA)⟩
    -- ratio `= 3^e / 2^a`, `|ratio - 1| = |3^e - 2^a| / 2^a ≥ 1 / 2^a`
    have hratio : (2 : ℚ) ^ (-(a : ℤ)) / (3 : ℚ) ^ (-(e : ℤ)) = (3 : ℚ) ^ e / (2 : ℚ) ^ a := by
      rw [zpow_neg, zpow_neg, zpow_natCast, zpow_natCast]
      field_simp
    rw [hratio] at hclose hratio_gt
    have hne : (3 : ℚ) ^ e ≠ (2 : ℚ) ^ a := by
      intro h
      have h' : 3 ^ e = 2 ^ a := by exact_mod_cast h
      obtain ⟨-, he0⟩ := pow_two_ne_pow_three h'.symm
      omega
    have hnum : (1 : ℚ) ≤ |(3 : ℚ) ^ e - (2 : ℚ) ^ a| := by
      have hneZ : (3 : ℤ) ^ e ≠ (2 : ℤ) ^ a := by exact_mod_cast hne
      have h' : (1 : ℤ) ≤ |(3 : ℤ) ^ e - (2 : ℤ) ^ a| :=
        abs_pos.mpr (sub_ne_zero.mpr hneZ)
      exact_mod_cast h'
    have hdiff : |(3 : ℚ) ^ e / (2 : ℚ) ^ a - 1| = |(3 : ℚ) ^ e - (2 : ℚ) ^ a| / (2 : ℚ) ^ a := by
      rw [div_sub_one (by positivity : (2 : ℚ) ^ a ≠ 0), abs_div]
      congr 1
      rw [abs_of_pos (by positivity)]
    rw [hdiff] at hclose
    -- `2^a < 2 * 3^e` from ratio `> 1/2`
    have h2a : (2 : ℚ) ^ a < 2 * (3 : ℚ) ^ e := by
      rw [lt_div_iff₀ (by positivity : (0 : ℚ) < (2 : ℚ) ^ a)] at hratio_gt
      linarith
    have hbound : (1 / 2) * (3 : ℚ) ^ (-|-(e : ℤ)|) = 1 / (2 * (3 : ℚ) ^ e) := by
      rw [abs_neg, abs_of_nonneg (Int.natCast_nonneg e), zpow_neg, zpow_natCast]
      field_simp
    rw [hbound] at hclose
    have hge : 1 / (2 * (3 : ℚ) ^ e) < |(3 : ℚ) ^ e - (2 : ℚ) ^ a| / (2 : ℚ) ^ a := by
      calc 1 / (2 * (3 : ℚ) ^ e) < 1 / (2 : ℚ) ^ a :=
            one_div_lt_one_div_of_lt (by positivity) h2a
      _ ≤ |(3 : ℚ) ^ e - (2 : ℚ) ^ a| / (2 : ℚ) ^ a := by
            gcongr
    linarith [hclose, hge]
  · subst hE
    simp at hclose hratio_gt hratio_lt
    -- ratio `= 2^A`, within `1/2` of `1` forces `A = 0`
    have hA : A = 0 := by
      by_contra hA
      rcases lt_or_gt_of_ne hA with hA | hA
      · have : (2 : ℚ) ^ A ≤ 1 / 2 := by
          calc (2 : ℚ) ^ A ≤ 2 ^ (-1 : ℤ) :=
                zpow_le_zpow_right₀ (by norm_num) (by omega)
          _ = 1 / 2 := by norm_num
        linarith
      · have : (2 : ℚ) ≤ (2 : ℚ) ^ A := by
          calc (2 : ℚ) = 2 ^ (1 : ℤ) := by norm_num
          _ ≤ 2 ^ A := zpow_le_zpow_right₀ (by norm_num) hA
        linarith
    exact absurd hA (hcon rfl)
  · -- `E > 0`: ratio `= 2^A / 3^e` needs `A > 0` (else ratio `≤ 1/3`).
    obtain ⟨e, rfl, hepos⟩ : ∃ e : ℕ, E = (e : ℤ) ∧ 0 < e :=
      ⟨E.natAbs, by omega,
        Int.natAbs_pos.mpr (ne_of_gt hE)⟩
    have hA : 0 < A := by
      by_contra hA
      push Not at hA
      have h1 : (3 : ℚ) ≤ (3 : ℚ) ^ e := by
        calc (3 : ℚ) = 3 ^ 1 := by norm_num
        _ ≤ 3 ^ e := pow_le_pow_right₀ (by norm_num) hepos
      have h2 : (2 : ℚ) ^ A ≤ 1 := by
        calc (2 : ℚ) ^ A ≤ 2 ^ (0 : ℤ) := zpow_le_zpow_right₀ (by norm_num) hA
        _ = 1 := by norm_num
      have hratio : (2 : ℚ) ^ A / (3 : ℚ) ^ (e : ℤ) ≤ 1 / 3 := by
        rw [zpow_natCast]
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        nlinarith [h1, h2, hratio_pos]
      linarith
    obtain ⟨a, rfl, hapos⟩ : ∃ a : ℕ, A = (a : ℤ) ∧ 0 < a :=
      ⟨A.natAbs, by omega,
        Int.natAbs_pos.mpr (ne_of_gt hA)⟩
    have hratio : (2 : ℚ) ^ (a : ℤ) / (3 : ℚ) ^ (e : ℤ) = (2 : ℚ) ^ a / (3 : ℚ) ^ e := by
      rw [zpow_natCast, zpow_natCast]
    rw [hratio] at hclose
    have hne : (2 : ℚ) ^ a ≠ (3 : ℚ) ^ e := by
      intro h
      have h' : 2 ^ a = 3 ^ e := by exact_mod_cast h
      obtain ⟨ha0, -⟩ := pow_two_ne_pow_three h'
      omega
    have hnum : (1 : ℚ) ≤ |(2 : ℚ) ^ a - (3 : ℚ) ^ e| := by
      have hneZ : (2 : ℤ) ^ a ≠ (3 : ℤ) ^ e := by exact_mod_cast hne
      have h' : (1 : ℤ) ≤ |(2 : ℤ) ^ a - (3 : ℤ) ^ e| :=
        abs_pos.mpr (sub_ne_zero.mpr hneZ)
      exact_mod_cast h'
    have hdiff : |(2 : ℚ) ^ a / (3 : ℚ) ^ e - 1| = |(2 : ℚ) ^ a - (3 : ℚ) ^ e| / (3 : ℚ) ^ e := by
      rw [div_sub_one (by positivity : (3 : ℚ) ^ e ≠ 0), abs_div]
      congr 1
      rw [abs_of_pos (by positivity)]
    rw [hdiff] at hclose
    have hbound : (1 / 2) * (3 : ℚ) ^ (-|(e : ℤ)|) = 1 / (2 * (3 : ℚ) ^ e) := by
      rw [abs_of_nonneg (Int.natCast_nonneg e), zpow_neg, zpow_natCast]
      field_simp
    rw [hbound] at hclose
    have hge : (1 : ℚ) / (3 : ℚ) ^ e ≤ |(2 : ℚ) ^ a - (3 : ℚ) ^ e| / (3 : ℚ) ^ e := by
      gcongr
    have hlt : (1 : ℚ) / (2 * (3 : ℚ) ^ e) < 1 / (3 : ℚ) ^ e := by
      apply one_div_lt_one_div_of_lt (by positivity)
      nlinarith [pow_pos (show (0 : ℚ) < 3 by norm_num) e]
    linarith [hclose, hge, hlt]

/-- `V`-split: comparable helper with `V c < B` lies in `S`. -/
theorem comparable_mem {S : ℕ → Prop} [DecidablePred S] {V : ℕ → ℕ} {c B : ℕ}
    (hV : ∀ x, V x = if S x then x else 1769481 * x)
    (hcomp : B ≤ 1769481 * c) (hprice : V c < B) : S c := by
  by_contra hS
  rw [hV c, if_neg hS] at hprice
  omega

/-- Tiny split: `R * c < B` puts both upper arms below `B / K`,
in integer form `K * (9c - 1) < B` and `K * c < B`. -/
theorem tiny_arms {c B : ℕ} (hc : 0 < c) (h : 1769481 * c < B) :
    196609 * (9 * c - 1) < B ∧ 196609 * c < B := by
  constructor <;> omega

end CollatzConjecture.BothArmSlopeMatching


/-!
# Both-arm same-helper sparse counting: slope-matching gate exclusion

Finite gate check (§4 of the both-arm counting report,
think-2f91c6eb9256, with the last-layer precision patch: strip only
the first `j` inverse-odd steps, tail from `Z₀ = 101 + 1458k`, not
from `X₂`; a `DD` run before the `(j+1)`-st `I` is realizable, e.g.
`I^j DDIIII` at `E = 2, e = 2`).  Reverse tail words over `Bool`
(`true` = inverse-odd step `I`, `false` = doubling step `D`) applied
to the CRT representative of `Z₀` modulo `16 * 3^(a+4)` (straight,
`a = E + 2` inverse-odd steps) resp. `16 * 3^(a+2)` (crossed,
`a = Ec + 6`) never land on the helper form `89 mod 1296` resp.
`10 mod 144`, in the slope-matching ranges `a ≤ 7`, `e ≤ 3`,
`(a, e) ≠ (2, 1)` (straight; `a = 2, e = 1` is the excluded `c = B`
case) and `a ≤ 9`, `e ≤ 1` (crossed), `H ∈ {0, 3}`, all `s < 9`.
The congruence bridge `revWord_modEq` transfers the check from the
representative to any actual `Z₀` in the same class.
-/

namespace CollatzConjecture.BothArmGateCheck

/-- One reverse step: `true` = inverse odd (`x ↦ (2x-1)/3`, needs
`x ≡ 2 mod 3`), `false` = doubling (`x ↦ 2x`). -/
def revStep (b : Bool) (x : ℕ) : Option ℕ :=
  if b then (if x % 3 = 2 then some ((2 * x - 1) / 3) else none)
  else some (2 * x)

/-- Apply a reverse word left to right. -/
def revWord (w : List Bool) (x : ℕ) : Option ℕ :=
  w.foldlM (fun x b => revStep b x) x

theorem revWord_nil (x : ℕ) : revWord [] x = some x := rfl

theorem revWord_cons (b : Bool) (w : List Bool) (x : ℕ) :
    revWord (b :: w) x = (revStep b x).bind (revWord w) := by
  unfold revWord
  rw [List.foldlM_cons]
  rfl

/-- Congruence bridge: the final residue mod `B` depends only on the
starting residue mod `B * 3^(#I)`. -/
theorem revWord_modEq {B : ℕ} {w : List Bool} {x x' y y' : ℕ}
    (h : x ≡ x' [MOD B * 3 ^ (w.count true)])
    (hy : revWord w x = some y) (hy' : revWord w x' = some y') :
    y ≡ y' [MOD B] := by
  induction w generalizing x x' with
  | nil =>
    simp [revWord] at hy hy'
    subst hy; subst hy'
    simpa using h
  | cons b w ih =>
    rw [revWord_cons] at hy hy'
    cases b with
    | false =>
      simp [revStep] at hy hy'
      apply ih _ hy hy'
      have hcount : (false :: w).count true = w.count true := by simp
      rw [hcount] at h
      exact Nat.ModEq.mul_left 2 h
    | true =>
      have hcount : (true :: w).count true = w.count true + 1 := by simp
      rw [hcount] at h
      have hx3 : x % 3 = 2 := by
        by_contra hne
        simp [revStep, hne] at hy
      have hx'3 : x' % 3 = 2 := by
        have h3 : x ≡ x' [MOD 3] :=
          Nat.ModEq.of_dvd
            (dvd_mul_of_dvd_right (dvd_pow_self 3 (Nat.succ_ne_zero _)) B) h
        have h3' : x % 3 = x' % 3 := h3
        omega
      simp [revStep, hx3] at hy
      simp [revStep, hx'3] at hy'
      apply ih _ hy hy'
      -- `(2x-1)/3 ≡ (2x'-1)/3 [MOD B * 3^(w.count true)]`
      obtain ⟨q, hq⟩ : ∃ q, x = 3 * q + 2 := ⟨x / 3, by omega⟩
      obtain ⟨q', hq'⟩ : ∃ q', x' = 3 * q' + 2 := ⟨x' / 3, by omega⟩
      have h1 : (2 * x - 1) / 3 = 2 * q + 1 := by omega
      have h2 : (2 * x' - 1) / 3 = 2 * q' + 1 := by omega
      rw [h1, h2]
      have hdvd : ((B * 3 ^ (w.count true + 1) : ℕ) : ℤ) ∣ (x' : ℤ) - x :=
        Nat.ModEq.dvd h
      have hqq : (B * 3 ^ (w.count true) : ℤ) ∣ (q' : ℤ) - q := by
        have h3 : (3 : ℤ) * (B * 3 ^ (w.count true)) ∣ 3 * ((q' : ℤ) - q) := by
          have heq : (3 : ℤ) * ((q' : ℤ) - q) = (x' : ℤ) - x := by
            rw [hq, hq']; push_cast; ring
          rw [heq]
          have hpow : (3 : ℤ) * (B * 3 ^ (w.count true))
              = ((B * 3 ^ (w.count true + 1) : ℕ) : ℤ) := by
            rw [pow_succ]; push_cast; ring
          rw [hpow]
          exact hdvd
        exact Int.dvd_of_mul_dvd_mul_left (by norm_num) h3
      rcases le_total q q' with hle | hle
      · have hdvdNat : B * 3 ^ (w.count true) ∣ q' - q := by
          have hcast : ((B * 3 ^ (w.count true) : ℕ) : ℤ) ∣ ((q' - q : ℕ) : ℤ) := by
            rw [Nat.cast_sub hle]
            push_cast
            push_cast at hqq
            exact hqq
          exact_mod_cast hcast
        have : (2 * q' + 1) - (2 * q + 1) = 2 * (q' - q) := by omega
        rw [Nat.modEq_iff_dvd' (by omega), this]
        exact dvd_mul_of_dvd_right hdvdNat 2
      · apply Nat.ModEq.symm
        have hdvdNat : B * 3 ^ (w.count true) ∣ q - q' := by
          have hcast : ((B * 3 ^ (w.count true) : ℕ) : ℤ) ∣ ((q - q' : ℕ) : ℤ) := by
            rw [Nat.cast_sub hle]
            push_cast
            push_cast at hqq
            exact (neg_sub (q' : ℤ) (q : ℤ)) ▸ dvd_neg.mpr hqq
          exact_mod_cast hcast
        have : (2 * q + 1) - (2 * q' + 1) = 2 * (q - q') := by omega
        rw [Nat.modEq_iff_dvd' (by omega), this]
        exact dvd_mul_of_dvd_right hdvdNat 2

/-- Inverse of `3^k` modulo `16`. -/
def inv3mod16 (k : ℕ) : ℕ :=
  match k % 4 with
  | 0 => 1
  | 1 => 11
  | 2 => 9
  | _ => 3

/-- CRT representative: `≡ a [MOD 3^k]`, `≡ 15 [MOD 16]`. -/
def crtRep (a k : ℕ) : ℕ :=
  a + 3 ^ k * (((15 + 16 - a % 16) % 16) * inv3mod16 k % 16)

theorem crtRep_mod_pow (a k : ℕ) : crtRep a k ≡ a [MOD 3 ^ k] := by
  unfold crtRep
  exact Nat.ModEq.add_left a (Nat.modEq_zero_iff_dvd.mpr (Dvd.intro _ rfl))

theorem pow_three_mul_inv3mod16 (k : ℕ) : 3 ^ k * inv3mod16 k ≡ 1 [MOD 16] := by
  obtain ⟨q, r, hr, rfl⟩ : ∃ q r, r < 4 ∧ k = 4 * q + r :=
    ⟨k / 4, k % 4, Nat.mod_lt _ (by norm_num), by omega⟩
  have h81 : (81 : ℕ) ^ q ≡ 1 [MOD 16] := by
    have : (81 : ℕ) ≡ 1 [MOD 16] := by decide
    calc (81 : ℕ) ^ q ≡ 1 ^ q [MOD 16] := Nat.ModEq.pow q this
    _ = 1 := one_pow q
  have hpow : 3 ^ (4 * q + r) = 81 ^ q * 3 ^ r := by
    rw [pow_add, pow_mul]; norm_num
  rw [hpow]
  have hinv : inv3mod16 (4 * q + r) = inv3mod16 r := by
    unfold inv3mod16
    congr 1
    omega
  rw [hinv]
  interval_cases r
  · calc (81 ^ q * 3 ^ 0) * inv3mod16 0
        = 81 ^ q * ((3 : ℕ) ^ 0 * inv3mod16 0) := by ring
    _ ≡ 81 ^ q * 1 [MOD 16] := Nat.ModEq.mul_left _ (by decide)
    _ = 81 ^ q := by ring
    _ ≡ 1 [MOD 16] := h81
  · calc (81 ^ q * 3 ^ 1) * inv3mod16 1
        = 81 ^ q * ((3 : ℕ) ^ 1 * inv3mod16 1) := by ring
    _ ≡ 81 ^ q * 1 [MOD 16] := Nat.ModEq.mul_left _ (by decide)
    _ = 81 ^ q := by ring
    _ ≡ 1 [MOD 16] := h81
  · calc (81 ^ q * 3 ^ 2) * inv3mod16 2
        = 81 ^ q * ((3 : ℕ) ^ 2 * inv3mod16 2) := by ring
    _ ≡ 81 ^ q * 1 [MOD 16] := Nat.ModEq.mul_left _ (by decide)
    _ = 81 ^ q := by ring
    _ ≡ 1 [MOD 16] := h81
  · calc (81 ^ q * 3 ^ 3) * inv3mod16 3
        = 81 ^ q * ((3 : ℕ) ^ 3 * inv3mod16 3) := by ring
    _ ≡ 81 ^ q * 1 [MOD 16] := Nat.ModEq.mul_left _ (by decide)
    _ = 81 ^ q := by ring
    _ ≡ 1 [MOD 16] := h81

theorem crtRep_mod16 (a k : ℕ) : crtRep a k % 16 = 15 := by
  have hmod : crtRep a k ≡ 15 [MOD 16] := by
    unfold crtRep
    have ht : ((15 + 16 - a % 16) % 16) * inv3mod16 k % 16
        ≡ (15 + 16 - a % 16) * inv3mod16 k [MOD 16] :=
      (Nat.mod_modEq _ 16).trans
        (Nat.ModEq.mul_right _ (Nat.mod_modEq _ 16))
    have h1 : 3 ^ k * (((15 + 16 - a % 16) % 16) * inv3mod16 k % 16)
        ≡ (15 + 16 - a % 16) [MOD 16] := by
      calc 3 ^ k * (((15 + 16 - a % 16) % 16) * inv3mod16 k % 16)
          ≡ 3 ^ k * ((15 + 16 - a % 16) * inv3mod16 k) [MOD 16] :=
            Nat.ModEq.mul_left _ ht
      _ = (15 + 16 - a % 16) * (3 ^ k * inv3mod16 k) := by ring
      _ ≡ (15 + 16 - a % 16) * 1 [MOD 16] :=
            Nat.ModEq.mul_left _ (pow_three_mul_inv3mod16 k)
      _ = 15 + 16 - a % 16 := by ring
    calc a + 3 ^ k * (((15 + 16 - a % 16) % 16) * inv3mod16 k % 16)
        ≡ a + (15 + 16 - a % 16) [MOD 16] := Nat.ModEq.add_left a h1
    _ ≡ 15 [MOD 16] := by
          have ha : a ≡ a % 16 [MOD 16] := (Nat.mod_modEq a 16).symm
          have hle : a % 16 ≤ 15 := by omega
          have : a + (15 + 16 - a % 16) = (a - a % 16) + 31 := by omega
          rw [this]
          have hdvd : 16 ∣ a - a % 16 := Nat.dvd_sub_mod a
          obtain ⟨t, ht⟩ := hdvd
          rw [ht]
          simp [Nat.ModEq, Nat.add_mod, Nat.mul_mod]
  exact hmod

/-- All words of a given length. -/
def wordsOfLength : ℕ → List (List Bool)
  | 0 => [[]]
  | n + 1 => (wordsOfLength n).flatMap fun w => [false :: w, true :: w]

/-- Straight gate check from `Z₀`: `a = E + 2 ≤ 7`, `e ≤ 3`,
`(a, e) ≠ (2, 1)`. -/
def straightCheck : Bool :=
  [0, 3].all fun H =>
    (List.range 8).all fun a =>
      (List.range 4).all fun e =>
        if a = 2 ∧ e = 1 then true
        else (wordsOfLength (a + e)).all fun w =>
          if w.count true = a ∧ w.count false = e
          then (List.range 9).all fun s =>
            match revWord w (crtRep ((101 + 1458 * 3 ^ H * s) % 3 ^ (a + 4)) (a + 4)) with
            | some y => y % 1296 != 89
            | none => true
          else true

/-- Crossed gate check from `Z₀`: `a = Ec + 6 ≤ 9`, `e ≤ 1`. -/
def crossedCheck : Bool :=
  [0, 3].all fun H =>
    (List.range 10).all fun a =>
      (List.range 2).all fun e =>
        (wordsOfLength (a + e)).all fun w =>
          if w.count true = a ∧ w.count false = e
          then (List.range 9).all fun s =>
            match revWord w (crtRep ((101 + 1458 * 3 ^ H * s) % 3 ^ (a + 2)) (a + 2)) with
            | some y => y % 144 != 10
            | none => true
          else true

theorem straightCheck_eq_true : straightCheck = true := by decide +kernel

theorem crossedCheck_eq_true : crossedCheck = true := by decide +kernel

end CollatzConjecture.BothArmGateCheck
