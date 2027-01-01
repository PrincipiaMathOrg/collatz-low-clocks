import Mathlib

/-!
# Effective Ridout-type bound for `2^e σ − k 3^f` from an explicit abc statement

`natRadical` and `NatAt` are copied verbatim (text only) from
`gln/AbcConjecture/NumberFields/Foundations/Statement.lean`.

Main result (`ridout_of_natAt`): if `NatAt ε K` with `K ≥ 1`, `ε ≥ 0`, then for all
`e f : ℕ` and integers `σ k` with `r = 2^e σ − k 3^f` and `r σ k ≠ 0`,
`3^f · X^{−ε} ≤ 6 K |r| |σ|`, where `X = max (|σ| 2^e) (|k| 3^f)`.
Symmetric form: `ridout_of_natAt'`, `2^e · X^{−ε} ≤ 6 K |r| |k|`.
The same with the hypothesis in lsernau/abc-lean `abc_explicit` shape (Mathlib `radical`):
`ridout_of_abcAt`, and instantiated at `ε = 1/(n+1)`, `K = exp (2^2^(12n+89))` from a verbatim copy
`AbcExplicit` of that statement (taken as a hypothesis, nothing imported): `ridout_of_abcExplicit`.

Proof: opposite signs are trivial (`|r| ≥ 3^f`). Same signs give `a + b = c` with `c = X`, `b = |r|`;
dividing by `g = gcd a b` (pieces `2^e s/g`, `t 3^f/g`, `|r|/g`) and using `rad(a/g) ∣ rad a`, `rad(c/g) ∣ rad c`, `rad(b/g) ≤ b/g`
gives `c ≤ K (rad a · rad c · b)^{1+ε}` (the factor `g ≤ g^{1+ε}` is absorbed); then
`rad (2^e s) ≤ 2 s`, `rad (t 3^f) ≤ 3 t`. No `2^α 3^β h` split of the gcd is needed.
-/

namespace CollatzConjecture.Ledger.RidoutOfAbc

open UniqueFactorizationMonoid

def natRadical (m : ℕ) : ℕ := ∏ p ∈ m.primeFactors, p

def NatAt (ε K : ℝ) : Prop :=
  ∀ a b c : ℕ, 0 < a → 0 < b → a.Coprime b → a + b = c → (c : ℝ) ≤ K * (natRadical (a * b * c) : ℝ) ^ (1 + ε)

theorem natRadical_eq_radical (m : ℕ) : natRadical m = radical m :=
  (Nat.radical_eq_prod_primeFactors).symm

theorem radical_le_of_dvd {m n : ℕ} (h : m ∣ n) (hn : n ≠ 0) : radical m ≤ radical n :=
  Nat.le_of_dvd (Nat.radical_pos n) (radical_dvd_radical h hn)

theorem radical_mul_le (m n : ℕ) : radical (m * n) ≤ radical m * radical n :=
  Nat.le_of_dvd (Nat.mul_pos (Nat.radical_pos m) (Nat.radical_pos n)) radical_mul_dvd

theorem radical_prime_pow_mul_le {p : ℕ} (hp : p.Prime) (n s : ℕ) (hs : s ≠ 0) :
    radical (p ^ n * s) ≤ p * s := by
  have h1 : radical (p ^ n) ≤ p := by
    have : radical p = p := by
      rw [Nat.radical_eq_prod_primeFactors, hp.primeFactors, Finset.prod_singleton]
    calc radical (p ^ n) ≤ radical p :=
          Nat.le_of_dvd (Nat.radical_pos p) radical_pow_dvd
      _ = p := this
  have h2 : radical s ≤ s := Nat.radical_le_self_iff.mpr hs
  calc radical (p ^ n * s) ≤ radical (p ^ n) * radical s := radical_mul_le _ _
    _ ≤ p * s := Nat.mul_le_mul h1 h2

/-- abc after removing the gcd: `c ≤ K (rad a · rad c · b)^{1+ε}` for any `a + b = c`. -/
theorem natAt_le {ε K : ℝ} (hε : 0 ≤ ε) (hK : 0 ≤ K) (h : NatAt ε K) {a b c : ℕ}
    (ha : 0 < a) (hb : 0 < b) (habc : a + b = c) :
    (c : ℝ) ≤ K * ((radical a * radical c * b : ℕ) : ℝ) ^ (1 + ε) := by
  set g := Nat.gcd a b with hg
  have hgpos : 0 < g := Nat.gcd_pos_of_pos_left _ ha
  set a' := a / g with ha'def
  set b' := b / g with hb'def
  have hcop : a'.Coprime b' := Nat.coprime_div_gcd_div_gcd hgpos
  have haeq : a = g * a' := (Nat.mul_div_cancel' (Nat.gcd_dvd_left a b)).symm
  have hbeq : b = g * b' := (Nat.mul_div_cancel' (Nat.gcd_dvd_right a b)).symm
  have ha' : 0 < a' := Nat.pos_of_mul_pos_left (haeq ▸ ha)
  have hb' : 0 < b' := Nat.pos_of_mul_pos_left (hbeq ▸ hb)
  clear_value a' b'
  subst habc
  rw [haeq, hbeq]
  have hc : g * a' + g * b' = g * (a' + b') := by ring
  have key := h a' b' (a' + b') ha' hb' hcop rfl
  rw [natRadical_eq_radical] at key
  -- bound the radical of the primitive triple
  have hrad : radical (a' * b' * (a' + b')) ≤ radical (g * a') * radical (g * (a' + b')) * b' := by
    calc radical (a' * b' * (a' + b')) ≤ radical (a' * b') * radical (a' + b') := radical_mul_le _ _
      _ ≤ radical a' * radical b' * radical (a' + b') :=
          Nat.mul_le_mul_right _ (radical_mul_le _ _)
      _ ≤ radical (g * a') * b' * radical (g * (a' + b')) := by
          gcongr
          · exact radical_le_of_dvd (Dvd.intro_left _ rfl) (by positivity)
          · exact Nat.radical_le_self_iff.mpr hb'.ne'
          · exact radical_le_of_dvd (Dvd.intro_left _ rfl) (by positivity)
      _ = _ := by ring
  set M : ℕ := radical (g * a') * radical (g * (a' + b')) * b' with hM
  have hMpos : (0 : ℝ) ≤ M := Nat.cast_nonneg _
  have key2 : ((a' + b' : ℕ) : ℝ) ≤ K * (M : ℝ) ^ (1 + ε) := by
    refine key.trans ?_
    gcongr
  rw [hc]
  have hR : ((radical (g * a') * radical (g * (a' + b')) * (g * b') : ℕ) : ℝ) = (g : ℝ) * M := by
    rw [hM]; push_cast; ring_nf
  rw [hR, Real.mul_rpow (Nat.cast_nonneg _) hMpos]
  have hg1 : (1 : ℝ) ≤ g := by exact_mod_cast hgpos
  have hgg : (g : ℝ) ≤ (g : ℝ) ^ (1 + ε) := by
    calc (g : ℝ) = (g : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ (g : ℝ) ^ (1 + ε) := Real.rpow_le_rpow_of_exponent_le hg1 (by linarith)
  have hKM : 0 ≤ K * (M : ℝ) ^ (1 + ε) := mul_nonneg hK (Real.rpow_nonneg hMpos _)
  push_cast
  calc (g : ℝ) * ((a' : ℝ) + b') ≤ g * (K * (M : ℝ) ^ (1 + ε)) := by
        gcongr; exact_mod_cast key2
    _ ≤ (g : ℝ) ^ (1 + ε) * (K * (M : ℝ) ^ (1 + ε)) := by gcongr
    _ = K * ((g : ℝ) ^ (1 + ε) * (M : ℝ) ^ (1 + ε)) := by ring

/-- Final real-arithmetic step: from `X ≤ K (P u)^{1+ε}` and `Y u ≤ X` get `Y X^{−ε} ≤ K P`. -/
theorem final_step {ε K X P u Y : ℝ} (hε : 0 ≤ ε) (hK : 1 ≤ K) (hX : 1 ≤ X) (hP : 0 ≤ P)
    (hu : 0 < u) (hY : 0 ≤ Y) (hYu : Y * u ≤ X) (hXP : X ≤ K * (P * u) ^ (1 + ε)) :
    Y * X ^ (-ε) ≤ K * P := by
  have hX0 : 0 < X := by linarith
  have hXe : X ^ (-ε) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hX (by linarith)
  have hXe0 : 0 < X ^ (-ε) := Real.rpow_pos_of_pos hX0 _
  have hPu : 0 ≤ P * u := mul_nonneg hP hu.le
  rcases le_or_gt (P * u) X with hle | hlt
  · -- (P u)^{1+ε} = P u (P u)^ε ≤ P u X^ε
    have h1 : (P * u) ^ (1 + ε) ≤ P * u * X ^ ε := by
      rw [Real.rpow_add' hPu (by linarith), Real.rpow_one]
      gcongr
    have h2 : Y * u ≤ K * P * u * X ^ ε := by
      calc Y * u ≤ X := hYu
        _ ≤ K * (P * u) ^ (1 + ε) := hXP
        _ ≤ K * (P * u * X ^ ε) := by gcongr
        _ = K * P * u * X ^ ε := by ring
    have h3 : Y ≤ K * P * X ^ ε := by
      have : Y * u ≤ (K * P * X ^ ε) * u := by linarith [h2]
      exact le_of_mul_le_mul_right this hu
    have hinv : X ^ ε * X ^ (-ε) = 1 := by
      rw [← Real.rpow_add hX0]; simp
    calc Y * X ^ (-ε) ≤ K * P * X ^ ε * X ^ (-ε) := by gcongr
      _ = K * P := by rw [mul_assoc, hinv, mul_one]
  · have hYP : Y ≤ P := by
      have : Y * u < P * u := lt_of_le_of_lt hYu hlt
      exact (lt_of_mul_lt_mul_right this hu.le).le
    calc Y * X ^ (-ε) ≤ Y * 1 := by gcongr
      _ = Y := mul_one Y
      _ ≤ P := hYP
      _ = 1 * P := (one_mul P).symm
      _ ≤ K * P := by gcongr

/-- Same-sign core, in naturals: `c := max (2^e s) (t 3^f) ≤ K (6 s t |2^e s − t 3^f|)^{1+ε}`. -/
theorem same_sign_bound {ε K : ℝ} (hε : 0 ≤ ε) (hK : 0 ≤ K) (h : NatAt ε K) (e f s t : ℕ)
    (hs : 0 < s) (ht : 0 < t) (hne : (2 : ℝ) ^ e * s ≠ t * 3 ^ f) :
    max ((s : ℝ) * 2 ^ e) ((t : ℝ) * 3 ^ f) ≤
      K * (6 * (s : ℝ) * t * |(2 : ℝ) ^ e * s - t * 3 ^ f|) ^ (1 + ε) := by
  have hA : radical (2 ^ e * s) ≤ 2 * s := radical_prime_pow_mul_le Nat.prime_two e s hs.ne'
  have hB : radical (t * 3 ^ f) ≤ 3 * t := by
    rw [mul_comm]; exact radical_prime_pow_mul_le Nat.prime_three f t ht.ne'
  have hAB : ((radical (2 ^ e * s) : ℕ) : ℝ) * ((radical (t * 3 ^ f) : ℕ) : ℝ) ≤ 6 * s * t := by
    have : radical (2 ^ e * s) * radical (t * 3 ^ f) ≤ 2 * s * (3 * t) := Nat.mul_le_mul hA hB
    have h' := (Nat.cast_le (α := ℝ)).mpr this
    simp only [Nat.cast_mul, Nat.cast_ofNat] at h'
    linarith
  have hne' : 2 ^ e * s ≠ t * 3 ^ f := by
    intro hh; apply hne; exact_mod_cast hh
  rcases lt_or_gt_of_ne hne' with hlt | hgt
  · -- a = 2^e s, b = t 3^f − 2^e s, c = t 3^f
    have hb : 0 < t * 3 ^ f - 2 ^ e * s := Nat.sub_pos_of_lt hlt
    have key := natAt_le hε hK h (a := 2 ^ e * s) (b := t * 3 ^ f - 2 ^ e * s) (c := t * 3 ^ f)
      (by positivity) hb (Nat.add_sub_cancel' hlt.le)
    have hltR : (2 : ℝ) ^ e * s < t * 3 ^ f := by exact_mod_cast hlt
    have hmax : max ((s : ℝ) * 2 ^ e) ((t : ℝ) * 3 ^ f) = (t : ℝ) * 3 ^ f :=
      max_eq_right (by linarith)
    have habs : |(2 : ℝ) ^ e * s - t * 3 ^ f| = ((t * 3 ^ f - 2 ^ e * s : ℕ) : ℝ) := by
      rw [Nat.cast_sub hlt.le, abs_sub_comm, abs_of_pos (by linarith)]; push_cast; ring
    rw [hmax, habs]
    have hcast : ((t * 3 ^ f : ℕ) : ℝ) = (t : ℝ) * 3 ^ f := by push_cast; ring
    rw [← hcast]
    refine key.trans ?_
    gcongr
    rw [Nat.cast_mul, Nat.cast_mul]
    exact mul_le_mul_of_nonneg_right hAB (Nat.cast_nonneg _)
  · -- a = t 3^f, b = 2^e s − t 3^f, c = 2^e s
    have hb : 0 < 2 ^ e * s - t * 3 ^ f := Nat.sub_pos_of_lt hgt
    have key := natAt_le hε hK h (a := t * 3 ^ f) (b := 2 ^ e * s - t * 3 ^ f) (c := 2 ^ e * s)
      (by positivity) hb (Nat.add_sub_cancel' hgt.le)
    have hgtR : (t : ℝ) * 3 ^ f < 2 ^ e * s := by exact_mod_cast hgt
    have hmax : max ((s : ℝ) * 2 ^ e) ((t : ℝ) * 3 ^ f) = (s : ℝ) * 2 ^ e :=
      max_eq_left (by linarith)
    have habs : |(2 : ℝ) ^ e * s - t * 3 ^ f| = ((2 ^ e * s - t * 3 ^ f : ℕ) : ℝ) := by
      rw [Nat.cast_sub hgt.le, abs_of_pos (by linarith)]; push_cast; ring
    rw [hmax, habs]
    have hcast : ((2 ^ e * s : ℕ) : ℝ) = (s : ℝ) * 2 ^ e := by push_cast; ring
    rw [← hcast]
    refine key.trans ?_
    gcongr
    rw [Nat.cast_mul, Nat.cast_mul]
    exact mul_le_mul_of_nonneg_right (by linarith [hAB]) (Nat.cast_nonneg _)

/-- The real-variable statement for `σ = ± s`, `k = ± t` with `s, t > 0`; `D` is `|r|`. -/
theorem nat_form {ε K : ℝ} (hε : 0 ≤ ε) (hK : 1 ≤ K) (h : NatAt ε K) (e f s t : ℕ)
    (hs : 0 < s) (ht : 0 < t) (D : ℝ) (hD : 0 < D)
    (hcases : D = |(2 : ℝ) ^ e * s - t * 3 ^ f| ∨ D = (2 : ℝ) ^ e * s + t * 3 ^ f) :
    (3 : ℝ) ^ f * (max ((s : ℝ) * 2 ^ e) ((t : ℝ) * 3 ^ f)) ^ (-ε) ≤ 6 * K * D * s ∧
    (2 : ℝ) ^ e * (max ((s : ℝ) * 2 ^ e) ((t : ℝ) * 3 ^ f)) ^ (-ε) ≤ 6 * K * D * t := by
  set X := max ((s : ℝ) * 2 ^ e) ((t : ℝ) * 3 ^ f) with hXdef
  have hs1 : (1 : ℝ) ≤ s := by exact_mod_cast hs
  have ht1 : (1 : ℝ) ≤ t := by exact_mod_cast ht
  have h2 : (1 : ℝ) ≤ 2 ^ e := one_le_pow₀ (by norm_num)
  have h3 : (1 : ℝ) ≤ 3 ^ f := one_le_pow₀ (by norm_num)
  have hX1 : (1 : ℝ) ≤ X := le_max_of_le_left (by nlinarith)
  have hX0 : 0 < X := by linarith
  have hXe : X ^ (-ε) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hX1 (by linarith)
  have hXe0 : 0 < X ^ (-ε) := Real.rpow_pos_of_pos hX0 _
  have htX : (t : ℝ) * 3 ^ f ≤ X := le_max_right _ _
  have hsX : (s : ℝ) * 2 ^ e ≤ X := le_max_left _ _
  rcases hcases with hD' | hD'
  · have hne : (2 : ℝ) ^ e * s ≠ t * 3 ^ f := by
      intro hh; rw [hh, sub_self, abs_zero] at hD'; linarith
    have hb := same_sign_bound hε (by linarith) h e f s t hs ht hne
    rw [← hD'] at hb
    constructor
    · have := final_step (Y := (3 : ℝ) ^ f) (u := (t : ℝ)) (P := 6 * D * s) hε hK hX1
        (by positivity) (by linarith) (by positivity) (by linarith [htX])
        (by convert hb using 3; ring)
      linarith
    · have := final_step (Y := (2 : ℝ) ^ e) (u := (s : ℝ)) (P := 6 * D * t) hε hK hX1
        (by positivity) (by linarith) (by positivity) (by linarith [hsX])
        (by convert hb using 3; ring)
      linarith
  · constructor
    · calc (3 : ℝ) ^ f * X ^ (-ε) ≤ 3 ^ f * 1 := by gcongr
        _ ≤ D := by rw [hD']; nlinarith
        _ ≤ 6 * K * D * s := by
          have : 1 ≤ 6 * K * s := by nlinarith
          nlinarith
    · calc (2 : ℝ) ^ e * X ^ (-ε) ≤ 2 ^ e * 1 := by gcongr
        _ ≤ D := by rw [hD']; nlinarith
        _ ≤ 6 * K * D * t := by
          have : 1 ≤ 6 * K * t := by nlinarith
          nlinarith

theorem ridout_both {ε K : ℝ} (hε : 0 ≤ ε) (hK : 1 ≤ K) (h : NatAt ε K) (e f : ℕ) (σ k : ℤ)
    (hσ : σ ≠ 0) (hk : k ≠ 0) (hr : 2 ^ e * σ - k * 3 ^ f ≠ 0) :
    (3 : ℝ) ^ f * (max (|(σ : ℝ)| * 2 ^ e) (|(k : ℝ)| * 3 ^ f)) ^ (-ε) ≤
      6 * K * |((2 ^ e * σ - k * 3 ^ f : ℤ) : ℝ)| * |(σ : ℝ)| ∧
    (2 : ℝ) ^ e * (max (|(σ : ℝ)| * 2 ^ e) (|(k : ℝ)| * 3 ^ f)) ^ (-ε) ≤
      6 * K * |((2 ^ e * σ - k * 3 ^ f : ℤ) : ℝ)| * |(k : ℝ)| := by
  have hrR : ((2 ^ e * σ - k * 3 ^ f : ℤ) : ℝ) ≠ 0 := by exact_mod_cast hr
  have hD : 0 < |((2 ^ e * σ - k * 3 ^ f : ℤ) : ℝ)| := abs_pos.mpr hrR
  have hs : 0 < σ.natAbs := Int.natAbs_pos.mpr hσ
  have ht : 0 < k.natAbs := Int.natAbs_pos.mpr hk
  have hσabs : |(σ : ℝ)| = (σ.natAbs : ℝ) := by
    rw [Nat.cast_natAbs, Int.cast_abs]
  have hkabs : |(k : ℝ)| = (k.natAbs : ℝ) := by
    rw [Nat.cast_natAbs, Int.cast_abs]
  have hσR : (σ : ℝ) = (σ.natAbs : ℝ) ∨ (σ : ℝ) = -(σ.natAbs : ℝ) := by
    rcases abs_choice (σ : ℝ) with h' | h'
    · left; linarith [hσabs]
    · right; linarith [hσabs]
  have hkR : (k : ℝ) = (k.natAbs : ℝ) ∨ (k : ℝ) = -(k.natAbs : ℝ) := by
    rcases abs_choice (k : ℝ) with h' | h'
    · left; linarith [hkabs]
    · right; linarith [hkabs]
  have hrcast : ((2 ^ e * σ - k * 3 ^ f : ℤ) : ℝ) = (2 : ℝ) ^ e * σ - k * 3 ^ f := by push_cast; ring
  rw [hσabs, hkabs]
  rw [hrcast] at hD ⊢
  generalize σ.natAbs = s at hs hσR ⊢
  generalize k.natAbs = t at ht hkR ⊢
  apply nat_form hε hK h e f s t hs ht _ hD
  have h2 : (0 : ℝ) < 2 ^ e := by positivity
  have h3 : (0 : ℝ) < 3 ^ f := by positivity
  have hs0 : (0 : ℝ) ≤ s := Nat.cast_nonneg _
  have ht0 : (0 : ℝ) ≤ t := Nat.cast_nonneg _
  rcases hσR with hσ' | hσ' <;> rcases hkR with hk' | hk' <;> rw [hσ', hk']
  · left; rfl
  · right
    rw [show (2 : ℝ) ^ e * s - -(t : ℝ) * 3 ^ f = 2 ^ e * s + t * 3 ^ f by ring,
      abs_of_nonneg (by positivity)]
  · right
    rw [show (2 : ℝ) ^ e * -(s : ℝ) - (t : ℝ) * 3 ^ f = -((2 : ℝ) ^ e * s + t * 3 ^ f) by ring,
      abs_neg, abs_of_nonneg (by positivity)]
  · left
    rw [show (2 : ℝ) ^ e * -(s : ℝ) - -(t : ℝ) * 3 ^ f = -((2 : ℝ) ^ e * s - t * 3 ^ f) by ring,
      abs_neg]

/-- **Proposition R-eff** (weak clean form), as stated in `gln-tricks.md` §1a, with `0 ≤ ε`. -/
theorem ridout_of_natAt {ε K : ℝ} (hε : 0 ≤ ε) (hK : 1 ≤ K) (h : NatAt ε K) (e f : ℕ) (σ k : ℤ)
    (hσ : σ ≠ 0) (hk : k ≠ 0) (hr : 2 ^ e * σ - k * 3 ^ f ≠ 0) :
    (3 : ℝ) ^ f * (max (|(σ : ℝ)| * 2 ^ e) (|(k : ℝ)| * 3 ^ f)) ^ (-ε) ≤
      6 * K * |((2 ^ e * σ - k * 3 ^ f : ℤ) : ℝ)| * |(σ : ℝ)| :=
  (ridout_both hε hK h e f σ k hσ hk hr).1

/-- Symmetric form: `2^e X^{−ε} ≤ 6 K |r| |k|`. -/
theorem ridout_of_natAt' {ε K : ℝ} (hε : 0 ≤ ε) (hK : 1 ≤ K) (h : NatAt ε K) (e f : ℕ) (σ k : ℤ)
    (hσ : σ ≠ 0) (hk : k ≠ 0) (hr : 2 ^ e * σ - k * 3 ^ f ≠ 0) :
    (2 : ℝ) ^ e * (max (|(σ : ℝ)| * 2 ^ e) (|(k : ℝ)| * 3 ^ f)) ^ (-ε) ≤
      6 * K * |((2 ^ e * σ - k * 3 ^ f : ℤ) : ℝ)| * |(k : ℝ)| :=
  (ridout_both hε hK h e f σ k hσ hk hr).2

/-! ## Hypothesis in the form of lsernau/abc-lean `abc_explicit` (Mathlib's `radical`) -/

/-- abc at `(ε, K)` with Mathlib's `UniqueFactorizationMonoid.radical`, in the shape of
lsernau/abc-lean `Theorems.abc_explicit` (`src/Theorems/Abc.lean`). -/
def AbcAt (ε K : ℝ) : Prop :=
  ∀ a b c : ℕ, 0 < a → 0 < b → a.Coprime b → a + b = c →
    (c : ℝ) ≤ K * ((radical (a * b * c) : ℕ) : ℝ) ^ (1 + ε)

theorem natAt_iff_abcAt (ε K : ℝ) : NatAt ε K ↔ AbcAt ε K := by
  simp only [NatAt, AbcAt, natRadical_eq_radical]

set_option linter.unusedVariables false in
/-- Verbatim copy (text only) of the statement `Statements.abc_explicit` of lsernau/abc-lean. -/
def AbcExplicit : Prop :=
  ∀ (n : ℕ) {a b c : ℕ} (ha : 0 < a) (hb : 0 < b) (coprime : a.Coprime b)
    (add_eq : a + b = c),
    c ≤ Real.exp (2 ^ 2 ^ (12 * n + 89)) * (radical (a * b * c) : ℕ) ^ (1 + 1 / (n + 1) : ℝ)

theorem abcAt_of_abcExplicit (h : AbcExplicit) (n : ℕ) :
    AbcAt (1 / (n + 1)) (Real.exp (2 ^ 2 ^ (12 * n + 89))) :=
  fun _ _ _ ha hb hc habc => h n ha hb hc habc

/-- **Proposition R-eff** with the hypothesis in `abc_explicit` form. -/
theorem ridout_of_abcAt {ε K : ℝ} (hε : 0 ≤ ε) (hK : 1 ≤ K) (h : AbcAt ε K) (e f : ℕ) (σ k : ℤ)
    (hσ : σ ≠ 0) (hk : k ≠ 0) (hr : 2 ^ e * σ - k * 3 ^ f ≠ 0) :
    (3 : ℝ) ^ f * (max (|(σ : ℝ)| * 2 ^ e) (|(k : ℝ)| * 3 ^ f)) ^ (-ε) ≤
      6 * K * |((2 ^ e * σ - k * 3 ^ f : ℤ) : ℝ)| * |(σ : ℝ)| :=
  ridout_of_natAt hε hK ((natAt_iff_abcAt ε K).mpr h) e f σ k hσ hk hr

theorem ridout_of_abcAt' {ε K : ℝ} (hε : 0 ≤ ε) (hK : 1 ≤ K) (h : AbcAt ε K) (e f : ℕ) (σ k : ℤ)
    (hσ : σ ≠ 0) (hk : k ≠ 0) (hr : 2 ^ e * σ - k * 3 ^ f ≠ 0) :
    (2 : ℝ) ^ e * (max (|(σ : ℝ)| * 2 ^ e) (|(k : ℝ)| * 3 ^ f)) ^ (-ε) ≤
      6 * K * |((2 ^ e * σ - k * 3 ^ f : ℤ) : ℝ)| * |(k : ℝ)| :=
  ridout_of_natAt' hε hK ((natAt_iff_abcAt ε K).mpr h) e f σ k hσ hk hr

/-- **Effective R-eff from `abc_explicit`:** for every `n`, with `ε = 1/(n+1)` and
`K_n = exp (2^2^(12n+89))`, `3^f X^{−1/(n+1)} ≤ 6 K_n |r| |σ|` for all `rσk ≠ 0`. -/
theorem ridout_of_abcExplicit (h : AbcExplicit) (n e f : ℕ) (σ k : ℤ)
    (hσ : σ ≠ 0) (hk : k ≠ 0) (hr : 2 ^ e * σ - k * 3 ^ f ≠ 0) :
    (3 : ℝ) ^ f * (max (|(σ : ℝ)| * 2 ^ e) (|(k : ℝ)| * 3 ^ f)) ^ (-(1 / ((n : ℝ) + 1))) ≤
      6 * Real.exp (2 ^ 2 ^ (12 * n + 89)) * |((2 ^ e * σ - k * 3 ^ f : ℤ) : ℝ)| * |(σ : ℝ)| :=
  ridout_of_abcAt (by positivity) (Real.one_le_exp (by positivity))
    (abcAt_of_abcExplicit h n) e f σ k hσ hk hr

theorem ridout_of_abcExplicit' (h : AbcExplicit) (n e f : ℕ) (σ k : ℤ)
    (hσ : σ ≠ 0) (hk : k ≠ 0) (hr : 2 ^ e * σ - k * 3 ^ f ≠ 0) :
    (2 : ℝ) ^ e * (max (|(σ : ℝ)| * 2 ^ e) (|(k : ℝ)| * 3 ^ f)) ^ (-(1 / ((n : ℝ) + 1))) ≤
      6 * Real.exp (2 ^ 2 ^ (12 * n + 89)) * |((2 ^ e * σ - k * 3 ^ f : ℤ) : ℝ)| * |(k : ℝ)| :=
  ridout_of_abcAt' (by positivity) (Real.one_le_exp (by positivity))
    (abcAt_of_abcExplicit h n) e f σ k hσ hk hr

end CollatzConjecture.Ledger.RidoutOfAbc
