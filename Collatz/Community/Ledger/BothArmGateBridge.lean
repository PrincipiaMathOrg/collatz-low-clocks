import Mathlib
import Collatz.Community.Ledger.BothArmCore
import Collatz.Community.Ledger.SparseParityWords

/-!
# Both-arm gate bridge: from `Z_j` to the `Z₀` tail check

Bridge between the forward upper contact `T^μ y_u = Z_j` and the finite
gate check landed in `BothArmCore`.  The landed check enumerates
representatives `s < 9`, which does not cover all block residues for
`a ≥ 5` (straight) resp. `a ≥ 7` (crossed): `Z₀ = 101 + 1458k`,
`k = 3^H m`, modulo `16 * 3^(a+4)` takes `3^(a-2-H)` values.  This file
therefore proves stronger checks with `s < 3^(a-2)` (straight) resp.
`s < 3^(a-4)` (crossed), which do cover every residue, and the tail
exclusion lemmas:

* straight: `y % 1296 ≠ 89` for a tail word with `a ≤ 7` inverse-odd
  and `e ≤ 3` doubling steps, `(a, e) ≠ (2, 1)`, from `Z₀ = 101+1458k`,
  `k = 3^H m`, `H ∈ {0, 3}`, `k % 8 = 5` (so `Z₀ % 16 = 15`);
* crossed: `y % 144 ≠ 10` for `a ≤ 9`, `e ≤ 1`.

Plus `revWord_append`, the pure-prefix strip `I^j : Z_j ↦ Z₀`, and a
definedness-transfer version of `revWord_modEq`.
-/

open CollatzConjecture.BothArmGateCheck
open CollatzConjecture.SparseBallot (shortcutWord shortcutWord_length shortcutWord_count)

namespace CollatzConjecture.BothArmGateBridge

theorem count_true_add_count_false (w : List Bool) :
    w.count true + w.count false = w.length := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    cases b <;> simp [List.count_cons] <;> omega

theorem mem_wordsOfLength {w : List Bool} {n : ℕ} :
    w ∈ wordsOfLength n ↔ w.length = n := by
  induction n generalizing w with
  | zero =>
    simp [wordsOfLength, List.length_eq_zero_iff]
  | succ n ih =>
    simp only [wordsOfLength, List.mem_flatMap, List.mem_cons,
      List.mem_singleton, List.not_mem_nil, or_false]
    constructor
    · rintro ⟨v, hv, rfl | rfl⟩ <;> simp [ih.mp hv]
    · intro h
      cases w with
      | nil => simp at h
      | cons b v =>
        refine ⟨v, ih.mpr ?_, ?_⟩
        · simp at h; omega
        · cases b <;> simp

theorem revWord_append (w₁ w₂ : List Bool) (x : ℕ) :
    revWord (w₁ ++ w₂) x = (revWord w₁ x).bind (revWord w₂) := by
  induction w₁ generalizing x with
  | nil => simp [revWord_nil]
  | cons b w₁ ih =>
    rw [List.cons_append, revWord_cons, revWord_cons]
    cases revStep b x with
    | none => rfl
    | some x' => exact ih x'

/-- Definedness transfer + congruence: if `x ≡ x' [MOD B * 3^(#I)]` and
the word is defined at `x`, it is defined at `x'` with congruent
endpoint.  (Strengthens `revWord_modEq`, which assumes both defined.) -/
theorem revWord_modEq' {B : ℕ} {w : List Bool} {x x' y : ℕ}
    (h : x ≡ x' [MOD B * 3 ^ (w.count true)])
    (hy : revWord w x = some y) :
    ∃ y', revWord w x' = some y' ∧ y ≡ y' [MOD B] := by
  induction w generalizing x x' with
  | nil =>
    simp [revWord] at hy
    exact ⟨x', by simp [revWord], by subst hy; simpa using h⟩
  | cons b w ih =>
    rw [revWord_cons] at hy
    cases b with
    | false =>
      simp [revStep] at hy
      have hcount : (false :: w).count true = w.count true := by simp
      rw [hcount] at h
      obtain ⟨y', hy', hmod⟩ := ih (Nat.ModEq.mul_left 2 h) hy
      exact ⟨y', by rw [revWord_cons]; simp [revStep, hy'], hmod⟩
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
      obtain ⟨q, hq⟩ : ∃ q, x = 3 * q + 2 := ⟨x / 3, by omega⟩
      obtain ⟨q', hq'⟩ : ∃ q', x' = 3 * q' + 2 := ⟨x' / 3, by omega⟩
      have h1 : (2 * x - 1) / 3 = 2 * q + 1 := by omega
      have h2 : (2 * x' - 1) / 3 = 2 * q' + 1 := by omega
      have hqq : 2 * q + 1 ≡ 2 * q' + 1 [MOD B * 3 ^ (w.count true)] := by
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
            have hcast : ((B * 3 ^ (w.count true) : ℕ) : ℤ)
                ∣ ((q' - q : ℕ) : ℤ) := by
              rw [Nat.cast_sub hle]
              push_cast
              push_cast at hqq
              exact hqq
            exact_mod_cast hcast
          have hsub : (2 * q' + 1) - (2 * q + 1) = 2 * (q' - q) := by omega
          rw [Nat.modEq_iff_dvd' (by omega), hsub]
          exact dvd_mul_of_dvd_right hdvdNat 2
        · apply Nat.ModEq.symm
          have hdvdNat : B * 3 ^ (w.count true) ∣ q - q' := by
            have hcast : ((B * 3 ^ (w.count true) : ℕ) : ℤ)
                ∣ ((q - q' : ℕ) : ℤ) := by
              rw [Nat.cast_sub hle]
              push_cast
              push_cast at hqq
              exact (neg_sub (q' : ℤ) (q : ℤ)) ▸ dvd_neg.mpr hqq
            exact_mod_cast hcast
          have hsub : (2 * q + 1) - (2 * q' + 1) = 2 * (q - q') := by omega
          rw [Nat.modEq_iff_dvd' (by omega), hsub]
          exact dvd_mul_of_dvd_right hdvdNat 2
      rw [h1] at hy
      obtain ⟨y', hy', hmod⟩ := ih hqq hy
      refine ⟨y', ?_, hmod⟩
      rw [revWord_cons]
      simp [revStep, hx'3, h2, hy']

/-- Stronger straight gate check: `s < 3^(a-2)` covers every residue
class of `Z₀ = 101 + 1458 * 3^H * m` modulo `16 * 3^(a+4)`. -/
def straightCheck2 : Bool :=
  [0, 3].all fun H =>
    (List.range 8).all fun a =>
      (List.range 4).all fun e =>
        if a = 2 ∧ e = 1 then true
        else (wordsOfLength (a + e)).all fun w =>
          if w.count true = a ∧ w.count false = e
          then (List.range (3 ^ (a - 2))).all fun s =>
            match revWord w (crtRep ((101 + 1458 * 3 ^ H * s) % 3 ^ (a + 4)) (a + 4)) with
            | some y => y % 1296 != 89
            | none => true
          else true

/-- Stronger crossed gate check: `s < 3^(a-4)`. -/
def crossedCheck2 : Bool :=
  [0, 3].all fun H =>
    (List.range 10).all fun a =>
      (List.range 2).all fun e =>
        (wordsOfLength (a + e)).all fun w =>
          if w.count true = a ∧ w.count false = e
          then (List.range (3 ^ (a - 4))).all fun s =>
            match revWord w (crtRep ((101 + 1458 * 3 ^ H * s) % 3 ^ (a + 2)) (a + 2)) with
            | some y => y % 144 != 10
            | none => true
          else true

theorem straightCheck2_eq_true : straightCheck2 = true := by decide +kernel

theorem crossedCheck2_eq_true : crossedCheck2 = true := by decide +kernel

theorem straightCheck2_apply {H a e s : ℕ} {w : List Bool} {y : ℕ}
    (hH : H = 0 ∨ H = 3) (ha : a ≤ 7) (he : e ≤ 3)
    (hne : ¬ (a = 2 ∧ e = 1))
    (hct : w.count true = a) (hcf : w.count false = e)
    (hs : s < 3 ^ (a - 2))
    (hy : revWord w (crtRep ((101 + 1458 * 3 ^ H * s) % 3 ^ (a + 4)) (a + 4))
      = some y) :
    y % 1296 ≠ 89 := by
  have hlen : w.length = a + e := by
    have := count_true_add_count_false w
    omega
  have hcheck := straightCheck2_eq_true
  unfold straightCheck2 at hcheck
  rw [List.all_eq_true] at hcheck
  have h1 := hcheck H (by cases hH <;> simp [*])
  rw [List.all_eq_true] at h1
  have h2 := h1 a (List.mem_range.mpr (by omega))
  rw [List.all_eq_true] at h2
  have h3 := h2 e (List.mem_range.mpr (by omega))
  rw [if_neg hne, List.all_eq_true] at h3
  have h4 := h3 w (mem_wordsOfLength.mpr hlen)
  rw [if_pos ⟨hct, hcf⟩, List.all_eq_true] at h4
  have h5 := h4 s (List.mem_range.mpr hs)
  rw [hy] at h5
  simpa using h5

theorem crossedCheck2_apply {H a e s : ℕ} {w : List Bool} {y : ℕ}
    (hH : H = 0 ∨ H = 3) (ha : a ≤ 9) (he : e ≤ 1)
    (hct : w.count true = a) (hcf : w.count false = e)
    (hs : s < 3 ^ (a - 4))
    (hy : revWord w (crtRep ((101 + 1458 * 3 ^ H * s) % 3 ^ (a + 2)) (a + 2))
      = some y) :
    y % 144 ≠ 10 := by
  have hlen : w.length = a + e := by
    have := count_true_add_count_false w
    omega
  have hcheck := crossedCheck2_eq_true
  unfold crossedCheck2 at hcheck
  rw [List.all_eq_true] at hcheck
  have h1 := hcheck H (by cases hH <;> simp [*])
  rw [List.all_eq_true] at h1
  have h2 := h1 a (List.mem_range.mpr (by omega))
  rw [List.all_eq_true] at h2
  have h3 := h2 e (List.mem_range.mpr (by omega))
  rw [List.all_eq_true] at h3
  have h4 := h3 w (mem_wordsOfLength.mpr hlen)
  rw [if_pos ⟨hct, hcf⟩, List.all_eq_true] at h4
  have h5 := h4 s (List.mem_range.mpr hs)
  rw [hy] at h5
  simpa using h5

/-- CRT combine for coprime moduli. -/
theorem modEq_mul_of_coprime {x y m n : ℕ} (hcop : Nat.Coprime m n)
    (hm : x ≡ y [MOD m]) (hn : x ≡ y [MOD n]) : x ≡ y [MOD m * n] := by
  rcases le_total x y with hle | hle
  · rw [Nat.modEq_iff_dvd' hle] at hm hn ⊢
    exact Nat.Coprime.mul_dvd_of_dvd_of_dvd hcop hm hn
  · apply Nat.ModEq.symm
    have hm := hm.symm
    have hn := hn.symm
    rw [Nat.modEq_iff_dvd' hle] at hm hn ⊢
    exact Nat.Coprime.mul_dvd_of_dvd_of_dvd hcop hm hn

theorem coprime_16_pow_three (k : ℕ) : Nat.Coprime 16 (3 ^ k) := by
  apply Nat.Coprime.pow_right
  decide

/-- `Z₀ = 101 + 1458k` with `k % 8 = 5` has `Z₀ % 16 = 15`. -/
theorem z0_mod16 {k : ℕ} (hk : k % 8 = 5) : (101 + 1458 * k) % 16 = 15 := by
  obtain ⟨t, ht⟩ : ∃ t, k = 8 * t + 5 := ⟨k / 8, by omega⟩
  rw [ht]
  omega

/-- Straight tail exclusion from the actual `Z₀ = 101 + 1458k`. -/
theorem straight_tail_excluded {H a e k m : ℕ} {w : List Bool} {y : ℕ}
    (hH : H = 0 ∨ H = 3) (ha : a ≤ 7) (he : e ≤ 3)
    (hne : ¬ (a = 2 ∧ e = 1))
    (hk : k = 3 ^ H * m) (hk8 : k % 8 = 5)
    (hct : w.count true = a) (hcf : w.count false = e)
    (hy : revWord w (101 + 1458 * k) = some y) :
    y % 1296 ≠ 89 := by
  set s := m % 3 ^ (a - 2) with hs_def
  have hs : s < 3 ^ (a - 2) := Nat.mod_lt _ (by positivity)
  obtain ⟨t, ht⟩ : ∃ t, m = s + 3 ^ (a - 2) * t :=
    ⟨m / 3 ^ (a - 2), by
      have h := Nat.div_add_mod m (3 ^ (a - 2))
      rw [hs_def]; omega⟩
  -- congruence modulo `16 * 3^(a+4) = 1296 * 3^a`
  have hmod16 : (101 + 1458 * k)
      ≡ crtRep ((101 + 1458 * 3 ^ H * s) % 3 ^ (a + 4)) (a + 4) [MOD 16] := by
    have h1 : (101 + 1458 * k) % 16 = 15 := z0_mod16 hk8
    have h2 := crtRep_mod16 ((101 + 1458 * 3 ^ H * s) % 3 ^ (a + 4)) (a + 4)
    exact h1.trans h2.symm
  have hmod3 : (101 + 1458 * k)
      ≡ crtRep ((101 + 1458 * 3 ^ H * s) % 3 ^ (a + 4)) (a + 4)
        [MOD 3 ^ (a + 4)] := by
    apply Nat.ModEq.trans _ (crtRep_mod_pow _ _).symm
    apply Nat.ModEq.trans _ (Nat.mod_modEq _ _).symm
    -- `101 + 1458 * 3^H * m ≡ 101 + 1458 * 3^H * s [MOD 3^(a+4)]`
    rw [hk, ht]
    have hdvd : 3 ^ (a + 4) ∣ 1458 * 3 ^ H * (3 ^ (a - 2) * t) := by
      apply dvd_trans (pow_dvd_pow 3 (by omega : a + 4 ≤ 6 + (a - 2)))
      refine ⟨2 * 3 ^ H * t, ?_⟩
      rw [pow_add]
      ring
    have heq : 101 + 1458 * (3 ^ H * (s + 3 ^ (a - 2) * t))
        = (101 + 1458 * 3 ^ H * s) + 1458 * 3 ^ H * (3 ^ (a - 2) * t) := by
      ring
    rw [heq]
    exact ((Nat.modEq_iff_dvd' (Nat.le_add_right _ _)).mpr (by simpa using hdvd)).symm
  have hcong : (101 + 1458 * k)
      ≡ crtRep ((101 + 1458 * 3 ^ H * s) % 3 ^ (a + 4)) (a + 4)
        [MOD 1296 * 3 ^ a] := by
    have h := modEq_mul_of_coprime (coprime_16_pow_three (a + 4)) hmod16 hmod3
    have heq : 16 * 3 ^ (a + 4) = 1296 * 3 ^ a := by
      rw [pow_add]; norm_num; ring
    rwa [heq] at h
  have hcong' : (101 + 1458 * k)
      ≡ crtRep ((101 + 1458 * 3 ^ H * s) % 3 ^ (a + 4)) (a + 4)
        [MOD 1296 * 3 ^ (w.count true)] := by
    rw [hct]; exact hcong
  obtain ⟨y', hy', hmod⟩ := revWord_modEq' hcong' hy
  have hne' := straightCheck2_apply hH ha he hne hct hcf hs hy'
  intro h89
  apply hne'
  have : y % 1296 = y' % 1296 := hmod
  omega

/-- Crossed tail exclusion from the actual `Z₀ = 101 + 1458k`. -/
theorem crossed_tail_excluded {H a e k m : ℕ} {w : List Bool} {y : ℕ}
    (hH : H = 0 ∨ H = 3) (ha : a ≤ 9) (he : e ≤ 1)
    (hk : k = 3 ^ H * m) (hk8 : k % 8 = 5)
    (hct : w.count true = a) (hcf : w.count false = e)
    (hy : revWord w (101 + 1458 * k) = some y) :
    y % 144 ≠ 10 := by
  set s := m % 3 ^ (a - 4) with hs_def
  have hs : s < 3 ^ (a - 4) := Nat.mod_lt _ (by positivity)
  obtain ⟨t, ht⟩ : ∃ t, m = s + 3 ^ (a - 4) * t :=
    ⟨m / 3 ^ (a - 4), by
      have h := Nat.div_add_mod m (3 ^ (a - 4))
      rw [hs_def]; omega⟩
  have hmod16 : (101 + 1458 * k)
      ≡ crtRep ((101 + 1458 * 3 ^ H * s) % 3 ^ (a + 2)) (a + 2) [MOD 16] := by
    have h1 : (101 + 1458 * k) % 16 = 15 := z0_mod16 hk8
    have h2 := crtRep_mod16 ((101 + 1458 * 3 ^ H * s) % 3 ^ (a + 2)) (a + 2)
    exact h1.trans h2.symm
  have hmod3 : (101 + 1458 * k)
      ≡ crtRep ((101 + 1458 * 3 ^ H * s) % 3 ^ (a + 2)) (a + 2)
        [MOD 3 ^ (a + 2)] := by
    apply Nat.ModEq.trans _ (crtRep_mod_pow _ _).symm
    apply Nat.ModEq.trans _ (Nat.mod_modEq _ _).symm
    rw [hk, ht]
    have hdvd : 3 ^ (a + 2) ∣ 1458 * 3 ^ H * (3 ^ (a - 4) * t) := by
      apply dvd_trans (pow_dvd_pow 3 (by omega : a + 2 ≤ 6 + (a - 4)))
      refine ⟨2 * 3 ^ H * t, ?_⟩
      rw [pow_add]
      ring
    have heq : 101 + 1458 * (3 ^ H * (s + 3 ^ (a - 4) * t))
        = (101 + 1458 * 3 ^ H * s) + 1458 * 3 ^ H * (3 ^ (a - 4) * t) := by
      ring
    rw [heq]
    exact ((Nat.modEq_iff_dvd' (Nat.le_add_right _ _)).mpr (by simpa using hdvd)).symm
  have hcong : (101 + 1458 * k)
      ≡ crtRep ((101 + 1458 * 3 ^ H * s) % 3 ^ (a + 2)) (a + 2)
        [MOD 144 * 3 ^ a] := by
    have h := modEq_mul_of_coprime (coprime_16_pow_three (a + 2)) hmod16 hmod3
    have heq : 16 * 3 ^ (a + 2) = 144 * 3 ^ a := by
      rw [pow_add]; norm_num; ring
    rwa [heq] at h
  have hcong' : (101 + 1458 * k)
      ≡ crtRep ((101 + 1458 * 3 ^ H * s) % 3 ^ (a + 2)) (a + 2)
        [MOD 144 * 3 ^ (w.count true)] := by
    rw [hct]; exact hcong
  obtain ⟨y', hy', hmod⟩ := revWord_modEq' hcong' hy
  have hne' := crossedCheck2_apply hH ha he hct hcf hs hy'
  intro h10
  apply hne'
  have : y % 144 = y' % 144 := hmod
  omega

/-- Pure-prefix strip: `I^j` sends `Z_j` to `Z₀` when
`Z_j + 1 = 3^j * t` and `Z₀ + 1 = 2^j * t` with `t ≥ 1`.
(In the block, `t = 3 * 2^(4M+101-j) * u`.) -/
theorem revWord_replicate_true {j t Zj Z0 : ℕ} (ht : 1 ≤ t)
    (hZj : Zj + 1 = 3 ^ j * t) (hZ0 : Z0 + 1 = 2 ^ j * t) :
    revWord (List.replicate j true) Zj = some Z0 := by
  induction j generalizing t Zj Z0 with
  | zero =>
    simp at hZj hZ0
    have : Zj = Z0 := by omega
    simp [revWord_nil, this]
  | succ j ih =>
    rw [List.replicate_succ, revWord_cons]
    have hZj3 : Zj % 3 = 2 := by
      have h : Zj + 1 = 3 * (3 ^ j * t) := by
        rw [hZj, pow_succ]; ring
      have hpos : 1 ≤ 3 ^ j * t := Nat.one_le_iff_ne_zero.mpr (by positivity)
      omega
    have hstep : revStep true Zj = some (3 ^ j * (2 * t) - 1) := by
      simp only [revStep, hZj3, if_true]
      congr 1
      have h : Zj = 3 ^ (j + 1) * t - 1 := by omega
      rw [h]
      have hpos : 1 ≤ 3 ^ (j + 1) * t :=
        Nat.one_le_iff_ne_zero.mpr (by positivity)
      have hpow : (3 : ℕ) ^ (j + 1) = 3 * 3 ^ j := by rw [pow_succ]; ring
      have heq : 2 * (3 ^ (j + 1) * t - 1) - 1 = 3 * (3 ^ j * (2 * t) - 1) := by
        have hA : 3 ^ (j + 1) * t = 3 * (3 ^ j * t) := by
          rw [hpow]; ring
        have hY : 3 ^ j * (2 * t) = 2 * (3 ^ j * t) := by ring
        have hpos2 : 1 ≤ 3 ^ j * t :=
          Nat.one_le_iff_ne_zero.mpr (by positivity)
        omega
      rw [heq]
      exact Nat.mul_div_cancel_left _ (by norm_num)
    rw [hstep]
    simp only [Option.bind_some]
    apply ih (t := 2 * t) (by omega)
    · have hpos : 1 ≤ 3 ^ j * (2 * t) :=
        Nat.one_le_iff_ne_zero.mpr (by positivity)
      omega
    · rw [hZ0, pow_succ]; ring

/-- State C: `(x+1) % 3 = 1` admits no inverse-odd step ever
(doubling preserves the residue). -/
theorem count_true_eq_zero_of_mod_three {w : List Bool} {x y : ℕ}
    (hx : (x + 1) % 3 = 1) (hy : revWord w x = some y) :
    w.count true = 0 := by
  induction w generalizing x with
  | nil => rfl
  | cons b w ih =>
    rw [revWord_cons] at hy
    cases b with
    | true =>
      have : x % 3 ≠ 2 := by omega
      simp [revStep, this] at hy
    | false =>
      simp [revStep] at hy
      have hx' : (2 * x + 1) % 3 = 1 := by omega
      have := ih hx' hy
      simp [this]

/-- No doubling steps left and `(x+1) % 3 = 2`: no inverse-odd step
is possible and the word must be empty. -/
theorem count_true_eq_zero_of_no_false {w : List Bool} {x y : ℕ}
    (hx : (x + 1) % 3 = 2) (hf : w.count false = 0)
    (hy : revWord w x = some y) :
    w.count true = 0 := by
  induction w generalizing x with
  | nil => rfl
  | cons b w ih =>
    rw [revWord_cons] at hy
    cases b with
    | true =>
      have : x % 3 ≠ 2 := by omega
      simp [revStep, this] at hy
    | false => simp at hf

/-- State B: `(x+1) % 9 = 6` with at most one doubling left admits at
most one inverse-odd step. -/
theorem count_true_le_one_of_mod_nine_six {w : List Bool} {x y : ℕ}
    (hx : (x + 1) % 9 = 6) (hf : w.count false ≤ 1)
    (hy : revWord w x = some y) :
    w.count true ≤ 1 := by
  cases w with
  | nil => simp
  | cons b w =>
    rw [revWord_cons] at hy
    cases b with
    | true =>
      have hx3 : x % 3 = 2 := by omega
      simp [revStep, hx3] at hy
      obtain ⟨m, hm⟩ : ∃ m, x + 1 = 9 * m + 6 := ⟨(x + 1) / 9, by omega⟩
      have hstep : (2 * x - 1) / 3 + 1 = 6 * m + 4 := by omega
      have hmod : ((2 * x - 1) / 3 + 1) % 3 = 1 := by omega
      have h0 := count_true_eq_zero_of_mod_three hmod hy
      simp [h0]
    | false =>
      simp [revStep] at hy
      simp at hf
      have hx' : (2 * x + 1) % 3 = 2 := by omega
      have h0 := count_true_eq_zero_of_no_false hx' hf hy
      simp [h0]

/-- State A: `(x+1) % 9 = 8` with at most two doublings left admits at
most one inverse-odd step. -/
theorem count_true_le_one_of_mod_nine_eight {w : List Bool} {x y : ℕ}
    (hx : (x + 1) % 9 = 8) (hf : w.count false ≤ 2)
    (hy : revWord w x = some y) :
    w.count true ≤ 1 := by
  cases w with
  | nil => simp
  | cons b w =>
    rw [revWord_cons] at hy
    cases b with
    | true =>
      have : x % 3 ≠ 2 := by omega
      simp [revStep, this] at hy
    | false =>
      simp [revStep] at hy
      have hx' : (2 * x + 1) % 9 = 6 := by omega
      have hf' : w.count false ≤ 1 := by
        simp at hf ⊢; omega
      have h1 := count_true_le_one_of_mod_nine_six hx' hf' hy
      simpa using h1

/-- Pure prefix: a reverse word from `Zj` with `3^(j+1) ∣ Zj+1`,
`j + a` inverse-odd steps (`a ≥ 1`) and at most three doublings starts
with `j` inverse-odd steps.  (Strip `j`, not `j+1`: a `DD` run before
the `(j+1)`-st `I` is realizable.) -/
theorem pure_prefix {j a : ℕ} {w : List Bool} {Zj y : ℕ}
    (hdvd : 3 ^ (j + 1) ∣ Zj + 1)
    (hct : w.count true = j + a) (ha : 1 ≤ a)
    (hcf : w.count false ≤ 3)
    (hy : revWord w Zj = some y) :
    w.take j = List.replicate j true := by
  have key : ∀ (j : ℕ) (w : List Bool) (Zj : ℕ),
      3 ^ (j + 1) ∣ Zj + 1 → w.count true = j + a →
      w.count false ≤ 3 → revWord w Zj = some y →
      w.take j = List.replicate j true := by
    intro j
    induction j with
    | zero => intro w Zj _ _ _ _; rfl
    | succ j ih =>
      intro w Zj hdvd2 hct hcf hy
      cases w with
      | nil => simp at hct; omega
      | cons b w =>
        rw [revWord_cons] at hy
        cases b with
        | false =>
          simp [revStep] at hy
          have hmod : (2 * Zj + 1) % 9 = 8 := by
            have ⟨m, hm⟩ := hdvd2
            have h9 : (9 : ℕ) ∣ Zj + 1 := by
              apply dvd_trans _ hdvd2
              show (3 : ℕ) ^ 2 ∣ 3 ^ (j + 1 + 1)
              exact pow_dvd_pow 3 (by omega)
            obtain ⟨m, hm⟩ := h9
            omega
          have hf' : w.count false ≤ 2 := by
            simp at hcf ⊢; omega
          have h1 := count_true_le_one_of_mod_nine_eight hmod hf' hy
          simp at hct
          omega
        | true =>
          have hx3 : Zj % 3 = 2 := by
            have ⟨m, hm⟩ := hdvd2
            have hmpos : 1 ≤ m := by
              by_contra h
              interval_cases m <;> simp at hm
            have h3 : Zj + 1 = 3 * (3 ^ (j + 1) * m) := by
              rw [hm, pow_succ]; ring
            have hpos : 1 ≤ 3 ^ (j + 1) * m :=
              Nat.one_le_iff_ne_zero.mpr (by positivity)
            omega
          simp [revStep, hx3] at hy
          have hdvd2' : 3 ^ (j + 1) ∣ (2 * Zj - 1) / 3 + 1 := by
            have ⟨m, hm⟩ := hdvd2
            refine ⟨2 * m, ?_⟩
            have hmpos : 1 ≤ m := by
              by_contra h
              interval_cases m <;> simp at hm
            have hpow : (3 : ℕ) ^ (j + 1 + 1) = 3 * 3 ^ (j + 1) := by
              rw [pow_succ]; ring
            have hZj : Zj + 1 = 3 * (3 ^ (j + 1) * m) := by
              rw [hm, hpow]; ring
            have hR : 3 ^ (j + 1) * (2 * m) = 2 * (3 ^ (j + 1) * m) := by ring
            have hX : 1 ≤ 3 ^ (j + 1) * m :=
              Nat.one_le_iff_ne_zero.mpr (by positivity)
            omega
          have hct' : w.count true = j + a := by
            have h := hct
            simp at h
            omega
          have hcf' : w.count false ≤ 3 := by
            have h := hcf
            simp at h
            omega
          have htake := ih w ((2 * Zj - 1) / 3) hdvd2' hct' hcf' hy
          rw [List.take_succ_cons, htake]
          rfl
  exact key j w Zj hdvd hct hcf hy

/-- Forward contact to reverse word: the reversed parity word of
`μ` shortcut steps from `yu` is a reverse word from
`shortcutStep^[μ] yu` back to `yu`, with `#I = shortcutOddCount μ yu`
and `#D = μ - shortcutOddCount μ yu`. -/
theorem revWord_reverse_shortcutWord (μ yu : ℕ) :
    revWord (shortcutWord μ yu).reverse (shortcutStep^[μ] yu) = some yu := by
  induction μ generalizing yu with
  | zero => simp [shortcutWord, revWord_nil]
  | succ μ ih =>
    have hword : shortcutWord (μ + 1) yu
        = decide (¬ Even yu) :: shortcutWord μ (shortcutStep yu) := rfl
    rw [hword, List.reverse_cons, revWord_append]
    have hiter : shortcutStep^[μ + 1] yu
        = shortcutStep^[μ] (shortcutStep yu) := by
      rw [Function.iterate_succ_apply]
    rw [hiter, ih]
    simp only [Option.bind_some]
    show revWord [decide (¬ Even yu)] (shortcutStep yu) = some yu
    by_cases he : Even yu
    · have hstep : shortcutStep yu = yu / 2 := by simp [shortcutStep, he]
      have hb : decide (¬ Even yu) = false := by simp [he]
      rw [hb]
      obtain ⟨r, hr⟩ := he
      have hfin : 2 * (yu / 2) = yu := by omega
      simp [revWord_cons, revStep, hstep, revWord_nil, hfin]
    · obtain ⟨r, hr⟩ : Odd yu := Nat.not_even_iff_odd.mp he
      have hstep : 2 * shortcutStep yu = 3 * yu + 1 := by
        simp only [shortcutStep, if_neg he]
        omega
      have hb : decide (¬ Even yu) = true := by simp [he]
      rw [hb]
      have hmod : shortcutStep yu % 3 = 2 := by omega
      have hfin : (2 * shortcutStep yu - 1) / 3 = yu := by omega
      simp [revWord_cons, revStep, hmod, revWord_nil, hfin]

theorem count_true_reverse_shortcutWord (μ yu : ℕ) :
    (shortcutWord μ yu).reverse.count true = shortcutOddCount μ yu := by
  rw [List.count_reverse]
  exact shortcutWord_count μ yu

theorem count_false_reverse_shortcutWord (μ yu : ℕ) :
    (shortcutWord μ yu).reverse.count false
      = μ - shortcutOddCount μ yu := by
  have h1 := count_true_add_count_false (shortcutWord μ yu).reverse
  have h2 : (shortcutWord μ yu).reverse.length = μ := by
    rw [List.length_reverse]
    exact shortcutWord_length μ yu
  rw [count_true_reverse_shortcutWord] at h1
  omega

/-- Assembled straight gate exclusion from `Zj`: pure prefix strip
plus `Z₀` tail check.  Here `Zj + 1 = 3^j * t`, `Z₀ + 1 = 2^j * t`
with `3 ∣ t` (so `3^(j+1) ∣ Zj + 1`), `Z₀ = 101 + 1458k`. -/
theorem straight_gate_excluded {j a e H k m t Zj yu : ℕ} {w : List Bool}
    (hH : H = 0 ∨ H = 3) (ha : a ≤ 7) (he : e ≤ 3)
    (hne : ¬ (a = 2 ∧ e = 1)) (ha1 : 1 ≤ a)
    (hk : k = 3 ^ H * m) (hk8 : k % 8 = 5)
    (ht : 1 ≤ t) (h3t : 3 ∣ t)
    (hZj : Zj + 1 = 3 ^ j * t) (hZ0 : (101 + 1458 * k) + 1 = 2 ^ j * t)
    (hct : w.count true = j + a) (hcf : w.count false = e)
    (hy : revWord w Zj = some yu) :
    yu % 1296 ≠ 89 := by
  have hdvd : 3 ^ (j + 1) ∣ Zj + 1 := by
    obtain ⟨t', ht'⟩ := h3t
    refine ⟨t', ?_⟩
    rw [hZj, ht', pow_succ]
    ring
  have htake := pure_prefix hdvd hct ha1 (by omega) hy
  have hsplit : w = List.replicate j true ++ w.drop j := by
    conv_lhs => rw [← List.take_append_drop j w, htake]
  rw [hsplit, revWord_append, revWord_replicate_true ht hZj hZ0] at hy
  simp only [Option.bind_some] at hy
  have hct' : (w.drop j).count true = a := by
    have h := congrArg (List.count true) hsplit
    simp [List.count_append, List.count_replicate] at h
    omega
  have hcf' : (w.drop j).count false = e := by
    have h := congrArg (List.count false) hsplit
    simp [List.count_append, List.count_replicate] at h
    omega
  exact straight_tail_excluded hH ha he hne hk hk8 hct' hcf' hy

/-- Assembled crossed gate exclusion from `Zj`. -/
theorem crossed_gate_excluded {j a e H k m t Zj yu : ℕ} {w : List Bool}
    (hH : H = 0 ∨ H = 3) (ha : a ≤ 9) (he : e ≤ 1) (ha1 : 1 ≤ a)
    (hk : k = 3 ^ H * m) (hk8 : k % 8 = 5)
    (ht : 1 ≤ t) (h3t : 3 ∣ t)
    (hZj : Zj + 1 = 3 ^ j * t) (hZ0 : (101 + 1458 * k) + 1 = 2 ^ j * t)
    (hct : w.count true = j + a) (hcf : w.count false = e)
    (hy : revWord w Zj = some yu) :
    yu % 144 ≠ 10 := by
  have hdvd : 3 ^ (j + 1) ∣ Zj + 1 := by
    obtain ⟨t', ht'⟩ := h3t
    refine ⟨t', ?_⟩
    rw [hZj, ht', pow_succ]
    ring
  have htake := pure_prefix hdvd hct ha1 (by omega) hy
  have hsplit : w = List.replicate j true ++ w.drop j := by
    conv_lhs => rw [← List.take_append_drop j w, htake]
  rw [hsplit, revWord_append, revWord_replicate_true ht hZj hZ0] at hy
  simp only [Option.bind_some] at hy
  have hct' : (w.drop j).count true = a := by
    have h := congrArg (List.count true) hsplit
    simp [List.count_append, List.count_replicate] at h
    omega
  have hcf' : (w.drop j).count false = e := by
    have h := congrArg (List.count false) hsplit
    simp [List.count_append, List.count_replicate] at h
    omega
  exact crossed_tail_excluded hH ha he hk hk8 hct' hcf' hy


end CollatzConjecture.BothArmGateBridge
