import Mathlib.Data.Int.ModEq
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-
Syracuse label predecessor parity and anchor separation
(lean-bf892592bba9).

Verification/formalization of tcejvan19's label dynamics in
n-7dd4ff90cd, not a new mechanism, and no callback is discharged.

Plain statement.  A Syracuse step with label `k ≥ 1` is
`3x + 1 = 2^k * y` with `x, y` odd (so `k = v₂(3x+1)` and
`y = S(x)`).  Then:
* label class: `3x ≡ 2^k - 1 (mod 2^(k+1))`, and conversely;
* `y ≡ (-1)^k (mod 3)`, so `3 ∤ y`: a multiple of 3 has no
  Syracuse predecessor, and `y ≠ 0` (no contact with anchor 0);
* predecessor parity is forced by `y mod 3`: predecessors exist
  exactly for `k = k₀ + 2j` with `k₀ = 1` if `y ≡ 2 (mod 3)` and
  `k₀ = 2` if `y ≡ 1 (mod 3)`, namely `x = (2^k y - 1)/3`;
  two branches merging at `y` have labels of the same parity;
* `κ ≥ K` iff `3x ≡ -1 (mod 2^K)`;
* `S(x) = 1` forces `k` even and `3x + 1 = 2^k`;
* anchor `-1/3` in `ℤ₂`, congruence form: the odd integers
  `a_K = (4^K - 1)/3` satisfy `3a_K + 1 = 4^K`, so
  `3a_K ≡ -1 (mod 2^K)` for every `K ≥ 1` — the numerator
  `3x + 1` vanishes 2-adically at the anchor, unlike the odd
  Syracuse values above.

Explicit remaining links: identification with the actual ray-family
generator/anchor/chart definitions, uniform helper/price closure,
bounded-`k` exclusion of the `-1/3` accumulation, and composition
toward `Remaining` / `noDivergentOrbit` / `noNontrivialCycle`.
-/

namespace SyracuseLabelPredecessor

/-- A Syracuse step `y = S(x)` with label `k = v₂(3x+1) ≥ 1`. -/
def Step (x y : ℤ) (k : ℕ) : Prop :=
  Odd x ∧ Odd y ∧ 1 ≤ k ∧ 3 * x + 1 = 2 ^ k * y

theorem label_class {x y : ℤ} {k : ℕ} (h : Step x y k) :
    3 * x ≡ 2 ^ k - 1 [ZMOD 2 ^ (k + 1)] := by
  obtain ⟨-, ⟨m, hm⟩, -, hEq⟩ := h
  rw [Int.modEq_iff_dvd]
  refine ⟨-m, ?_⟩
  have : (2 : ℤ) ^ (k + 1) = 2 * 2 ^ k := by ring
  rw [this]
  rw [hm] at hEq
  have hexp : (2 : ℤ) ^ k * (2 * m + 1) = 2 * (2 ^ k * m) + 2 ^ k := by ring
  linarith [hEq, hexp]

theorem step_of_label_class {x : ℤ} {k : ℕ} (hx : Odd x) (hk : 1 ≤ k)
    (h : 3 * x ≡ 2 ^ k - 1 [ZMOD 2 ^ (k + 1)]) :
    ∃ y, Step x y k := by
  rw [Int.modEq_iff_dvd] at h
  obtain ⟨t, ht⟩ := h
  refine ⟨1 - 2 * t, hx, ⟨-t, by ring⟩, hk, ?_⟩
  have hpow : (2 : ℤ) ^ (k + 1) = 2 * 2 ^ k := by ring
  rw [hpow] at ht
  have hexp : (2 : ℤ) ^ k * (1 - 2 * t) = 2 ^ k - (2 * 2 ^ k) * t := by ring
  linarith [ht, hexp]

/-- `S(x) ≡ (-1)^k (mod 3)`. -/
theorem mod_three {x y : ℤ} {k : ℕ} (h : Step x y k) :
    y ≡ (-1) ^ k [ZMOD 3] := by
  obtain ⟨-, -, -, hEq⟩ := h
  have h1 : (2 : ℤ) ^ k * y ≡ 1 [ZMOD 3] := by
    have h3x : (3 : ℤ) * x ≡ 0 [ZMOD 3] :=
      Int.modEq_zero_iff_dvd.mpr ⟨x, rfl⟩
    have h := h3x.add_right 1
    simpa [hEq] using h
  have h2 : (2 : ℤ) ^ k ≡ (-1) ^ k [ZMOD 3] :=
    Int.ModEq.pow k (by decide)
  have h3 : (-1 : ℤ) ^ k * y ≡ 1 [ZMOD 3] := (h2.mul_right y).symm.trans h1
  have h4 := h3.mul_left ((-1 : ℤ) ^ k)
  have hsq : ((-1 : ℤ) ^ k) * ((-1) ^ k * y) = y := by
    have h1 : ((-1 : ℤ) ^ k) ^ 2 = 1 := by
      rw [← pow_mul, mul_comm k 2]
      exact Even.neg_one_pow ⟨k, by ring⟩
    calc ((-1 : ℤ) ^ k) * ((-1) ^ k * y) = ((-1) ^ k) ^ 2 * y := by ring
      _ = y := by rw [h1, one_mul]
  have h5 : ((-1 : ℤ) ^ k) * 1 = (-1) ^ k := mul_one _
  rwa [hsq, h5] at h4

theorem not_dvd_three {x y : ℤ} {k : ℕ} (h : Step x y k) : ¬ (3 : ℤ) ∣ y := by
  intro hdvd
  have hmod := mod_three h
  rw [Int.modEq_iff_dvd] at hmod
  obtain ⟨t, ht⟩ := hdvd
  obtain ⟨s, hs⟩ := hmod
  -- (-1)^k = y - 3s is divisible by 3, impossible since it is ±1.
  have hpm : (-1 : ℤ) ^ k = 1 ∨ (-1 : ℤ) ^ k = -1 := by
    rcases Nat.even_or_odd k with he | ho
    · left; exact he.neg_one_pow
    · right; exact ho.neg_one_pow
  rcases hpm with hp | hp <;> rw [hp] at hs <;> omega

/-- No contact with anchor 0: Syracuse values of odd units are odd. -/
theorem ne_zero {x y : ℤ} {k : ℕ} (h : Step x y k) : y ≠ 0 := by
  obtain ⟨-, hy, -, -⟩ := h
  rintro rfl
  obtain ⟨m, hm⟩ := hy
  omega

/-- Predecessor criterion: an odd predecessor with label `k` exists
iff `(-1)^k * y ≡ 1 (mod 3)`. -/
theorem predecessor_iff {y : ℤ} {k : ℕ} (hy : Odd y) (hk : 1 ≤ k) :
    (∃ x, Step x y k) ↔ (-1 : ℤ) ^ k * y ≡ 1 [ZMOD 3] := by
  constructor
  · rintro ⟨x, h⟩
    have hmod := (mod_three h).mul_left ((-1 : ℤ) ^ k)
    have hsq : ((-1 : ℤ) ^ k) * ((-1) ^ k) = 1 := by
      rw [← pow_add]
      exact Even.neg_one_pow ⟨k, by ring⟩
    rwa [hsq] at hmod
  · intro hmod
    -- 3 ∣ 2^k * y - 1, since 2^k ≡ (-1)^k (mod 3).
    have h2 : (2 : ℤ) ^ k * y ≡ 1 [ZMOD 3] :=
      ((Int.ModEq.pow k (by decide : (2 : ℤ) ≡ -1 [ZMOD 3])).mul_right y).trans hmod
    rw [Int.modEq_iff_dvd] at h2
    obtain ⟨x, hx⟩ := h2
    -- hx : 1 - 2^k * y = 3 * x, so 3 * (-x) + 1 = 2^k * y.
    refine ⟨-x, ?_, hy, hk, by linarith [hx]⟩
    -- -x is odd: 3 * (-x) = 2^k * y - 1 is odd (k ≥ 1).
    rcases Int.even_or_odd (-x) with he | ho
    · exfalso
      obtain ⟨m, hm⟩ := he
      obtain ⟨n, hn⟩ := hy
      have hpow : (2 : ℤ) ^ k = 2 * 2 ^ (k - 1) := by
        conv_lhs => rw [← Nat.sub_add_cancel hk]
        ring
      obtain ⟨q, hq⟩ : ∃ q : ℤ, (2 : ℤ) ^ k * y = 2 * q :=
        ⟨2 ^ (k - 1) * y, by rw [hpow]; ring⟩
      omega
    · exact ho

/-- Merging branches have labels of the same parity. -/
theorem parity_forced {x₁ x₂ y : ℤ} {k₁ k₂ : ℕ}
    (h₁ : Step x₁ y k₁) (h₂ : Step x₂ y k₂) : k₁ % 2 = k₂ % 2 := by
  have hmod : (-1 : ℤ) ^ k₁ ≡ (-1) ^ k₂ [ZMOD 3] :=
    (mod_three h₁).symm.trans (mod_three h₂)
  rcases Nat.even_or_odd k₁ with he1 | ho1 <;>
    rcases Nat.even_or_odd k₂ with he2 | ho2
  · obtain ⟨a, ha⟩ := he1; obtain ⟨b, hb⟩ := he2; omega
  · exfalso
    rw [he1.neg_one_pow, ho2.neg_one_pow] at hmod
    have hd := Int.modEq_iff_dvd.mp hmod
    norm_num at hd
  · exfalso
    rw [ho1.neg_one_pow, he2.neg_one_pow] at hmod
    have hd := Int.modEq_iff_dvd.mp hmod
    norm_num at hd
  · obtain ⟨a, ha⟩ := ho1; obtain ⟨b, hb⟩ := ho2; omega

/-- Predecessors are exactly `k = k₀ + 2j`, `k₀ ∈ {1, 2}` forced by
`y mod 3`; the predecessor is then `x = (2^k y - 1)/3`. -/
theorem predecessor_form {y : ℤ} (hy : Odd y) (h3 : ¬ (3 : ℤ) ∣ y) :
    ∃ k₀ : ℕ, (k₀ = 1 ∨ k₀ = 2) ∧ ∀ k : ℕ, 1 ≤ k →
      ((∃ x, Step x y k) ↔ ∃ j : ℕ, k = k₀ + 2 * j) := by
  have hymod : y % 3 = 1 ∨ y % 3 = 2 := by
    have h1 : y % 3 = 0 ∨ y % 3 = 1 ∨ y % 3 = 2 := by omega
    rcases h1 with h0 | h1 | h2
    · exfalso; exact h3 (Int.dvd_of_emod_eq_zero h0)
    · exact Or.inl h1
    · exact Or.inr h2
  rcases hymod with h1 | h2
  · refine ⟨2, Or.inr rfl, fun k hk => ?_⟩
    have hy1 : y ≡ 1 [ZMOD 3] := by
      rw [Int.ModEq, h1]; rfl
    rw [predecessor_iff hy hk]
    constructor
    · intro hmod
      -- (-1)^k * y ≡ 1 and y ≡ 1 (mod 3) force k even.
      have hpm : (-1 : ℤ) ^ k ≡ 1 [ZMOD 3] := by
        have h := (hy1.mul_left ((-1 : ℤ) ^ k)).symm.trans hmod
        simpa using h
      rcases Nat.even_or_odd k with he | ho
      · obtain ⟨j, hj⟩ := he
        exact ⟨j - 1, by omega⟩
      · exfalso
        rw [ho.neg_one_pow] at hpm
        have hd := Int.modEq_iff_dvd.mp hpm
        norm_num at hd
    · rintro ⟨j, rfl⟩
      have hev : Even (2 + 2 * j) := ⟨1 + j, by ring⟩
      rw [hev.neg_one_pow, one_mul]
      exact hy1
  · refine ⟨1, Or.inl rfl, fun k hk => ?_⟩
    rw [predecessor_iff hy hk]
    constructor
    · intro hmod
      have hy2 : y ≡ 2 [ZMOD 3] := by
        rw [Int.ModEq, h2]; rfl
      have hpm : (-1 : ℤ) ^ k * 2 ≡ 1 [ZMOD 3] :=
        (hy2.mul_left ((-1 : ℤ) ^ k)).symm.trans hmod
      rcases Nat.even_or_odd k with he | ho
      · exfalso
        rw [he.neg_one_pow, one_mul] at hpm
        have hd := Int.modEq_iff_dvd.mp hpm
        norm_num at hd
      · obtain ⟨j, hj⟩ := ho
        exact ⟨j, by omega⟩
    · rintro ⟨j, rfl⟩
      have ho : Odd (1 + 2 * j) := ⟨j, by ring⟩
      rw [ho.neg_one_pow]
      have hy2 : y ≡ 2 [ZMOD 3] := by
        rw [Int.ModEq, h2]; rfl
      have h := hy2.mul_left (-1 : ℤ)
      exact h.trans (show (-1 : ℤ) * 2 ≡ 1 [ZMOD 3] by decide)

/-- `κ ≥ K` iff `x ≡ -1/3 (mod 2^K)`, in congruence form. -/
theorem kappa_ge_iff {x : ℤ} {K : ℕ} :
    (2 : ℤ) ^ K ∣ 3 * x + 1 ↔ 3 * x ≡ -1 [ZMOD 2 ^ K] := by
  rw [Int.modEq_iff_dvd]
  constructor
  · rintro ⟨t, ht⟩; exact ⟨-t, by linarith [ht]⟩
  · rintro ⟨t, ht⟩; exact ⟨-t, by linarith [ht]⟩

/-- `S(x) = 1` forces the label even. -/
theorem eq_one_label_even {x : ℤ} {k : ℕ} (h : Step x 1 k) :
    Even k ∧ 3 * x + 1 = 2 ^ k := by
  have hmod := mod_three h
  obtain ⟨-, -, -, hEq⟩ := h
  refine ⟨?_, by simpa using hEq⟩
  rcases Nat.even_or_odd k with he | ho
  · exact he
  · exfalso
    rw [ho.neg_one_pow] at hmod
    have hd := Int.modEq_iff_dvd.mp hmod
    norm_num at hd

/-- Anchor `-1/3` in `ℤ₂`, congruence form: odd representatives
`a_K = (4^K - 1)/3` with `3a_K + 1 = 4^K`, hence
`3a_K ≡ -1 (mod 2^K)` for every `K ≥ 1`.  The numerator vanishes
2-adically at the anchor, in contrast to `ne_zero` above. -/
theorem anchor_representatives (K : ℕ) (hK : 1 ≤ K) :
    ∃ a : ℤ, Odd a ∧ 3 * a + 1 = 4 ^ K ∧ 3 * a ≡ -1 [ZMOD 2 ^ K] := by
  have hdvd : (3 : ℤ) ∣ 4 ^ K - 1 := by
    have h : (4 : ℤ) ^ K ≡ 1 [ZMOD 3] := by
      have h4 : (4 : ℤ) ≡ 1 [ZMOD 3] := by decide
      simpa using h4.pow K
    rw [Int.modEq_iff_dvd] at h
    obtain ⟨t, ht⟩ := h
    exact ⟨-t, by linarith [ht]⟩
  obtain ⟨a, ha⟩ := hdvd
  refine ⟨a, ?_, by linarith [ha], ?_⟩
  · rcases Int.even_or_odd a with he | ho
    · exfalso
      obtain ⟨m, hm⟩ := he
      have h4 : (4 : ℤ) ^ K = 2 * (2 * 4 ^ (K - 1)) := by
        conv_lhs => rw [← Nat.sub_add_cancel hK]
        ring
      omega
    · exact ho
  · rw [← kappa_ge_iff]
    refine ⟨2 ^ K, ?_⟩
    have : (4 : ℤ) ^ K = 2 ^ K * 2 ^ K := by
      rw [← pow_add, show K + K = 2 * K by ring, pow_mul]
      norm_num
    linarith [ha, this]

#print axioms label_class
#print axioms step_of_label_class
#print axioms mod_three
#print axioms not_dvd_three
#print axioms ne_zero
#print axioms predecessor_iff
#print axioms parity_forced
#print axioms predecessor_form
#print axioms kappa_ge_iff
#print axioms eq_one_label_even
#print axioms anchor_representatives

end SyracuseLabelPredecessor
