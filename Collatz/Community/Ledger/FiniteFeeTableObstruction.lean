import Collatz.Ledger.MixedResiduesMore
import Mathlib

/-!
# No Finite Recursive Affine Cover at Any Finite Fee Table

Lean 4 formalization of the main impossibility theorem (§§1–3) from `@matthewhart`'s note
`n-1a5bf4e843` (*"No finite recursive affine cover at any finite fee table. Perfect subsets
of the uncovered set at two ranks"*), extending the formal obstruction frontier beyond
zero-gate `Merged` cylinders (`LagRuleAndFiniteCoverObstruction.lean`) to **arbitrary finite
lists of cells using arbitrarily long chains of fixed-clock contacts and recursive helper gates
`Q(c) : c ↔ 9c - 1` at ANY finite set of positive rational fees `F`**.

## Main results
1. `labelled_const_le_neg_one`, `labelled_cut_pos`: Exact integer cut theorem for labelled
   affine expressions `Y = y + L X` over `ℤ_{(2)}` and `ℤ_{(3)}`.
2. `crossing_bounds`: Any crossing gate `c = a + λ X` with `λ > 0`, `IsThreeInt (c(7))`,
   and `IsThreeInt ((c(7) - 1) / 9)` satisfies `1 / 7 ≤ λ`, `-7 * λ < a`, and `a ≤ 0`.
3. `base_crossing`: `B₀ = -12 + 16 X` is crossing (`T^5(-12) = -1` while `-109` enters the
   15-element `(-17)` shortcut cycle).
4. `no_finite_recursive_affine_cover`: No finite positive fee table `w : ℕ → ℚ` (`∀ c, w c ∈ F`)
   and finite list of sound recursive affine cells can cover all sufficiently large callers
   `b ≡ 1 (mod 9)`.
-/

namespace CollatzConjecture.FiniteFeeTableObstruction

open Function Classical

set_option maxRecDepth 32000
set_option maxHeartbeats 6000000

/-! ## Section 1: 2-integral and 3-integral rationals -/

def IsTwoInt (q : ℚ) : Prop :=
  ∃ (n : ℤ) (d : ℕ), 0 < d ∧ d % 2 = 1 ∧ q * (d : ℚ) = (n : ℚ)

def IsTwoEven (q : ℚ) : Prop :=
  ∃ (n : ℤ) (d : ℕ), 0 < d ∧ d % 2 = 1 ∧ q * (d : ℚ) = ((2 * n : ℤ) : ℚ)

def IsTwoOdd (q : ℚ) : Prop :=
  ∃ (n : ℤ) (d : ℕ), 0 < d ∧ d % 2 = 1 ∧ q * (d : ℚ) = ((2 * n + 1 : ℤ) : ℚ)

def IsThreeInt (q : ℚ) : Prop :=
  ∃ (n : ℤ) (d : ℕ), 0 < d ∧ d % 3 ≠ 0 ∧ q * (d : ℚ) = (n : ℚ)

theorem isTwoInt_int (z : ℤ) : IsTwoInt (z : ℚ) :=
  ⟨z, 1, by decide, by decide, by simp⟩

theorem isTwoInt_nat (n : ℕ) : IsTwoInt (n : ℚ) :=
  ⟨(n : ℤ), 1, by decide, by decide, by simp⟩

theorem isThreeInt_int (z : ℤ) : IsThreeInt (z : ℚ) :=
  ⟨z, 1, by decide, by decide, by simp⟩

theorem isThreeInt_nat (n : ℕ) : IsThreeInt (n : ℚ) :=
  ⟨(n : ℤ), 1, by decide, by decide, by simp⟩

theorem isTwoEven_to_int {q : ℚ} (h : IsTwoEven q) : IsTwoInt q := by
  obtain ⟨n, d, hd, ho, hq⟩ := h
  exact ⟨2 * n, d, hd, ho, hq⟩

theorem isTwoOdd_to_int {q : ℚ} (h : IsTwoOdd q) : IsTwoInt q := by
  obtain ⟨n, d, hd, ho, hq⟩ := h
  exact ⟨2 * n + 1, d, hd, ho, hq⟩

theorem isTwoEven_not_odd {q : ℚ} (he : IsTwoEven q) (ho : IsTwoOdd q) : False := by
  obtain ⟨n₁, d₁, hd₁, o₁, h₁⟩ := he
  obtain ⟨n₂, d₂, hd₂, o₂, h₂⟩ := ho
  have hq : ((2 * n₁ : ℤ) : ℚ) * (d₂ : ℚ) = ((2 * n₂ + 1 : ℤ) : ℚ) * (d₁ : ℚ) := by
    calc ((2 * n₁ : ℤ) : ℚ) * (d₂ : ℚ)
        = (q * (d₁ : ℚ)) * (d₂ : ℚ) := by rw [h₁]
      _ = (q * (d₂ : ℚ)) * (d₁ : ℚ) := by ring
      _ = ((2 * n₂ + 1 : ℤ) : ℚ) * (d₁ : ℚ) := by rw [h₂]
  have hz : (2 * n₁ : ℤ) * (d₂ : ℤ) = (2 * n₂ + 1 : ℤ) * (d₁ : ℤ) := by exact_mod_cast hq
  have hd₁z : (d₁ : ℤ) % 2 = 1 := by omega
  have hd₂z : (d₂ : ℤ) % 2 = 1 := by omega
  have hmod1 : (2 * n₁ : ℤ) * (d₂ : ℤ) % 2 = 0 := by
    rw [Int.mul_emod]
    have : (2 * n₁ : ℤ) % 2 = 0 := by omega
    rw [this]; simp
  have hmod2 : (2 * n₂ + 1 : ℤ) * (d₁ : ℤ) % 2 = 1 := by
    rw [Int.mul_emod, hd₁z]
    have : (2 * n₂ + 1 : ℤ) % 2 = 1 := by omega
    rw [this]; simp
  omega

theorem isTwoInt_cases {q : ℚ} (h : IsTwoInt q) : IsTwoEven q ∨ IsTwoOdd q := by
  obtain ⟨n, d, hd, ho, hq⟩ := h
  rcases Int.emod_two_eq_zero_or_one n with he | hoo
  · refine Or.inl ⟨n / 2, d, hd, ho, ?_⟩
    rw [hq]; exact_mod_cast (by omega : n = 2 * (n / 2))
  · refine Or.inr ⟨n / 2, d, hd, ho, ?_⟩
    rw [hq]; exact_mod_cast (by omega : n = 2 * (n / 2) + 1)

theorem isTwoInt_sub {p q : ℚ} (hp : IsTwoInt p) (hq : IsTwoInt q) : IsTwoInt (p - q) := by
  obtain ⟨n₁, d₁, hd₁, o₁, h₁⟩ := hp
  obtain ⟨n₂, d₂, hd₂, o₂, h₂⟩ := hq
  refine ⟨n₁ * d₂ - n₂ * d₁, d₁ * d₂, Nat.mul_pos hd₁ hd₂, by rw [Nat.mul_mod, o₁, o₂], ?_⟩
  push_cast
  calc (p - q) * ((d₁ : ℚ) * (d₂ : ℚ))
      = (p * (d₁ : ℚ)) * (d₂ : ℚ) - (q * (d₂ : ℚ)) * (d₁ : ℚ) := by ring
    _ = (n₁ : ℚ) * (d₂ : ℚ) - (n₂ : ℚ) * (d₁ : ℚ) := by rw [h₁, h₂]

theorem isThreeInt_add {p q : ℚ} (hp : IsThreeInt p) (hq : IsThreeInt q) : IsThreeInt (p + q) := by
  obtain ⟨n₁, d₁, hd₁, o₁, h₁⟩ := hp
  obtain ⟨n₂, d₂, hd₂, o₂, h₂⟩ := hq
  refine ⟨n₁ * d₂ + n₂ * d₁, d₁ * d₂, Nat.mul_pos hd₁ hd₂, ?_, ?_⟩
  · rw [Nat.mul_mod]
    rcases (by omega : d₁ % 3 = 1 ∨ d₁ % 3 = 2) with a | a <;>
      rcases (by omega : d₂ % 3 = 1 ∨ d₂ % 3 = 2) with b | b <;> rw [a, b] <;> decide
  · push_cast
    calc (p + q) * ((d₁ : ℚ) * (d₂ : ℚ))
        = (p * (d₁ : ℚ)) * (d₂ : ℚ) + (q * (d₂ : ℚ)) * (d₁ : ℚ) := by ring
      _ = (n₁ : ℚ) * (d₂ : ℚ) + (n₂ : ℚ) * (d₁ : ℚ) := by rw [h₁, h₂]

theorem isThreeInt_sub {p q : ℚ} (hp : IsThreeInt p) (hq : IsThreeInt q) : IsThreeInt (p - q) := by
  obtain ⟨n₁, d₁, hd₁, o₁, h₁⟩ := hp
  obtain ⟨n₂, d₂, hd₂, o₂, h₂⟩ := hq
  refine ⟨n₁ * d₂ - n₂ * d₁, d₁ * d₂, Nat.mul_pos hd₁ hd₂, ?_, ?_⟩
  · rw [Nat.mul_mod]
    rcases (by omega : d₁ % 3 = 1 ∨ d₁ % 3 = 2) with a | a <;>
      rcases (by omega : d₂ % 3 = 1 ∨ d₂ % 3 = 2) with b | b <;> rw [a, b] <;> decide
  · push_cast
    calc (p - q) * ((d₁ : ℚ) * (d₂ : ℚ))
        = (p * (d₁ : ℚ)) * (d₂ : ℚ) - (q * (d₂ : ℚ)) * (d₁ : ℚ) := by ring
      _ = (n₁ : ℚ) * (d₂ : ℚ) - (n₂ : ℚ) * (d₁ : ℚ) := by rw [h₁, h₂]

theorem isThreeInt_mul {p q : ℚ} (hp : IsThreeInt p) (hq : IsThreeInt q) : IsThreeInt (p * q) := by
  obtain ⟨n₁, d₁, hd₁, o₁, h₁⟩ := hp
  obtain ⟨n₂, d₂, hd₂, o₂, h₂⟩ := hq
  refine ⟨n₁ * n₂, d₁ * d₂, Nat.mul_pos hd₁ hd₂, ?_, ?_⟩
  · rw [Nat.mul_mod]
    rcases (by omega : d₁ % 3 = 1 ∨ d₁ % 3 = 2) with a | a <;>
      rcases (by omega : d₂ % 3 = 1 ∨ d₂ % 3 = 2) with b | b <;> rw [a, b] <;> decide
  · push_cast
    calc (p * q) * ((d₁ : ℚ) * (d₂ : ℚ))
        = (p * (d₁ : ℚ)) * (q * (d₂ : ℚ)) := by ring
      _ = (n₁ : ℚ) * (n₂ : ℚ) := by rw [h₁, h₂]

theorem isThreeInt_div_two {q : ℚ} (hq : IsThreeInt q) : IsThreeInt (q / 2) := by
  obtain ⟨n, d, hd, o, h⟩ := hq
  refine ⟨n, 2 * d, by omega, by omega, ?_⟩
  push_cast
  calc (q / 2) * (2 * (d : ℚ)) = q * (d : ℚ) := by ring
    _ = (n : ℚ) := h

theorem isThreeInt_step {b : Bool} {q : ℚ} (hq : IsThreeInt q) :
    IsThreeInt (if b then (3 * q + 1) / 2 else q / 2) := by
  cases b
  · exact isThreeInt_div_two hq
  · exact isThreeInt_div_two (isThreeInt_add (isThreeInt_mul (isThreeInt_int 3) hq) (isThreeInt_int 1))

private theorem int_dvd_three_of_mul_dvd {a b : ℤ} (hb : b % 3 ≠ 0) (hab : (a * b) % 3 = 0) :
    a % 3 = 0 := by
  rw [Int.mul_emod] at hab
  rcases (by omega : b % 3 = 1 ∨ b % 3 = 2) with hb' | hb' <;>
    rcases (by omega : a % 3 = 0 ∨ a % 3 = 1 ∨ a % 3 = 2) with ha' | ha' | ha' <;>
      rw [ha', hb'] at hab
  all_goals first | exact ha' | (exfalso; revert hab; decide)

theorem isThreeInt_eq_int_of_pow3 {q : ℚ} (hq : IsThreeInt q) :
    ∀ (k : ℕ) (z : ℤ), q * ((3 ^ k : ℕ) : ℚ) = (z : ℚ) → ∃ m : ℤ, q = (m : ℚ) := by
  intro k
  induction k with
  | zero =>
    intro z hz
    simp only [pow_zero, Nat.cast_one, mul_one] at hz
    exact ⟨z, hz⟩
  | succ k ih =>
    intro z hz
    obtain ⟨n, d, hd, o, hqn⟩ := hq
    have hzd : (z : ℚ) * (d : ℚ) = (n : ℚ) * ((3 ^ (k + 1) : ℕ) : ℚ) := by
      calc (z : ℚ) * (d : ℚ) = (q * ((3 ^ (k + 1) : ℕ) : ℚ)) * (d : ℚ) := by rw [hz]
        _ = (q * (d : ℚ)) * ((3 ^ (k + 1) : ℕ) : ℚ) := by ring
        _ = (n : ℚ) * ((3 ^ (k + 1) : ℕ) : ℚ) := by rw [hqn]
    have hzdZ : z * (d : ℤ) = n * ((3 ^ (k + 1) : ℕ) : ℤ) := by exact_mod_cast hzd
    have hpow : ((3 ^ (k + 1) : ℕ) : ℤ) = 3 * ((3 ^ k : ℕ) : ℤ) := by
      push_cast; rw [pow_succ']
    rw [hpow] at hzdZ
    have hmod3 : (z * (d : ℤ)) % 3 = 0 := by
      rw [hzdZ, show n * (3 * ((3 ^ k : ℕ) : ℤ)) = 3 * (n * ((3 ^ k : ℕ) : ℤ)) by ring]
      omega
    have hz3 : z % 3 = 0 := int_dvd_three_of_mul_dvd (by omega) hmod3
    refine ih (z / 3) ?_
    have hq3 : q * ((3 ^ k : ℕ) : ℚ) * 3 = ((z / 3 : ℤ) : ℚ) * 3 := by
      have hz' : ((z / 3 : ℤ) : ℚ) * 3 = (z : ℚ) := by exact_mod_cast (by omega : (z / 3) * 3 = z)
      rw [hz', ← hz]
      push_cast
      rw [pow_succ']
      ring
    exact mul_right_cancel₀ (by norm_num) hq3

theorem isTwoInt_add_even {p q : ℚ} (_hp : IsTwoInt p) (hq : IsTwoEven q) :
    (IsTwoEven (p + q) ↔ IsTwoEven p) ∧ (IsTwoOdd (p + q) ↔ IsTwoOdd p) := by
  have hev : ∀ x y : ℚ, IsTwoEven x → IsTwoEven y → IsTwoEven (x + y) := by
    rintro x y ⟨n₁, d₁, hd₁, o₁, hx⟩ ⟨n₂, d₂, hd₂, o₂, hy⟩
    refine ⟨n₁ * d₂ + n₂ * d₁, d₁ * d₂, Nat.mul_pos hd₁ hd₂, by rw [Nat.mul_mod, o₁, o₂], ?_⟩
    push_cast
    calc (x + y) * ((d₁ : ℚ) * (d₂ : ℚ))
        = (x * (d₁ : ℚ)) * (d₂ : ℚ) + (y * (d₂ : ℚ)) * (d₁ : ℚ) := by ring
      _ = ((2 * n₁ : ℤ) : ℚ) * (d₂ : ℚ) + ((2 * n₂ : ℤ) : ℚ) * (d₁ : ℚ) := by rw [hx, hy]
      _ = 2 * ((n₁ : ℚ) * (d₂ : ℚ) + (n₂ : ℚ) * (d₁ : ℚ)) := by push_cast; ring
  have neg_ev : ∀ y : ℚ, IsTwoEven y → IsTwoEven (-y) := by
    rintro y ⟨n, d, hd, o, hy⟩
    exact ⟨-n, d, hd, o, by rw [neg_mul, hy]; push_cast; ring⟩
  have odd_plus_ev : ∀ x y : ℚ, IsTwoOdd x → IsTwoEven y → IsTwoOdd (x + y) := by
    rintro x y ⟨n₁, d₁, hd₁, o₁, hx⟩ ⟨n₂, d₂, hd₂, o₂, hy⟩
    refine ⟨n₁ * d₂ + (d₂ / 2 : ℕ) + n₂ * d₁, d₁ * d₂, Nat.mul_pos hd₁ hd₂,
      by rw [Nat.mul_mod, o₁, o₂], ?_⟩
    have ho₂Z : (d₂ : ℤ) = 2 * ((d₂ / 2 : ℕ) : ℤ) + 1 := by
      exact_mod_cast (by omega : d₂ = 2 * (d₂ / 2) + 1)
    have hZ : (2 * n₁ + 1) * (d₂ : ℤ) + 2 * n₂ * (d₁ : ℤ) =
        2 * (n₁ * (d₂ : ℤ) + ((d₂ / 2 : ℕ) : ℤ) + n₂ * (d₁ : ℤ)) + 1 := by
      rw [ho₂Z]; ring
    calc (x + y) * ((d₁ * d₂ : ℕ) : ℚ)
        = (x * (d₁ : ℚ)) * (d₂ : ℚ) + (y * (d₂ : ℚ)) * (d₁ : ℚ) := by push_cast; ring
      _ = ((2 * n₁ + 1 : ℤ) : ℚ) * (d₂ : ℚ) + ((2 * n₂ : ℤ) : ℚ) * (d₁ : ℚ) := by rw [hx, hy]
      _ = (((2 * n₁ + 1) * (d₂ : ℤ) + 2 * n₂ * (d₁ : ℤ) : ℤ) : ℚ) := by
          simp only [Int.cast_mul, Int.cast_add, Int.cast_one, Int.cast_ofNat, Int.cast_natCast]
      _ = ((2 * (n₁ * (d₂ : ℤ) + ((d₂ / 2 : ℕ) : ℤ) + n₂ * (d₁ : ℤ)) + 1 : ℤ) : ℚ) := by
          exact_mod_cast hZ
  constructor
  · constructor
    · intro h
      have : p = (p + q) + (-q) := by ring
      rw [this]
      exact hev _ _ h (neg_ev _ hq)
    · intro h
      exact hev _ _ h hq
  · constructor
    · intro h
      have : p = (p + q) + (-q) := by ring
      rw [this]
      exact odd_plus_ev _ _ h (neg_ev _ hq)
    · intro h
      exact odd_plus_ev _ _ h hq

theorem isTwoEven_of_even_nat (n : ℕ) (hn : n % 2 = 0) : IsTwoEven (n : ℚ) := by
  refine ⟨(n / 2 : ℕ), 1, by decide, by decide, ?_⟩
  simp only [Nat.cast_one, mul_one]
  exact_mod_cast (by omega : (n : ℤ) = 2 * ((n / 2 : ℕ) : ℤ))

theorem isTwoOdd_of_odd_nat (n : ℕ) (hn : n % 2 = 1) : IsTwoOdd (n : ℚ) := by
  refine ⟨(n / 2 : ℕ), 1, by decide, by decide, ?_⟩
  simp only [Nat.cast_one, mul_one]
  exact_mod_cast (by omega : (n : ℤ) = 2 * ((n / 2 : ℕ) : ℤ) + 1)

theorem mul_pow2_isTwoEven {L : ℚ} {K : ℕ} (X : ℕ) (hL : L.den < 2 ^ K) (hX : 2 ^ (K + 1) ∣ X) :
    IsTwoEven (L * (X : ℚ)) := by
  obtain ⟨u, hu⟩ := hX
  have hpow2 : ∀ (m : ℕ), 0 < m → ∃ e d : ℕ, 0 < d ∧ d % 2 = 1 ∧ m = 2 ^ e * d := by
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro hm
      by_cases he : m % 2 = 0
      · obtain ⟨e, d, hd, ho, eq⟩ := ih (m / 2) (by omega) (by omega)
        refine ⟨e + 1, d, hd, ho, ?_⟩
        calc m = 2 * (m / 2) := by omega
          _ = 2 * (2 ^ e * d) := by rw [eq]
          _ = 2 ^ (e + 1) * d := by rw [pow_succ']; ring
      · exact ⟨0, m, hm, by omega, by simp⟩
  obtain ⟨e, d, hd, ho, hdeq⟩ := hpow2 L.den L.den_pos
  have hed : 2 ^ e ≤ L.den := by
    rw [hdeq]
    exact Nat.le_mul_of_pos_right _ hd
  have heK : e < K := by
    by_contra hge
    have hpow := Nat.pow_le_pow_right (by decide : 0 < 2) (show K ≤ e by omega)
    omega
  obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le (show e + 1 ≤ K by omega)
  refine ⟨L.num * (2 ^ (r + 1) * u), d, hd, ho, ?_⟩
  have hLden : L * (L.den : ℚ) = (L.num : ℚ) := Rat.mul_den_eq_num L
  have heq : (X : ℚ) = (2 : ℚ) ^ e * 2 * (2 : ℚ) ^ (r + 1) * (u : ℚ) := by
    rw [hu, show K + 1 = e + 1 + (r + 1) by omega, pow_add, pow_add, pow_one]
    push_cast; ring
  have hdeqQ : (L.den : ℚ) = (2 : ℚ) ^ e * (d : ℚ) := by
    rw [hdeq]; push_cast; ring
  calc (L * (X : ℚ)) * (d : ℚ)
      = L * ((2 : ℚ) ^ e * (d : ℚ)) * 2 * (2 : ℚ) ^ (r + 1) * (u : ℚ) := by rw [heq]; ring
    _ = (L * (L.den : ℚ)) * 2 * (2 : ℚ) ^ (r + 1) * (u : ℚ) := by rw [← hdeqQ]
    _ = (L.num : ℚ) * 2 * (2 : ℚ) ^ (r + 1) * (u : ℚ) := by rw [hLden]
    _ = ((2 * (L.num * (2 ^ (r + 1) * u)) : ℤ) : ℚ) := by push_cast; ring

theorem isThreeInt_mul_pow3_diff {L : ℚ} {K : ℕ} (X D : ℕ) (hL : L.den < 3 ^ K)
    (hX : X ≡ D [MOD 3 ^ (K + 2)]) :
    IsThreeInt ((L * ((X : ℚ) - (D : ℚ))) / 9) := by
  have hpow3 : ∀ (m : ℕ), 0 < m → ∃ e d : ℕ, 0 < d ∧ d % 3 ≠ 0 ∧ m = 3 ^ e * d := by
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro hm
      by_cases h3 : m % 3 = 0
      · obtain ⟨e, d, hd, ho, eq⟩ := ih (m / 3) (by omega) (by omega)
        refine ⟨e + 1, d, hd, ho, ?_⟩
        calc m = 3 * (m / 3) := by omega
          _ = 3 * (3 ^ e * d) := by rw [eq]
          _ = 3 ^ (e + 1) * d := by rw [pow_succ']; ring
      · exact ⟨0, m, hm, h3, by simp⟩
  obtain ⟨e, d, hd, ho, hdeq⟩ := hpow3 L.den L.den_pos
  have hed : 3 ^ e ≤ L.den := by
    rw [hdeq]
    exact Nat.le_mul_of_pos_right _ hd
  have heK : e < K := by
    by_contra hge
    have hpow := Nat.pow_le_pow_right (by decide : 0 < 3) (show K ≤ e by omega)
    omega
  have hdvd : ((3 ^ (K + 2) : ℕ) : ℤ) ∣ ((X : ℤ) - (D : ℤ)) := by
    rw [Nat.ModEq] at hX
    have h1 : (X : ℤ) % (3 ^ (K + 2) : ℕ) = (D : ℤ) % (3 ^ (K + 2) : ℕ) := by exact_mod_cast hX
    exact Int.dvd_of_emod_eq_zero (by rw [Int.sub_emod, h1, sub_self, Int.zero_emod])
  obtain ⟨q, hq⟩ := hdvd
  obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le (show e ≤ K by omega)
  have hLden : L * (L.den : ℚ) = (L.num : ℚ) := Rat.mul_den_eq_num L
  have hdeqQ : (L.den : ℚ) = (3 : ℚ) ^ e * (d : ℚ) := by
    rw [hdeq]; push_cast; ring
  refine ⟨L.num * ((3 ^ r : ℕ) : ℤ) * q, d, hd, ho, ?_⟩
  have hXD : (X : ℚ) - (D : ℚ) = (3 : ℚ) ^ e * (3 : ℚ) ^ r * 9 * (q : ℚ) := by
    have hZ : (X : ℤ) - (D : ℤ) = (3 ^ e : ℤ) * (3 ^ r : ℤ) * 9 * q := by
      rw [hq, show K + 2 = e + r + 2 by omega]
      push_cast
      rw [pow_add, pow_add]
      ring
    exact_mod_cast hZ
  calc ((L * ((X : ℚ) - (D : ℚ))) / 9) * (d : ℚ)
      = L * ((3 : ℚ) ^ e * (d : ℚ)) * ((3 : ℚ) ^ r * (q : ℚ)) := by rw [hXD]; ring
    _ = (L * (L.den : ℚ)) * ((3 : ℚ) ^ r * (q : ℚ)) := by rw [← hdeqQ]
    _ = (L.num : ℚ) * ((3 : ℚ) ^ r * (q : ℚ)) := by rw [hLden]
    _ = ((L.num * ((3 ^ r : ℕ) : ℤ) * q : ℤ) : ℚ) := by push_cast; ring

/-! ## Section 2: Affine expressions, parity words, and the Exact Integer Cut (§2) -/

structure Aff where
  c : ℚ
  slope : ℚ
  deriving DecidableEq

def evalAff (Y : Aff) (x : ℚ) : ℚ := Y.c + Y.slope * x

def upperAff (Y : Aff) : Aff := ⟨9 * Y.c - 1, 9 * Y.slope⟩

def compAff (u v : ℚ) (Y : Aff) : Aff := ⟨u * Y.c + v, u * Y.slope⟩

theorem eval_upperAff (Y : Aff) (x : ℚ) :
    evalAff (upperAff Y) x = 9 * evalAff Y x - 1 := by
  unfold evalAff upperAff; ring

theorem eval_compAff (u v : ℚ) (Y : Aff) (x : ℚ) :
    evalAff (compAff u v Y) x = u * evalAff Y x + v := by
  unfold evalAff compAff; ring

def stepAff (oddStep : Bool) (Y : Aff) : Aff :=
  if oddStep then ⟨(3 * Y.c + 1) / 2, (3 * Y.slope) / 2⟩
  else ⟨Y.c / 2, Y.slope / 2⟩

def applyWord : List Bool → Aff → Aff
  | [], Y => Y
  | b :: bs, Y => applyWord bs (stepAff b Y)

theorem applyWord_append (w₁ w₂ : List Bool) (Y : Aff) :
    applyWord (w₁ ++ w₂) Y = applyWord w₂ (applyWord w₁ Y) := by
  induction w₁ generalizing Y with
  | nil => rfl
  | cons b bs ih => exact ih (stepAff b Y)

def LegalWord : List Bool → ℚ → Prop
  | [], _ => True
  | false :: bs, y => IsTwoEven y ∧ LegalWord bs (y / 2)
  | true :: bs, y => IsTwoOdd y ∧ LegalWord bs ((3 * y + 1) / 2)

theorem legalWord_append (w₁ w₂ : List Bool) (Y : Aff) :
    LegalWord (w₁ ++ w₂) Y.c ↔ LegalWord w₁ Y.c ∧ LegalWord w₂ (applyWord w₁ Y).c := by
  induction w₁ generalizing Y with
  | nil => simp [LegalWord, applyWord]
  | cons b bs ih =>
    cases b
    · simp only [List.cons_append, LegalWord, applyWord, stepAff, Bool.false_eq_true, ↓reduceIte,
        and_assoc]
      refine and_congr_right fun _ => ?_
      simpa only [stepAff, Bool.false_eq_true, ↓reduceIte] using ih (stepAff false Y)
    · simp only [List.cons_append, LegalWord, applyWord, stepAff, ↓reduceIte, and_assoc]
      refine and_congr_right fun _ => ?_
      simpa only [stepAff, ↓reduceIte] using ih (stepAff true Y)

theorem legalWord_prefix_unique {w₁ w₂ : List Bool} {y : ℚ}
    (h₁ : LegalWord w₁ y) (h₂ : LegalWord w₂ y) :
    (∃ u, w₂ = w₁ ++ u) ∨ (∃ u, w₁ = w₂ ++ u) := by
  induction w₁ generalizing w₂ y with
  | nil => exact Or.inl ⟨w₂, rfl⟩
  | cons b₁ bs₁ ih =>
    cases w₂ with
    | nil => exact Or.inr ⟨b₁ :: bs₁, rfl⟩
    | cons b₂ bs₂ =>
      cases b₁ <;> cases b₂
      · obtain ⟨_, hw₁⟩ := h₁
        obtain ⟨_, hw₂⟩ := h₂
        rcases ih hw₁ hw₂ with ⟨u, rfl⟩ | ⟨u, rfl⟩
        · exact Or.inl ⟨u, rfl⟩
        · exact Or.inr ⟨u, rfl⟩
      · exact False.elim (isTwoEven_not_odd h₁.1 h₂.1)
      · exact False.elim (isTwoEven_not_odd h₂.1 h₁.1)
      · obtain ⟨_, hw₁⟩ := h₁
        obtain ⟨_, hw₂⟩ := h₂
        rcases ih hw₁ hw₂ with ⟨u, rfl⟩ | ⟨u, rfl⟩
        · exact Or.inl ⟨u, rfl⟩
        · exact Or.inr ⟨u, rfl⟩

def evCount : List Bool → ℕ
  | [] => 0
  | false :: bs => evCount bs + 1
  | true :: bs => evCount bs

def oddCount : List Bool → ℕ
  | [] => 0
  | false :: bs => oddCount bs
  | true :: bs => oddCount bs + 1

theorem len_eq_ev_add_odd (w : List Bool) : w.length = evCount w + oddCount w := by
  induction w with
  | nil => rfl
  | cons b bs ih => cases b <;> simp [evCount, oddCount, ih] <;> omega

def Labelled (Y : Aff) : Prop :=
  ∃ (w : List Bool) (r : ℕ), LegalWord w Y.c ∧ applyWord w Y = ⟨-1, (3 / 2 : ℚ) ^ r⟩

theorem applyWord_neg_one {w : List Bool} {r : ℕ} (hw : LegalWord w (-1)) :
    applyWord w ⟨-1, (3 / 2 : ℚ) ^ r⟩ = ⟨-1, (3 / 2 : ℚ) ^ (r + w.length)⟩ := by
  induction w generalizing r with
  | nil => simp [applyWord]
  | cons b bs ih =>
    cases b
    · have ho : IsTwoOdd (-1 : ℚ) := ⟨-1, 1, by decide, by decide, by norm_num⟩
      exact False.elim (isTwoEven_not_odd hw.1 ho)
    · have hstep : stepAff true ⟨-1, (3 / 2 : ℚ) ^ r⟩ = ⟨-1, (3 / 2 : ℚ) ^ (r + 1)⟩ := by
        simp only [stepAff, ↓reduceIte, Aff.mk.injEq]
        exact ⟨by norm_num, by rw [pow_succ']; ring⟩
      simp only [applyWord, hstep, List.length_cons]
      have h2 : LegalWord bs (-1) := by
        simpa only [show (3 * (-1 : ℚ) + 1) / 2 = -1 by norm_num] using hw.2
      have ih' := ih (r := r + 1) h2
      simpa only [show r + 1 + bs.length = r + (bs.length + 1) by omega] using ih'

theorem labelled_of_applyWord_eq {w₁ w₂ : List Bool} {X Y : Aff}
    (hw₁ : LegalWord w₁ X.c) (hw₂ : LegalWord w₂ Y.c)
    (heq : applyWord w₁ X = applyWord w₂ Y) : Labelled X ↔ Labelled Y := by
  have dir : ∀ (u₁ u₂ : List Bool) (A B : Aff),
      LegalWord u₁ A.c → LegalWord u₂ B.c → applyWord u₁ A = applyWord u₂ B →
      Labelled A → Labelled B := by
    rintro u₁ u₂ A B hu₁ hu₂ hab ⟨w, r, hw, hAw⟩
    rcases legalWord_prefix_unique hu₁ hw with ⟨tail, rfl⟩ | ⟨tail, rfl⟩
    · rw [applyWord_append, hab] at hAw
      rw [legalWord_append] at hw
      refine ⟨u₂ ++ tail, r, (legalWord_append u₂ tail B).mpr ⟨hu₂, ?_⟩, ?_⟩
      · simpa only [← hab] using hw.2
      · rw [applyWord_append, hAw]
    · rw [applyWord_append, hAw] at hab
      rw [legalWord_append] at hu₁
      have htail := applyWord_neg_one (r := r) (by simpa [hAw] using hu₁.2)
      rw [htail] at hab
      exact ⟨u₂, r + tail.length, hu₂, hab.symm⟩
  exact ⟨dir w₁ w₂ X Y hw₁ hw₂ heq, dir w₂ w₁ Y X hw₂ hw₁ heq.symm⟩

private theorem stepAff_inv_const {b : Bool} {Y : Aff} :
    (stepAff b Y).c ≤ -1 → Y.c ≤ -1 := by
  cases b <;> simp [stepAff] <;> intro h <;> linarith

private theorem applyWord_const_bounds :
    ∀ (w : List Bool) (Y : Aff), (applyWord w Y).c = -1 →
      (-(2 ^ evCount w : ℚ) ≤ Y.c ∧ Y.c ≤ -1 ∧
       ∃ z : ℤ, Y.c * ((3 ^ oddCount w : ℕ) : ℚ) = (z : ℚ))
  | [], Y, h => by
    simp only [applyWord] at h
    exact ⟨by rw [h]; norm_num [evCount], by rw [h], ⟨-1, by rw [h]; norm_num [oddCount]⟩⟩
  | b :: bs, Y, h => by
    obtain ⟨hlo, hhi, z, hz⟩ := applyWord_const_bounds bs (stepAff b Y) h
    cases b
    · refine ⟨?_, stepAff_inv_const hhi, ⟨2 * z, ?_⟩⟩
      · simp only [stepAff, Bool.false_eq_true, ↓reduceIte] at hlo
        simp only [evCount, pow_succ']
        linarith
      · simp only [stepAff, Bool.false_eq_true, ↓reduceIte] at hz
        simp only [oddCount]
        push_cast at hz ⊢; linarith
    · refine ⟨?_, stepAff_inv_const hhi, ⟨2 * z - ((3 ^ oddCount bs : ℕ) : ℤ), ?_⟩⟩
      · simp only [stepAff, ↓reduceIte] at hlo hhi
        simp only [evCount]
        have hpos : (1 : ℚ) ≤ 2 ^ evCount bs := by
          have : 1 ≤ 2 ^ evCount bs := Nat.one_le_pow _ _ (by decide)
          exact_mod_cast this
        linarith
      · simp only [stepAff, ↓reduceIte] at hz
        simp only [oddCount, pow_succ']
        push_cast at hz ⊢
        calc Y.c * (3 * (3 : ℚ) ^ oddCount bs)
            = 2 * (((3 * Y.c + 1) / 2) * (3 : ℚ) ^ oddCount bs) - (3 : ℚ) ^ oddCount bs := by ring
          _ = 2 * (z : ℚ) - (3 : ℚ) ^ oddCount bs := by rw [hz]

theorem labelled_const_le_neg_one {Y : Aff} (h : Labelled Y) : Y.c ≤ -1 := by
  obtain ⟨w, _, _, heq⟩ := h
  exact (applyWord_const_bounds w Y (by rw [heq])).2.1

theorem applyWord_slope (w : List Bool) (Y : Aff) :
    (applyWord w Y).slope =
      ((3 ^ oddCount w : ℕ) : ℚ) / ((2 ^ w.length : ℕ) : ℚ) * Y.slope := by
  induction w generalizing Y with
  | nil => simp [applyWord, oddCount]
  | cons b bs ih =>
    rw [applyWord, ih (stepAff b Y)]
    cases b <;>
      simp only [stepAff, Bool.false_eq_true, ↓reduceIte, oddCount, List.length_cons, pow_succ'] <;>
      push_cast <;> ring

private theorem split_at_odd :
    ∀ (w : List Bool) (s r : ℕ), oddCount w = s + r →
      ∃ w₁ w₂ : List Bool, w = w₁ ++ w₂ ∧ oddCount w₁ = s ∧ oddCount w₂ = r
  | w, 0, r, h => ⟨[], w, rfl, rfl, by simpa using h⟩
  | [], _ + 1, _, h => by simp [oddCount] at h; omega
  | false :: bs, s + 1, r, h => by
    obtain ⟨w₁, w₂, rfl, h₁, h₂⟩ := split_at_odd bs (s + 1) r h
    exact ⟨false :: w₁, w₂, rfl, h₁, h₂⟩
  | true :: bs, s + 1, r, h => by
    simp only [oddCount] at h
    obtain ⟨w₁, w₂, rfl, h₁, h₂⟩ := split_at_odd bs s r (by omega)
    exact ⟨true :: w₁, w₂, rfl, by simp [oddCount, h₁], h₂⟩

private theorem eval_applyWord_step (D : ℕ) (b : Bool) (Y : Aff) :
    evalAff (stepAff b Y) (D : ℚ) =
      if b then (3 * evalAff Y (D : ℚ) + 1) / 2 else evalAff Y (D : ℚ) / 2 := by
  cases b <;> simp [stepAff, evalAff] <;> ring

private theorem eval_isThreeInt_word (D : ℕ) :
    ∀ (w : List Bool) (Y : Aff), IsThreeInt (evalAff Y (D : ℚ)) →
      IsThreeInt (evalAff (applyWord w Y) (D : ℚ))
  | [], _, h => h
  | b :: bs, Y, h => by
    apply eval_isThreeInt_word D bs (stepAff b Y)
    rw [eval_applyWord_step]
    exact isThreeInt_step h

private theorem back_step_pos_int {D : ℕ} (b : Bool) {Y : Aff}
    (h3 : IsThreeInt (evalAff Y (D : ℚ)))
    (hnext : ∃ m : ℕ, 0 < m ∧ evalAff (stepAff b Y) (D : ℚ) = (m : ℚ)) :
    ∃ m : ℕ, 0 < m ∧ evalAff Y (D : ℚ) = (m : ℚ) := by
  obtain ⟨m, hm, heq⟩ := hnext
  rw [eval_applyWord_step] at heq
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte] at heq
    refine ⟨2 * m, by omega, ?_⟩
    push_cast; linarith
  · simp only [↓reduceIte] at heq
    have hmul : evalAff Y (D : ℚ) * ((3 ^ 1 : ℕ) : ℚ) = ((2 * (m : ℤ) - 1 : ℤ) : ℚ) := by
      push_cast; linarith
    obtain ⟨z, hz⟩ := isThreeInt_eq_int_of_pow3 h3 1 (2 * (m : ℤ) - 1) hmul
    have hz_eq : z * 3 = 2 * (m : ℤ) - 1 := by
      rw [hz] at hmul
      norm_num at hmul
      exact_mod_cast hmul
    have hz_pos : 0 < z := by omega
    refine ⟨z.toNat, by omega, ?_⟩
    rw [hz]
    exact_mod_cast (Int.toNat_of_nonneg (by omega : 0 ≤ z)).symm

private theorem back_word_pos_int (D : ℕ) :
    ∀ (w : List Bool) (Y : Aff), IsThreeInt (evalAff Y (D : ℚ)) →
      (∃ m : ℕ, 0 < m ∧ evalAff (applyWord w Y) (D : ℚ) = (m : ℚ)) →
      ∃ m : ℕ, 0 < m ∧ evalAff Y (D : ℚ) = (m : ℚ)
  | [], _, _, h => h
  | b :: bs, Y, h3, h => by
    apply back_step_pos_int b h3
    apply back_word_pos_int D bs (stepAff b Y) _ h
    rw [eval_applyWord_step]
    exact isThreeInt_step h3

theorem labelled_cut_nonneg_case {D : ℕ} (hD : 2 ≤ D) {Y : Aff} {w : List Bool} {r : ℕ}
    (hle : oddCount w ≤ r) (heq : applyWord w Y = ⟨-1, (3 / 2 : ℚ) ^ r⟩)
    (h3 : IsThreeInt (evalAff Y (D : ℚ))) :
    0 < evalAff Y (D : ℚ) ∧ ∃ z : ℤ, Y.c = (z : ℚ) ∧
      Y.slope = (2 ^ evCount w : ℚ) * (3 / 2 : ℚ) ^ (r - oddCount w) := by
  obtain ⟨hlo, _, z₀, hz₀⟩ := applyWord_const_bounds w Y (by rw [heq])
  have hslope_eq := applyWord_slope w Y
  rw [heq] at hslope_eq
  have hpow2 : (2 ^ w.length : ℚ) = (2 ^ evCount w : ℚ) * (2 ^ oddCount w : ℚ) := by
    rw [len_eq_ev_add_odd w, pow_add]
  have h3pow : (0 : ℚ) < (3 ^ oddCount w : ℚ) := by positivity
  have h2pow : (0 : ℚ) < (2 ^ oddCount w : ℚ) := by positivity
  have hL : Y.slope = (2 ^ evCount w : ℚ) * (3 / 2 : ℚ) ^ (r - oddCount w) := by
    have hr : r = (r - oddCount w) + oddCount w := by omega
    have hsplit3 : (3 / 2 : ℚ) ^ r = (3 / 2 : ℚ) ^ (r - oddCount w) * (3 / 2 : ℚ) ^ oddCount w := by
      conv_lhs => rw [hr, pow_add]
    have hsl : ((3 : ℚ) ^ oddCount w) / ((2 : ℚ) ^ w.length) * Y.slope =
        (3 / 2 : ℚ) ^ (r - oddCount w) * ((3 : ℚ) ^ oddCount w / (2 : ℚ) ^ oddCount w) := by
      push_cast at hslope_eq
      rw [← hslope_eq, hsplit3]
      simp only [div_pow]
    rw [hpow2] at hsl
    field_simp at hsl ⊢
    nlinarith
  have h3L : IsThreeInt (Y.slope * (D : ℚ)) := by
    rw [hL, div_pow]
    refine ⟨(2 ^ evCount w : ℕ) * (3 ^ (r - oddCount w) : ℕ) * (D : ℕ),
      2 ^ (r - oddCount w), by positivity, ?_, ?_⟩
    · have hpow_mod : ∀ t : ℕ, (2 ^ t) % 3 ≠ 0 := by
        intro t; induction t with
        | zero => decide
        | succ t ih => rw [pow_succ']; omega
      exact hpow_mod _
    · push_cast; field_simp
  have h3c : IsThreeInt Y.c := by
    have : Y.c = evalAff Y (D : ℚ) - Y.slope * (D : ℚ) := by unfold evalAff; ring
    rw [this]
    exact isThreeInt_sub h3 h3L
  obtain ⟨z, hz⟩ := isThreeInt_eq_int_of_pow3 h3c (oddCount w) z₀ hz₀
  have hpow32 : (1 : ℚ) ≤ (3 / 2 : ℚ) ^ (r - oddCount w) :=
    one_le_pow₀ (by norm_num : (1 : ℚ) ≤ 3 / 2)
  have hLge : (2 ^ evCount w : ℚ) ≤ Y.slope := by
    rw [hL]
    exact le_mul_of_one_le_right (by positivity) hpow32
  have hD2 : (2 : ℚ) ≤ (D : ℚ) := by exact_mod_cast hD
  have hev_pos : (0 : ℚ) < (2 ^ evCount w : ℚ) := by positivity
  have heval_pos : 0 < evalAff Y (D : ℚ) := by
    unfold evalAff
    nlinarith
  exact ⟨heval_pos, z, hz, hL⟩

theorem labelled_cut_pos {D : ℕ} (hD : 2 ≤ D) {Y : Aff} (hY : Labelled Y)
    (h3 : IsThreeInt (evalAff Y (D : ℚ))) :
    0 < evalAff Y (D : ℚ) ∧
      ((∃ E k : ℕ, Y.slope = (2 ^ E : ℚ) * (3 / 2 : ℚ) ^ k ∧ ∃ z : ℤ, Y.c = (z : ℚ)) ∨
       (∃ m : ℕ, 0 < m ∧ evalAff Y (D : ℚ) = (m : ℚ))) := by
  obtain ⟨w, r, _, heq⟩ := hY
  by_cases hle : oddCount w ≤ r
  · obtain ⟨hpos, z, hz, hL⟩ := labelled_cut_nonneg_case hD hle heq h3
    exact ⟨hpos, Or.inl ⟨evCount w, r - oddCount w, hL, z, hz⟩⟩
  · have hsplit : oddCount w = (oddCount w - r) + r := by omega
    obtain ⟨w₁, w₂, rfl, h₁, h₂⟩ := split_at_odd w (oddCount w - r) r hsplit
    rw [applyWord_append] at heq
    have h3U := eval_isThreeInt_word D w₁ Y h3
    obtain ⟨_, z, hz, hUslope⟩ := labelled_cut_nonneg_case hD (le_of_eq h₂) heq h3U
    have hUslope2 : (applyWord w₁ Y).slope = (2 ^ evCount w₂ : ℚ) := by
      rw [hUslope, h₂, Nat.sub_self, pow_zero, mul_one]
    have hUo : -(2 ^ evCount w₂ : ℚ) ≤ (applyWord w₁ Y).c ∧ (applyWord w₁ Y).c ≤ -1 := by
      have hb := applyWord_const_bounds w₂ (applyWord w₁ Y) (by rw [heq])
      exact ⟨hb.1, hb.2.1⟩
    have hUD_nat : ∃ m : ℕ, 0 < m ∧ evalAff (applyWord w₁ Y) (D : ℚ) = (m : ℚ) := by
      have hz_lo : -((2 ^ evCount w₂ : ℕ) : ℤ) ≤ z := by
        have h1 : ((-(2 ^ evCount w₂ : ℕ) : ℤ) : ℚ) ≤ (z : ℚ) := by
          push_cast; linarith [hUo.1, hz]
        exact_mod_cast h1
      have hz_hi : z ≤ -1 := by
        exact_mod_cast (by linarith [hUo.2, hz] : (z : ℚ) ≤ (-1 : ℚ))
      have hvalZ : ((2 ^ evCount w₂ : ℕ) : ℤ) * (D : ℤ) + z ≥ (2 ^ evCount w₂ : ℕ) := by
        have : (2 : ℤ) ≤ (D : ℤ) := by omega
        nlinarith
      have hm_pos : (0 : ℤ) < ((2 ^ evCount w₂ : ℕ) : ℤ) * (D : ℤ) + z := by
        have : (1 : ℤ) ≤ ((2 ^ evCount w₂ : ℕ) : ℤ) := by
          exact_mod_cast Nat.one_le_pow (evCount w₂) 2 (by decide)
        omega
      refine ⟨(((2 ^ evCount w₂ : ℕ) : ℤ) * (D : ℤ) + z).toNat, by omega, ?_⟩
      unfold evalAff
      rw [hUslope2, hz]
      have h1 : (((((2 ^ evCount w₂ : ℕ) : ℤ) * (D : ℤ) + z).toNat : ℕ) : ℤ) =
          ((2 ^ evCount w₂ : ℕ) : ℤ) * (D : ℤ) + z :=
        Int.toNat_of_nonneg (by omega)
      have h2 : (z : ℚ) + (2 ^ evCount w₂ : ℚ) * (D : ℚ) =
          ((((2 ^ evCount w₂ : ℕ) : ℤ) * (D : ℤ) + z : ℤ) : ℚ) := by push_cast; ring
      rw [h2]
      exact_mod_cast h1.symm
    obtain ⟨m, hm, hYm⟩ := back_word_pos_int D w₁ Y h3 hUD_nat
    exact ⟨by rw [hYm]; exact_mod_cast hm, Or.inr ⟨m, hm, hYm⟩⟩

/-! ## Section 3: Crossing gate bounds (§3) and base crossing `B₀ = -12 + 16 X` -/

def Crossing (c : Aff) : Prop :=
  (Labelled c ∧ ¬ Labelled (upperAff c)) ∨ (¬ Labelled c ∧ Labelled (upperAff c))

theorem crossing_bounds {c : Aff} (hc : Crossing c) (hsl : 0 < c.slope)
    (h3 : IsThreeInt (evalAff c 7)) (h3_9 : IsThreeInt ((evalAff c 7 - 1) / 9)) :
    (1 / 7 : ℚ) ≤ c.slope ∧ -7 * c.slope < c.c ∧ c.c ≤ 0 := by
  have hY3 : IsThreeInt (evalAff (upperAff c) 7) := by
    rw [eval_upperAff]
    exact isThreeInt_sub (isThreeInt_mul (isThreeInt_int 9) h3) (isThreeInt_int 1)
  have h7 : (2 : ℕ) ≤ 7 := by decide
  rcases hc with ⟨hl, _⟩ | ⟨_, hu⟩
  · have hc_le := labelled_const_le_neg_one hl
    obtain ⟨heval_pos, _⟩ := labelled_cut_pos h7 hl h3
    unfold evalAff at heval_pos
    norm_num at heval_pos
    refine ⟨?_, by linarith, by linarith⟩
    linarith
  · have hu_le := labelled_const_le_neg_one hu
    have hc_le : c.c ≤ 0 := by
      unfold upperAff at hu_le
      linarith
    obtain ⟨heval_pos, hcases⟩ := labelled_cut_pos h7 hu hY3
    have hc_pos : 0 < evalAff c 7 := by
      rw [eval_upperAff] at heval_pos
      norm_num at heval_pos ⊢
      linarith
    have hlow : -7 * c.slope < c.c := by
      unfold evalAff at hc_pos
      linarith
    refine ⟨?_, hlow, hc_le⟩
    rcases hcases with ⟨E, k, hslope, z, hz⟩ | ⟨m, hm, hm_eq⟩
    · have hneq_both_zero : ¬ (E = 0 ∧ k = 0) := by
        rintro ⟨rfl, rfl⟩
        rw [pow_zero, pow_zero, mul_one] at hslope
        obtain ⟨w, r, _, heq⟩ := hu
        have hb := applyWord_const_bounds w (upperAff c) (by rw [heq])
        have hev : evCount w = 0 := by
          have hslope2 := applyWord_slope w (upperAff c)
          rw [heq, hslope, mul_one, len_eq_ev_add_odd w, pow_add, div_pow] at hslope2
          push_cast at hslope2
          have hcross : (3 : ℚ) ^ oddCount w * (2 : ℚ) ^ r =
              (3 : ℚ) ^ r * ((2 : ℚ) ^ evCount w * (2 : ℚ) ^ oddCount w) := by
            have : (2 : ℚ) ^ r ≠ 0 := by positivity
            have : (2 : ℚ) ^ evCount w * (2 : ℚ) ^ oddCount w ≠ 0 := by positivity
            field_simp at hslope2
            linarith
          have hnat : 2 ^ r * 3 ^ oddCount w = 2 ^ (evCount w + oddCount w) * 3 ^ r := by
            have hcross' : (2 : ℚ) ^ r * (3 : ℚ) ^ oddCount w =
                (2 : ℚ) ^ (evCount w + oddCount w) * (3 : ℚ) ^ r := by
              rw [pow_add]
              linarith [hcross]
            exact_mod_cast hcross'
          have pow2_eq : ∀ a b c d : ℕ, 2 ^ a * 3 ^ b = 2 ^ c * 3 ^ d → a = c ∧ b = d := by
            intro a b c d heq_pow
            have hodd3 : ∀ m : ℕ, (3 ^ m) % 2 = 1 := by
              intro m
              induction m with
              | zero => decide
              | succ m ih => rw [pow_succ, Nat.mul_mod, ih]
            have ha : a = c := by
              by_contra hne_ac
              rcases lt_or_gt_of_ne hne_ac with hlt | hgt
              · have hdv : 2 ^ a * 2 ∣ 2 ^ a * 3 ^ b := by
                  rw [← pow_succ, heq_pow]
                  exact dvd_mul_of_dvd_left (Nat.pow_dvd_pow 2 (by omega)) _
                have : 2 ∣ 3 ^ b := (Nat.mul_dvd_mul_iff_left (by positivity : 0 < 2 ^ a)).mp hdv
                have hodd := hodd3 b
                omega
              · have hdv : 2 ^ c * 2 ∣ 2 ^ c * 3 ^ d := by
                  rw [← pow_succ, ← heq_pow]
                  exact dvd_mul_of_dvd_left (Nat.pow_dvd_pow 2 (by omega)) _
                have : 2 ∣ 3 ^ d := (Nat.mul_dvd_mul_iff_left (by positivity : 0 < 2 ^ c)).mp hdv
                have hodd := hodd3 d
                omega
            subst ha
            have h3eq := Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 2 ^ a) heq_pow
            exact ⟨rfl, Nat.pow_right_injective (by decide : 1 < 3) h3eq⟩
          obtain ⟨hr_eq, ho_eq⟩ := pow2_eq r (oddCount w) (evCount w + oddCount w) r hnat
          omega
        rw [hev, pow_zero] at hb
        have huc : (upperAff c).c = -1 := by linarith [hb.1, hb.2.1]
        have hev7 : evalAff c 7 = 7 / 9 := by
          have : evalAff (upperAff c) 7 = 6 := by
            unfold evalAff; rw [huc, hslope]; norm_num
          rw [eval_upperAff] at this
          linarith
        rw [hev7] at h3
        obtain ⟨n, d, hd, ho, hnd⟩ := h3
        have h9n : 7 * (d : ℤ) = 9 * n := by
          have hq : 7 * (d : ℚ) = 9 * (n : ℚ) := by linarith [hnd]
          exact_mod_cast hq
        have hd3 : (d : ℤ) % 3 = 0 := by omega
        omega
      rcases (by omega : 1 ≤ E ∨ 1 ≤ k) with hE | hk
      · have h2E : (2 : ℚ) ≤ (2 ^ E : ℚ) := by
          exact_mod_cast Nat.le_self_pow (by omega : E ≠ 0) 2
        have h3k : (1 : ℚ) ≤ (3 / 2 : ℚ) ^ k := one_le_pow₀ (by norm_num)
        have hsl9 : (2 : ℚ) ≤ 9 * c.slope := by
          change (2 : ℚ) ≤ (upperAff c).slope
          rw [hslope]
          nlinarith
        linarith
      · have h2E : (1 : ℚ) ≤ (2 ^ E : ℚ) := by exact_mod_cast Nat.one_le_pow E 2 (by decide)
        have h3k : (3 / 2 : ℚ) ≤ (3 / 2 : ℚ) ^ k := by
          have := pow_le_pow_right₀ (by norm_num : (1 : ℚ) ≤ 3 / 2) hk
          simpa only [pow_one] using this
        have hsl9 : (3 / 2 : ℚ) ≤ 9 * c.slope := by
          change (3 / 2 : ℚ) ≤ (upperAff c).slope
          rw [hslope]
          nlinarith
        linarith
    · rw [eval_upperAff] at hm_eq
      norm_num at hm_eq
      have h81 : (((m : ℤ) - 8 : ℤ) : ℚ) = 81 * ((evalAff c 7 - 1) / 9) := by
        push_cast; linarith [hm_eq]
      obtain ⟨n, d, hd, ho, hnd⟩ := h3_9
      have hdm : ((m : ℤ) - 8) * (d : ℤ) = 81 * n := by
        have hq : (((m : ℤ) - 8 : ℤ) : ℚ) * (d : ℚ) = ((81 * n : ℤ) : ℚ) := by
          calc (((m : ℤ) - 8 : ℤ) : ℚ) * (d : ℚ)
              = 81 * (((evalAff c 7 - 1) / 9) * (d : ℚ)) := by rw [h81]; ring
            _ = ((81 * n : ℤ) : ℚ) := by rw [hnd]; push_cast; ring
        exact_mod_cast hq
      have hm9 : ((m : ℤ) - 8) % 9 = 0 := by
        have hmod3 : (((m : ℤ) - 8) * (d : ℤ)) % 3 = 0 := by
          rw [hdm, show (81 * n : ℤ) = 3 * (27 * n) by ring]; omega
        have hm3 : ((m : ℤ) - 8) % 3 = 0 := int_dvd_three_of_mul_dvd (by omega) hmod3
        obtain ⟨q, hq⟩ : ∃ q : ℤ, (m : ℤ) - 8 = 3 * q := ⟨((m : ℤ) - 8) / 3, by omega⟩
        rw [hq] at hdm
        have hq3 : (q * (d : ℤ)) % 3 = 0 := by
          have : q * (d : ℤ) = 27 * n := by linarith
          rw [this, show (27 * n : ℤ) = 3 * (9 * n) by ring]; omega
        have hqdiv : q % 3 = 0 := int_dvd_three_of_mul_dvd (by omega) hq3
        omega
      have hm_ge8 : 8 ≤ m := by omega
      have hc1 : 1 ≤ evalAff c 7 := by
        have : (8 : ℚ) ≤ 9 * evalAff c 7 - 1 := by
          rw [hm_eq]; exact_mod_cast hm_ge8
        linarith
      unfold evalAff at hc1
      linarith

def stepZ (z : ℤ) : ℤ :=
  if z % 2 = 0 then z / 2 else (3 * z + 1) / 2

def InCycle17 (z : ℤ) : Prop :=
  z = -109 ∨ z = -163 ∨ z = -244 ∨ z = -122 ∨ z = -61 ∨ z = -91 ∨ z = -136 ∨
  z = -68 ∨ z = -34 ∨ z = -17 ∨ z = -25 ∨ z = -37 ∨ z = -55 ∨ z = -82 ∨ z = -41

private theorem inCycle17_stepZ {z : ℤ} (h : InCycle17 z) : InCycle17 (stepZ z) := by
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [stepZ, InCycle17]

private theorem inCycle17_ne_neg_one {z : ℤ} (h : InCycle17 z) : z ≠ -1 := by
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    omega

private theorem legalWord_cycle17 :
    ∀ (w : List Bool) (z : ℤ) (Y : Aff), InCycle17 z → Y.c = (z : ℚ) →
      LegalWord w Y.c → (applyWord w Y).c ≠ -1
  | [], z, Y, hz, hYc, _ => by
    simp only [applyWord]
    rw [hYc]
    exact_mod_cast inCycle17_ne_neg_one hz
  | b :: bs, z, Y, hz, hYc, hw => by
    cases b
    · have hev : IsTwoEven (z : ℚ) := hYc ▸ hw.1
      have hmod0 : z % 2 = 0 := by
        by_contra hne
        have hodd : IsTwoOdd (z : ℚ) := ⟨(z - 1) / 2, 1, by decide, by decide, by
          simp only [Nat.cast_one, mul_one]
          exact_mod_cast (by omega : z = 2 * ((z - 1) / 2) + 1)⟩
        exact isTwoEven_not_odd hev hodd
      apply legalWord_cycle17 bs (stepZ z) (stepAff false Y) (inCycle17_stepZ hz)
      · simp only [stepAff, Bool.false_eq_true, ↓reduceIte, stepZ, hmod0, hYc]
        have h2z : 2 * ((z / 2 : ℤ) : ℚ) = (z : ℚ) := by
          exact_mod_cast (by omega : 2 * (z / 2) = z)
        linarith
      · exact hw.2
    · have hodd : IsTwoOdd (z : ℚ) := hYc ▸ hw.1
      have hmod1 : z % 2 ≠ 0 := by
        intro hmod0
        have hev : IsTwoEven (z : ℚ) := ⟨z / 2, 1, by decide, by decide, by
          simp only [Nat.cast_one, mul_one]
          exact_mod_cast (by omega : z = 2 * (z / 2))⟩
        exact isTwoEven_not_odd hev hodd
      apply legalWord_cycle17 bs (stepZ z) (stepAff true Y) (inCycle17_stepZ hz)
      · simp only [stepAff, ↓reduceIte, stepZ, hmod1, hYc]
        have : (3 * z + 1) = 2 * ((3 * z + 1) / 2) := by omega
        have hdiv : ((3 * (z : ℚ) + 1) / 2) = (((3 * z + 1) / 2 : ℤ) : ℚ) := by
          have : (2 : ℚ) * (((3 * z + 1) / 2 : ℤ) : ℚ) = 3 * (z : ℚ) + 1 := by exact_mod_cast this.symm
          linarith
        exact hdiv
      · exact hw.2

def baseForm : Aff := ⟨-12, 16⟩

theorem base_crossing : Crossing baseForm := by
  refine Or.inl ⟨?_, ?_⟩
  · refine ⟨[false, false, true, false, false], 1, ?_, ?_⟩
    · dsimp only [LegalWord, stepAff, baseForm]
      norm_num
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · exact ⟨-6, 1, by decide, by decide, by norm_num⟩
      · exact ⟨-3, 1, by decide, by decide, by norm_num⟩
      · exact ⟨-2, 1, by decide, by decide, by norm_num⟩
      · exact ⟨-2, 1, by decide, by decide, by norm_num⟩
      · exact ⟨-1, 1, by decide, by decide, by norm_num⟩
    · simp only [applyWord, stepAff, baseForm, Bool.false_eq_true, ↓reduceIte, Aff.mk.injEq]
      constructor <;> norm_num
  · rintro ⟨w, _, hw, heq⟩
    have hupper : (upperAff baseForm).c = (-109 : ℤ) := by
      unfold upperAff baseForm; norm_num
    exact legalWord_cycle17 w (-109) (upperAff baseForm) (Or.inl rfl) hupper hw (by rw [heq])

/-! ## Section 4: Universal CRT sequence & Pigeonhole helpers -/

noncomputable def seq : ℕ → ℕ
  | 0 => 7
  | k + 1 =>
    let M := 2 ^ (k + 1) * 3 ^ (k + 3)
    let cop : (2 ^ (k + 1)).Coprime (3 ^ (k + 3)) :=
      (by decide : Nat.Coprime 2 3).pow (k + 1) (k + 3)
    let z := (Nat.chineseRemainder cop 0 7).val
    z % M + M * (seq k + 1)

theorem seq_strictMono : StrictMono seq := by
  have step : ∀ k, seq k < seq (k + 1) := by
    intro k
    conv_rhs => unfold seq
    have h2 : 1 ≤ 2 ^ (k + 1) := Nat.one_le_pow _ _ (by decide)
    have h3 : 1 ≤ 3 ^ (k + 3) := Nat.one_le_pow _ _ (by decide)
    have hM : 1 ≤ 2 ^ (k + 1) * 3 ^ (k + 3) := Nat.mul_pos h2 h3
    dsimp only
    have hmul : seq k + 1 ≤ 2 ^ (k + 1) * 3 ^ (k + 3) * (seq k + 1) := by
      simpa [one_mul] using Nat.mul_le_mul_right (seq k + 1) hM
    exact Nat.lt_of_lt_of_le (show seq k < seq k + 1 by omega)
      (le_trans hmul (Nat.le_add_left _ _))
  exact strictMono_nat_of_lt_succ step

theorem seq_mod2 (k : ℕ) : 2 ^ k ∣ seq k := by
  cases k with
  | zero => exact one_dvd _
  | succ k =>
    unfold seq
    let M := 2 ^ (k + 1) * 3 ^ (k + 3)
    let cop : (2 ^ (k + 1)).Coprime (3 ^ (k + 3)) :=
      (by decide : Nat.Coprime 2 3).pow (k + 1) (k + 3)
    let z := (Nat.chineseRemainder cop 0 7).val
    have hz : z ≡ 0 [MOD 2 ^ (k + 1)] := (Nat.chineseRemainder cop 0 7).property.1
    have hdvdM : 2 ^ (k + 1) ∣ M := dvd_mul_right _ _
    have hzmod : z % M % 2 ^ (k + 1) = z % 2 ^ (k + 1) := Nat.mod_mod_of_dvd _ hdvdM
    have h0 : z % 2 ^ (k + 1) = 0 := by simpa [Nat.ModEq] using hz
    exact Nat.dvd_of_mod_eq_zero (by
      rw [Nat.add_mod, hzmod, h0, zero_add]
      have hdvd2 : 2 ^ (k + 1) ∣ M * (seq k + 1) := dvd_mul_of_dvd_left hdvdM _
      rw [Nat.mod_eq_zero_of_dvd hdvd2, Nat.zero_mod])

theorem seq_mod3 (k : ℕ) : seq k ≡ 7 [MOD 3 ^ (k + 2)] := by
  cases k with
  | zero => exact Nat.ModEq.refl 7
  | succ k =>
    unfold seq
    let M := 2 ^ (k + 1) * 3 ^ (k + 3)
    let cop : (2 ^ (k + 1)).Coprime (3 ^ (k + 3)) :=
      (by decide : Nat.Coprime 2 3).pow (k + 1) (k + 3)
    let z := (Nat.chineseRemainder cop 0 7).val
    have hz : z ≡ 7 [MOD 3 ^ (k + 3)] := (Nat.chineseRemainder cop 0 7).property.2
    have hdvdM : 3 ^ (k + 3) ∣ M := dvd_mul_left _ _
    have hzmod : z % M % 3 ^ (k + 3) = z % 3 ^ (k + 3) := Nat.mod_mod_of_dvd _ hdvdM
    change (z % M + M * (seq k + 1)) % 3 ^ (k + 3) = 7 % 3 ^ (k + 3)
    rw [Nat.add_mod, hzmod, Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_left hdvdM _), add_zero, Nat.mod_mod]
    exact hz

theorem seq_mod2_ge {K k : ℕ} (hk : K ≤ k) : 2 ^ K ∣ seq k :=
  (Nat.pow_dvd_pow 2 hk).trans (seq_mod2 k)

theorem seq_mod3_ge {K k : ℕ} (hk : K ≤ k) : seq k ≡ 7 [MOD 3 ^ (K + 2)] :=
  (seq_mod3 k).of_dvd (Nat.pow_dvd_pow 3 (by omega))

theorem seq_ge_seven (k : ℕ) : 7 ≤ seq k := by
  induction k with
  | zero => decide
  | succ k ih =>
    have hlt : seq k < seq (k + 1) := seq_strictMono (Nat.lt_succ_self k)
    omega

theorem seq_ge_id (k : ℕ) : k ≤ seq k := by
  induction k with
  | zero => decide
  | succ k ih =>
    have hlt : seq k < seq (k + 1) := seq_strictMono (Nat.lt_succ_self k)
    omega

def InfOften (S : ℕ → Prop) : Prop := ∀ N, ∃ k, N ≤ k ∧ S k

theorem infOften_mono {S T : ℕ → Prop} (hS : InfOften S) (hsub : ∀ k, S k → T k) :
    InfOften T := by
  intro N
  obtain ⟨k, hk, hSk⟩ := hS N
  exact ⟨k, hk, hsub k hSk⟩

theorem infOften_ge {S : ℕ → Prop} (hS : InfOften S) (M : ℕ) :
    InfOften (fun k => S k ∧ M ≤ k) := by
  intro N
  obtain ⟨k, hk, hSk⟩ := hS (max N M)
  exact ⟨k, le_trans (le_max_left N M) hk, hSk, le_trans (le_max_right N M) hk⟩

theorem finset_infOften_pigeonhole {α : Type*} [DecidableEq α]
    (s : Finset α) (S : ℕ → Prop) (hS : InfOften S) (f : ℕ → α)
    (hf : ∀ k, S k → f k ∈ s) :
    ∃ a ∈ s, InfOften (fun k => S k ∧ f k = a) := by
  induction s using Finset.induction_on generalizing S with
  | empty =>
    obtain ⟨k, _, hk⟩ := hS 0
    exact absurd (hf k hk) (by simp)
  | @insert a s ha ih =>
    by_cases h : InfOften (fun k => S k ∧ f k = a)
    · exact ⟨a, Finset.mem_insert_self a s, h⟩
    · simp only [InfOften, not_forall, not_exists, not_and] at h
      obtain ⟨N₀, hN₀⟩ := h
      let S' : ℕ → Prop := fun k => S k ∧ N₀ ≤ k
      have hS' : InfOften S' := infOften_ge hS N₀
      have hf' : ∀ k, S' k → f k ∈ s := by
        intro k ⟨hk, hkN⟩
        rcases Finset.mem_insert.mp (hf k hk) with heq | hmem
        · exact False.elim (hN₀ k hkN hk heq)
        · exact hmem
      obtain ⟨b, hb, hSb⟩ := ih S' hS' hf'
      exact ⟨b, Finset.mem_insert_of_mem hb, infOften_mono hSb fun k ⟨⟨hk, _⟩, hfk⟩ => ⟨hk, hfk⟩⟩

theorem list_infOften_pigeonhole {α : Type*} [DecidableEq α]
    (l : List α) (S : ℕ → Prop) (hS : InfOften S) (f : ℕ → α)
    (hf : ∀ k, S k → f k ∈ l) :
    ∃ a ∈ l, InfOften (fun k => S k ∧ f k = a) := by
  obtain ⟨a, ha, hSa⟩ := finset_infOften_pigeonhole l.toFinset S hS f
    (fun k hk => List.mem_toFinset.mpr (hf k hk))
  exact ⟨a, List.mem_toFinset.mp ha, hSa⟩

theorem list_bounded_infOften_pigeonhole {α : Type*} [DecidableEq α]
    (U : Finset α) (L : ℕ) :
    ∀ (S : ℕ → Prop) (_ : InfOften S) (g : ℕ → List α),
      (∀ k, S k → (g k).length ≤ L ∧ ∀ a ∈ g k, a ∈ U) →
      ∃ p : List α, p.length ≤ L ∧ InfOften (fun k => S k ∧ g k = p) := by
  induction L with
  | zero =>
    intro S hS g hg
    refine ⟨[], le_rfl, infOften_mono hS fun k hk => ⟨hk, List.eq_nil_of_length_eq_zero (by have := (hg k hk).1; omega)⟩⟩
  | succ L ih =>
    intro S hS g hg
    by_cases hnil : InfOften (fun k => S k ∧ g k = [])
    · exact ⟨[], Nat.zero_le _, hnil⟩
    · simp only [InfOften, not_forall, not_exists, not_and] at hnil
      obtain ⟨N₀, hN₀⟩ := hnil
      let S' : ℕ → Prop := fun k => S k ∧ N₀ ≤ k
      have hS' : InfOften S' := infOften_ge hS N₀
      have hU : ∀ k, S' k → ∃ a ∈ U, (g k).head? = some a := by
        intro k ⟨hk, hkN⟩
        cases hgk : g k with
        | nil => exact False.elim (hN₀ k hkN hk hgk)
        | cons a tl =>
          refine ⟨a, (hg k hk).2 a (by rw [hgk]; exact List.mem_cons_self), rfl⟩
      obtain ⟨opt, hopt, hSopt⟩ := finset_infOften_pigeonhole (U.image some) S' hS' (fun k => (g k).head?)
        (fun k hk => by
          obtain ⟨a, ha, hha⟩ := hU k hk
          exact Finset.mem_image.mpr ⟨a, ha, hha.symm⟩)
      obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hopt
      obtain ⟨tl, htl_len, hStl⟩ := ih (fun k => S' k ∧ (g k).head? = some a) hSopt (fun k => (g k).tail)
        (fun k ⟨⟨hk, _⟩, hhd⟩ => by
          cases hgk : g k with
          | nil => rw [hgk] at hhd; simp at hhd
          | cons x xs =>
            have hlen := (hg k hk).1
            rw [hgk] at hlen
            refine ⟨by simp at hlen ⊢; omega, fun y hy => (hg k hk).2 y (by rw [hgk]; exact List.mem_cons_of_mem x hy)⟩)
      refine ⟨a :: tl, by simp; omega, infOften_mono hStl fun k ⟨⟨⟨hk, _⟩, hhd⟩, htail⟩ => ⟨hk, ?_⟩⟩
      cases hgk : g k with
      | nil => rw [hgk] at hhd; simp at hhd
      | cons x xs =>
        rw [hgk] at hhd htail
        simp at hhd htail
        rw [hhd, htail]

/-! ## Section 5: Bridging `shortcutStep` on `seq` to affine identities & 3-integrality -/

theorem shortcutStep_cast (n : ℕ) :
    ((shortcutStep n : ℕ) : ℚ) =
      if n % 2 = 0 then (n : ℚ) / 2 else (3 * (n : ℚ) + 1) / 2 := by
  unfold shortcutStep
  by_cases hev : Even n
  · rw [ite_eq_left hev]
    rw [Nat.even_iff] at hev
    rw [ite_eq_left hev]
    have h2 : 2 * (n / 2) = n := by omega
    have h2q : (2 : ℚ) * ((n / 2 : ℕ) : ℚ) = (n : ℚ) := by exact_mod_cast h2
    linarith
  · rw [ite_eq_right hev]
    rw [Nat.even_iff] at hev
    rw [ite_eq_right hev]
    have hmod : n % 2 = 1 := by omega
    have eq1 : 2 * ((3 * n + 1) / 2 : ℕ) = 3 * n + 1 := by omega
    have eq2 : (2 : ℚ) * (((3 * n + 1) / 2 : ℕ) : ℚ) = 3 * (n : ℚ) + 1 := by exact_mod_cast eq1
    linarith

theorem shortcut_iter_eval :
    ∀ (t : ℕ) (S : ℕ → Prop) (_hS : InfOften S) (Y : Aff) (n : ℕ → ℕ),
      (∀ k, S k → (n k : ℚ) = evalAff Y (seq k)) →
      ∃ (w : List Bool), w.length = t ∧ LegalWord w Y.c ∧
        InfOften (fun k => S k ∧ ((shortcutStep^[t] (n k) : ℕ) : ℚ) = evalAff (applyWord w Y) (seq k))
  | 0, S, hS, Y, n, hn => ⟨[], rfl, trivial, infOften_mono hS fun k hk => ⟨hk, by simpa [applyWord] using hn k hk⟩⟩
  | t + 1, S, hS, Y, n, hn => by
    let K := Nat.log2 Y.slope.den + 1
    have hden : Y.slope.den < 2 ^ K := Nat.lt_log2_self
    let S₁ : ℕ → Prop := fun k => S k ∧ K + 1 ≤ k
    have hS₁ : InfOften S₁ := infOften_ge hS (K + 1)
    have h2ev : ∀ k, S₁ k → IsTwoEven (Y.slope * (seq k : ℚ)) := by
      intro k ⟨_, hk⟩
      exact mul_pow2_isTwoEven (seq k) hden (seq_mod2_ge hk)
    have hY2int : IsTwoInt Y.c := by
      obtain ⟨k, _, hk⟩ := hS₁ 0
      have hnk := hn k hk.1
      have hsub : Y.c = (n k : ℚ) - Y.slope * (seq k : ℚ) := by
        rw [hnk]; unfold evalAff; ring
      rw [hsub]
      exact isTwoInt_sub (isTwoInt_nat (n k)) (isTwoEven_to_int (h2ev k hk))
    rcases isTwoInt_cases hY2int with hYc | hYc
    · have hstep : ∀ k, S₁ k → ((shortcutStep (n k) : ℕ) : ℚ) = evalAff (stepAff false Y) (seq k) := by
        intro k hk
        have hevn : IsTwoEven (n k : ℚ) := by
          have : (n k : ℚ) = Y.c + Y.slope * (seq k : ℚ) := hn k hk.1
          rw [this]
          exact (isTwoInt_add_even hY2int (h2ev k hk)).1.mpr hYc
        have hpar : n k % 2 = 0 := by
          by_contra hne
          exact isTwoEven_not_odd hevn (isTwoOdd_of_odd_nat (n k) (by omega))
        rw [shortcutStep_cast, ite_eq_left hpar, hn k hk.1]
        simp [stepAff, evalAff]; ring
      obtain ⟨w, hwlen, hwleg, hSw⟩ := shortcut_iter_eval t S₁ hS₁ (stepAff false Y) (fun k => shortcutStep (n k)) hstep
      refine ⟨false :: w, by simp [hwlen], ⟨hYc, hwleg⟩, ?_⟩
      refine infOften_mono hSw fun k ⟨⟨hkS, _⟩, hiter⟩ => ⟨hkS, ?_⟩
      rw [Function.iterate_succ_apply]
      exact hiter
    · have hstep : ∀ k, S₁ k → ((shortcutStep (n k) : ℕ) : ℚ) = evalAff (stepAff true Y) (seq k) := by
        intro k hk
        have hoddn : IsTwoOdd (n k : ℚ) := by
          have : (n k : ℚ) = Y.c + Y.slope * (seq k : ℚ) := hn k hk.1
          rw [this]
          exact (isTwoInt_add_even hY2int (h2ev k hk)).2.mpr hYc
        have hpar : n k % 2 ≠ 0 := by
          intro he
          exact isTwoEven_not_odd (isTwoEven_of_even_nat (n k) he) hoddn
        rw [shortcutStep_cast, ite_eq_right hpar, hn k hk.1]
        simp [stepAff, evalAff]; ring
      obtain ⟨w, hwlen, hwleg, hSw⟩ := shortcut_iter_eval t S₁ hS₁ (stepAff true Y) (fun k => shortcutStep (n k)) hstep
      refine ⟨true :: w, by simp [hwlen], ⟨hYc, hwleg⟩, ?_⟩
      refine infOften_mono hSw fun k ⟨⟨hkS, _⟩, hiter⟩ => ⟨hkS, ?_⟩
      rw [Function.iterate_succ_apply]
      exact hiter

theorem aff_eq_of_infOften {S : ℕ → Prop} (hS : InfOften S) {A B : Aff}
    (h : ∀ k, S k → evalAff A (seq k) = evalAff B (seq k)) : A = B := by
  obtain ⟨k₁, _, hk₁⟩ := hS 0
  obtain ⟨k₂, _, hk₂⟩ := hS (k₁ + 1)
  have hlt : seq k₁ < seq k₂ := seq_strictMono (by omega)
  have hne : (seq k₂ : ℚ) - (seq k₁ : ℚ) ≠ 0 := by
    have : (seq k₁ : ℚ) < (seq k₂ : ℚ) := by exact_mod_cast hlt
    linarith
  have e₁ := h k₁ hk₁
  have e₂ := h k₂ hk₂
  unfold evalAff at e₁ e₂
  have hsl : (A.slope - B.slope) * ((seq k₂ : ℚ) - (seq k₁ : ℚ)) = 0 := by linarith
  have hslope : A.slope = B.slope := by
    rcases mul_eq_zero.mp hsl with hs | h0
    · linarith
    · exact False.elim (hne h0)
  have hc : A.c = B.c := by rw [hslope] at e₁; linarith
  cases A; cases B; simp_all

theorem isThreeInt_of_seq {S : ℕ → Prop} (hS : InfOften S) (Y : Aff)
    (h : ∀ k, S k → ∃ n : ℕ, (n : ℚ) = evalAff Y (seq k) ∧ n % 9 = 1) :
    IsThreeInt (evalAff Y 7) ∧ IsThreeInt ((evalAff Y 7 - 1) / 9) := by
  let K := Y.slope.den + 1
  have hden : Y.slope.den < 3 ^ K := by
    have hk : Y.slope.den < 2 ^ Y.slope.den := Nat.lt_two_pow_self
    have h23 : 2 ^ Y.slope.den < 3 ^ (Y.slope.den + 1) := by
      calc 2 ^ Y.slope.den ≤ 3 ^ Y.slope.den := Nat.pow_le_pow_left (by decide) _
        _ < 3 ^ (Y.slope.den + 1) := Nat.pow_lt_pow_right (by decide : 1 < 3) (Nat.lt_succ_self _)
    exact lt_trans hk h23
  obtain ⟨k, hk, hkS⟩ := hS (K + 2)
  obtain ⟨n, hnk, hn9⟩ := h k hkS
  have hdiff3 := isThreeInt_mul_pow3_diff (seq k) 7 hden (seq_mod3_ge (show K ≤ k by omega))
  have heq : (evalAff Y 7 - 1) / 9 = ((n / 9 : ℕ) : ℚ) - (Y.slope * ((seq k : ℚ) - 7)) / 9 := by
    have hn1 : (n : ℚ) = 9 * ((n / 9 : ℕ) : ℚ) + 1 := by exact_mod_cast (by omega : n = 9 * (n / 9) + 1)
    unfold evalAff at hnk ⊢
    linarith
  have h3_div9 : IsThreeInt ((evalAff Y 7 - 1) / 9) := by
    rw [heq]
    exact isThreeInt_sub (isThreeInt_nat _) hdiff3
  have h3_7 : IsThreeInt (evalAff Y 7) := by
    have : evalAff Y 7 = 9 * ((evalAff Y 7 - 1) / 9) + 1 := by ring
    rw [this]
    exact isThreeInt_add (isThreeInt_mul (isThreeInt_int 9) h3_div9) (isThreeInt_int 1)
  exact ⟨h3_7, h3_div9⟩

/-! ## Section 6: Sound finite-fee-table recursive affine covers (§1 & §3) -/

structure AffineHelper where
  u : ℚ
  v : ℚ
  hu : 0 < u
  deriving DecidableEq

structure AffineCell where
  m : ℕ
  n : ℕ
  rem : ℕ
  threshold : ℕ
  maxClock : ℕ
  helpers : List AffineHelper
  deriving DecidableEq

inductive Endpt (k : ℕ) where
  | caller : Bool → Endpt k
  | helper : Fin k → Bool → Endpt k
  deriving DecidableEq

inductive EdgeStep (k : ℕ) where
  | contact : Endpt k → Endpt k → ℕ → ℕ → EdgeStep k
  | gate : Fin k → Bool → EdgeStep k
  deriving DecidableEq

def stepSrc {k : ℕ} : EdgeStep k → Endpt k
  | .contact e₁ _ _ _ => e₁
  | .gate i dir => .helper i dir

def stepDst {k : ℕ} : EdgeStep k → Endpt k
  | .contact _ e₂ _ _ => e₂
  | .gate i dir => .helper i (!dir)

def ValidChain (k : ℕ) : Endpt k → List (EdgeStep k) → Prop
  | cur, [] => cur = .caller true
  | cur, s :: ss => stepSrc s = cur ∧ ValidChain k (stepDst s) ss

def evalEndpt (helpers : List AffineHelper) (b : ℕ) : Endpt helpers.length → ℚ
  | .caller false => (b : ℚ)
  | .caller true => (9 * b - 1 : ℚ)
  | .helper idx false => (helpers.get idx).u * (b : ℚ) + (helpers.get idx).v
  | .helper idx true => 9 * ((helpers.get idx).u * (b : ℚ) + (helpers.get idx).v) - 1

def formEndpt (helpers : List AffineHelper) (B : Aff) : Endpt helpers.length → Aff
  | .caller false => B
  | .caller true => upperAff B
  | .helper idx false => compAff (helpers.get idx).u (helpers.get idx).v B
  | .helper idx true => upperAff (compAff (helpers.get idx).u (helpers.get idx).v B)

theorem eval_formEndpt (helpers : List AffineHelper) (B : Aff) (x : ℚ) (b : ℕ)
    (hb : (b : ℚ) = evalAff B x) (e : Endpt helpers.length) :
    evalEndpt helpers b e = evalAff (formEndpt helpers B e) x := by
  cases e with
  | caller upper =>
    cases upper <;> simp [evalEndpt, formEndpt, hb, eval_upperAff]
  | helper idx upper =>
    cases upper <;> simp [evalEndpt, formEndpt, hb, eval_compAff, eval_upperAff]

def StepHolds (C : AffineCell) (b : ℕ) : EdgeStep C.helpers.length → Prop
  | .contact e₁ e₂ t₁ t₂ =>
    t₁ ≤ C.maxClock ∧ t₂ ≤ C.maxClock ∧
    ∃ x₁ x₂ : ℕ, (x₁ : ℚ) = evalEndpt C.helpers b e₁ ∧
                 (x₂ : ℚ) = evalEndpt C.helpers b e₂ ∧
                 shortcutStep^[t₁] x₁ = shortcutStep^[t₂] x₂
  | .gate _ _ => True

def AffineCell.Covers (w : ℕ → ℚ) (C : AffineCell) (b : ℕ) : Prop :=
  b % (2 ^ C.m * 3 ^ C.n) = C.rem ∧
  C.threshold ≤ b ∧
  (∀ g ∈ C.helpers, ∃ c : ℕ, 0 < c ∧ (c : ℚ) = g.u * (b : ℚ) + g.v ∧ c % 9 = 1 ∧
    w c * (c : ℚ) < w b * (b : ℚ)) ∧
  ∃ steps : List (EdgeStep C.helpers.length),
    ValidChain C.helpers.length (.caller false) steps ∧ ∀ s ∈ steps, StepHolds C b s

/-! ### Shortening any valid chain to bounded length (≤ 2 * helpers.length + 1) -/

private def allEndpts (k : ℕ) : Finset (Endpt k) :=
  ({Endpt.caller false, Endpt.caller true} : Finset (Endpt k)) ∪
    (Finset.univ.image (fun i : Fin k => Endpt.helper i false)) ∪
    (Finset.univ.image (fun i : Fin k => Endpt.helper i true))

private theorem mem_allEndpts (k : ℕ) (e : Endpt k) : e ∈ allEndpts k := by
  cases e with
  | caller b => cases b <;> simp [allEndpts]
  | helper i b => cases b <;> simp [allEndpts]

private theorem card_allEndpts (k : ℕ) : (allEndpts k).card ≤ 2 * k + 2 := by
  have h1 : ({Endpt.caller false, Endpt.caller true} : Finset (Endpt k)).card ≤ 2 :=
    (Finset.card_insert_le _ _).trans (by simp)
  have h2 : (Finset.univ.image (fun i : Fin k => Endpt.helper i false)).card ≤ k :=
    (Finset.card_image_le).trans (by simp)
  have h3 : (Finset.univ.image (fun i : Fin k => Endpt.helper i true)).card ≤ k :=
    (Finset.card_image_le).trans (by simp)
  unfold allEndpts
  have u1 := Finset.card_union_le
    ({Endpt.caller false, Endpt.caller true} ∪ Finset.univ.image (fun i : Fin k => Endpt.helper i false))
    (Finset.univ.image (fun i : Fin k => Endpt.helper i true))
  have u2 := Finset.card_union_le
    ({Endpt.caller false, Endpt.caller true} : Finset (Endpt k))
    (Finset.univ.image (fun i : Fin k => Endpt.helper i false))
  omega

private def chainVerts {k : ℕ} (cur : Endpt k) : List (EdgeStep k) → List (Endpt k)
  | [] => [cur]
  | s :: ss => cur :: chainVerts (stepDst s) ss

private theorem chainVerts_len {k : ℕ} (cur : Endpt k) (ss : List (EdgeStep k)) :
    (chainVerts cur ss).length = ss.length + 1 := by
  induction ss generalizing cur with
  | nil => rfl
  | cons s ss ih => simp [chainVerts, ih]

private theorem find_suffix {k : ℕ} (v : Endpt k) :
    ∀ (w : Endpt k) (ys : List (EdgeStep k)),
      ValidChain k w ys → v ∈ chainVerts w ys → (chainVerts w ys).Nodup →
      ∃ tail : List (EdgeStep k), tail.length ≤ ys.length ∧
        ValidChain k v tail ∧ (∀ x ∈ tail, x ∈ ys) ∧ (chainVerts v tail).Nodup
  | w, [], hval, hwmem, hnd => by
    simp only [chainVerts, List.mem_singleton] at hwmem
    subst hwmem
    exact ⟨[], le_rfl, hval, fun _ hx => by simp at hx, by simp [chainVerts]⟩
  | w, s :: ss, hval, hwmem, hnd => by
    simp only [chainVerts, List.mem_cons, List.nodup_cons] at hwmem hnd
    rcases hwmem with rfl | hmem2
    · exact ⟨s :: ss, le_rfl, hval, fun _ hx => hx, by simpa [chainVerts, List.nodup_cons] using hnd⟩
    · obtain ⟨tail, htlen, htval, htmem, htnd⟩ :=
        find_suffix v (stepDst s) ss hval.2 hmem2 hnd.2
      exact ⟨tail, Nat.le_trans htlen (Nat.le_succ _), htval,
        fun x hx => List.mem_cons_of_mem s (htmem x hx), htnd⟩

private theorem shorten_validChain {k : ℕ} (P : EdgeStep k → Prop) :
    ∀ (cur : Endpt k) (ss : List (EdgeStep k)),
      ValidChain k cur ss → (∀ s ∈ ss, P s) →
      ∃ ss' : List (EdgeStep k), ss'.length ≤ 2 * k + 1 ∧
        ValidChain k cur ss' ∧ (∀ s ∈ ss', P s) := by
  have core : ∀ (cur : Endpt k) (ss : List (EdgeStep k)),
      ValidChain k cur ss → (∀ s ∈ ss, P s) →
      ∃ ss' : List (EdgeStep k), ValidChain k cur ss' ∧ (∀ s ∈ ss', P s) ∧ (chainVerts cur ss').Nodup := by
    intro cur ss
    induction ss generalizing cur with
    | nil =>
      intro hval _
      exact ⟨[], hval, fun _ hx => by simp at hx, by simp [chainVerts]⟩
    | cons s ss ih =>
      intro hval hP
      obtain ⟨ss₁, hval₁, hP₁, hnd₁⟩ :=
        ih (stepDst s) hval.2 (fun x hx => hP x (List.mem_cons_of_mem s hx))
      by_cases hmem : cur ∈ chainVerts (stepDst s) ss₁
      · obtain ⟨tail, _, htval, htmem, htnd⟩ := find_suffix cur (stepDst s) ss₁ hval₁ hmem hnd₁
        exact ⟨tail, htval, fun x hx => hP₁ x (htmem x hx), htnd⟩
      · refine ⟨s :: ss₁, ⟨hval.1, hval₁⟩, ?_, ?_⟩
        · intro x hx
          rcases List.mem_cons.mp hx with rfl | hx₁
          · exact hP x List.mem_cons_self
          · exact hP₁ x hx₁
        · simp only [chainVerts, List.nodup_cons]
          exact ⟨hmem, hnd₁⟩
  intro cur ss hval hP
  obtain ⟨ss', hval', hP', hnd'⟩ := core cur ss hval hP
  have h1 := List.toFinset_card_of_nodup hnd'
  have h2 : (chainVerts cur ss').toFinset ⊆ allEndpts k := by
    intro e _
    exact mem_allEndpts k e
  have h3 := Finset.card_le_card h2
  have hcv := chainVerts_len cur ss'
  have hce := card_allEndpts k
  exact ⟨ss', by omega, hval', hP'⟩

private def allEdgeSteps (k maxClock : ℕ) : Finset (EdgeStep k) :=
  (((allEndpts k ×ˢ allEndpts k) ×ˢ (Finset.range (maxClock + 1) ×ˢ Finset.range (maxClock + 1))).image
    (fun p => EdgeStep.contact p.1.1 p.1.2 p.2.1 p.2.2)) ∪
  (((Finset.univ : Finset (Fin k)) ×ˢ ({false, true} : Finset Bool)).image
    (fun p => EdgeStep.gate p.1 p.2))

private theorem mem_allEdgeSteps {C : AffineCell} {b : ℕ} {s : EdgeStep C.helpers.length}
    (hs : StepHolds C b s) : s ∈ allEdgeSteps C.helpers.length C.maxClock := by
  cases s with
  | contact e₁ e₂ t₁ t₂ =>
    obtain ⟨ht₁, ht₂, _⟩ := hs
    simp only [allEdgeSteps, Finset.mem_union, Finset.mem_image, Finset.mem_product,
      Finset.mem_range]
    exact Or.inl ⟨((e₁, e₂), (t₁, t₂)), ⟨⟨mem_allEndpts _ e₁, mem_allEndpts _ e₂⟩,
      ⟨by dsimp only; omega, by dsimp only; omega⟩⟩, rfl⟩
  | gate idx dir =>
    simp only [allEdgeSteps, Finset.mem_union, Finset.mem_image, Finset.mem_product]
    refine Or.inr ⟨(idx, dir), ⟨Finset.mem_univ idx, ?_⟩, rfl⟩
    cases dir <;> simp

private theorem exists_crossing_gate {k : ℕ} (L : Endpt k → Prop)
    (hdiff : L (.caller false) ≠ L (.caller true)) :
    ∀ (cur : Endpt k) (steps : List (EdgeStep k)),
      ValidChain k cur steps → L cur ≠ L (.caller true) →
      (∀ e₁ e₂ t₁ t₂, EdgeStep.contact e₁ e₂ t₁ t₂ ∈ steps → (L e₁ ↔ L e₂)) →
      ∃ idx : Fin k, L (.helper idx false) ≠ L (.helper idx true)
  | cur, [], hval, hne, _ => by
    simp only [ValidChain] at hval
    subst cur
    exact False.elim (hne rfl)
  | cur, s :: ss, hval, hne, hcon => by
    cases s with
    | contact e₁ e₂ t₁ t₂ =>
      simp only [ValidChain, stepSrc, stepDst] at hval
      have heq := hcon e₁ e₂ t₁ t₂ List.mem_cons_self
      rw [hval.1] at heq
      apply exists_crossing_gate L hdiff e₂ ss hval.2
      · intro h2; apply hne; exact eq_iff_iff.mpr (heq.trans (eq_iff_iff.mp h2))
      · intro a b ta tb hm
        exact hcon a b ta tb (List.mem_cons_of_mem _ hm)
    | gate idx dir =>
      simp only [ValidChain, stepSrc, stepDst] at hval
      by_cases hg : L (.helper idx dir) = L (.helper idx (!dir))
      · apply exists_crossing_gate L hdiff (.helper idx (!dir)) ss hval.2
        · intro h2; apply hne; rw [← hval.1, hg, h2]
        · intro a b ta tb hm
          exact hcon a b ta tb (List.mem_cons_of_mem _ hm)
      · cases dir
        · exact ⟨idx, hg⟩
        · exact ⟨idx, Ne.symm hg⟩

private structure DescentState (F : Finset ℚ) (w_fn : ℕ → ℚ) where
  form : Aff
  w : ℚ
  S : ℕ → Prop
  hw : w ∈ F
  hInf : InfOften S
  hSlope : 0 < form.slope
  hCross : Crossing form
  hEval : ∀ k, S k → ∃ b : ℕ, 0 < b ∧ (b : ℚ) = evalAff form (seq k) ∧ b % 9 = 1 ∧ w_fn b = w

private theorem lex_drop_of_seq {S : ℕ → Prop} (hS : InfOften S)
    {w₀ w₁ : ℚ} {A₀ A₁ : Aff}
    (h : ∀ k, S k → w₁ * evalAff A₁ (seq k) < w₀ * evalAff A₀ (seq k)) :
    w₁ * A₁.slope < w₀ * A₀.slope ∨
      (w₁ * A₁.slope = w₀ * A₀.slope ∧ w₁ * A₁.c < w₀ * A₀.c) := by
  by_cases hlt : w₁ * A₁.slope < w₀ * A₀.slope
  · exact Or.inl hlt
  · by_cases heq : w₁ * A₁.slope = w₀ * A₀.slope
    · refine Or.inr ⟨heq, ?_⟩
      obtain ⟨k, _, hk⟩ := hS 0
      have hlt_k := h k hk
      unfold evalAff at hlt_k
      have : w₁ * A₁.c + (w₁ * A₁.slope) * (seq k : ℚ) <
             w₀ * A₀.c + (w₀ * A₀.slope) * (seq k : ℚ) := by linarith
      rw [heq] at this
      linarith
    · have hgt : w₀ * A₀.slope < w₁ * A₁.slope := lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm heq)
      have hdiff : 0 < w₁ * A₁.slope - w₀ * A₀.slope := by linarith
      obtain ⟨N, hN⟩ := exists_nat_gt ((w₀ * A₀.c - w₁ * A₁.c) / (w₁ * A₁.slope - w₀ * A₀.slope))
      obtain ⟨k, hkge, hkS⟩ := hS N
      have hseqN : (N : ℚ) ≤ (seq k : ℚ) := by exact_mod_cast le_trans hkge (seq_ge_id k)
      have hlt_k := h k hkS
      unfold evalAff at hlt_k
      have hmul : w₀ * A₀.c - w₁ * A₁.c < (w₁ * A₁.slope - w₀ * A₀.slope) * (seq k : ℚ) := by
        have h1 : (w₀ * A₀.c - w₁ * A₁.c) / (w₁ * A₁.slope - w₀ * A₀.slope) < (seq k : ℚ) := by linarith
        linarith [(div_lt_iff₀ hdiff).mp h1]
      linarith

theorem no_finite_recursive_affine_cover
    (F : Finset ℚ) (hFne : F.Nonempty) (hFpos : ∀ w ∈ F, (0 : ℚ) < w)
    (w_fn : ℕ → ℚ) (hw_mem : ∀ c, w_fn c ∈ F)
    (cells : List AffineCell)
    (N₀ : ℕ)
    (hcover : ∀ b : ℕ, N₀ ≤ b → b % 9 = 1 → ∃ C ∈ cells, C.Covers w_fn b) :
    False := by
  have hcells_ne : cells ≠ [] := by
    intro hemp
    let b := 9 * (N₀ + 1) + 1
    obtain ⟨C, hCm, _⟩ := hcover b (by omega) (by omega)
    rw [hemp] at hCm
    simp at hCm
  have step_state : ∀ st : DescentState F w_fn,
      ∃ (C : AffineCell) (g : AffineHelper) (st' : DescentState F w_fn),
        C ∈ cells ∧ g ∈ C.helpers ∧
        st'.form = compAff g.u g.v st.form ∧
        (st'.w * st'.form.slope < st.w * st.form.slope ∨
          (st'.w * st'.form.slope = st.w * st.form.slope ∧
           st'.w * st'.form.c - st.w * st.form.c = st'.w * g.v ∧
           st'.w * st'.form.c < st.w * st.form.c)) := by
    intro st
    have hK₀ : ∃ K₀ : ℕ, ∀ k, K₀ ≤ k → st.S k → ∀ b : ℕ, (b : ℚ) = evalAff st.form (seq k) → N₀ ≤ b := by
      obtain ⟨M, hM⟩ := exists_nat_gt (((N₀ : ℚ) - st.form.c) / st.form.slope)
      refine ⟨M, fun k hk hSk b hb => ?_⟩
      have hseq : (M : ℚ) ≤ (seq k : ℚ) := by exact_mod_cast le_trans hk (seq_ge_id k)
      have hgt : ((N₀ : ℚ) - st.form.c) / st.form.slope < (seq k : ℚ) := lt_of_lt_of_le hM hseq
      have hprod : (N₀ : ℚ) - st.form.c < st.form.slope * (seq k : ℚ) := by
        rw [div_lt_iff₀ st.hSlope] at hgt
        linarith
      have hbQ : (N₀ : ℚ) < (b : ℚ) := by
        rw [hb]; unfold evalAff; linarith
      exact Nat.le_of_lt (by exact_mod_cast hbQ)
    obtain ⟨K₀, hK₀⟩ := hK₀
    let S₁ : ℕ → Prop := fun k => st.S k ∧ K₀ ≤ k
    have hS₁ : InfOften S₁ := infOften_ge st.hInf K₀
    have hcell_exists : ∀ k, S₁ k → ∃ C ∈ cells,
        ∃ b : ℕ, 0 < b ∧ (b : ℚ) = evalAff st.form (seq k) ∧ b % 9 = 1 ∧ w_fn b = st.w ∧ C.Covers w_fn b := by
      intro k ⟨hkS, hkK⟩
      obtain ⟨b, hbpos, hbeq, hb9, hbw⟩ := st.hEval k hkS
      obtain ⟨C, hCm, hCcov⟩ := hcover b (hK₀ k hkK hkS b hbeq) hb9
      exact ⟨C, hCm, b, hbpos, hbeq, hb9, hbw, hCcov⟩
    let pickCell : ℕ → AffineCell := fun k =>
      if hk : S₁ k then (hcell_exists k hk).choose else cells.head hcells_ne
    obtain ⟨C, hCm, hS₂⟩ := list_infOften_pigeonhole cells S₁ hS₁ pickCell (fun k hk => by
      dsimp only [pickCell]; rw [dite_eq_left hk]
      exact (hcell_exists k hk).choose_spec.1)
    let S₂ : ℕ → Prop := fun k => S₁ k ∧ pickCell k = C
    have hCcov_S₂ : ∀ k, S₂ k →
        ∃ b : ℕ, 0 < b ∧ (b : ℚ) = evalAff st.form (seq k) ∧ b % 9 = 1 ∧ w_fn b = st.w ∧ C.Covers w_fn b := by
      intro k ⟨hkS₁, hpick⟩
      have hsp := (hcell_exists k hkS₁).choose_spec.2
      have hCe : (hcell_exists k hkS₁).choose = C := by
        dsimp only [pickCell] at hpick; rwa [dite_eq_left hkS₁] at hpick
      rwa [hCe] at hsp
    have hshort_exists : ∀ k, S₂ k →
        ∃ steps : List (EdgeStep C.helpers.length),
          steps.length ≤ 2 * C.helpers.length + 1 ∧
          ValidChain C.helpers.length (.caller false) steps ∧
          (∀ s ∈ steps, s ∈ allEdgeSteps C.helpers.length C.maxClock) ∧
          ∃ b : ℕ, 0 < b ∧ (b : ℚ) = evalAff st.form (seq k) ∧ b % 9 = 1 ∧ w_fn b = st.w ∧
            (∀ g ∈ C.helpers, ∃ c : ℕ, 0 < c ∧ (c : ℚ) = g.u * (b : ℚ) + g.v ∧ c % 9 = 1 ∧
              w_fn c * (c : ℚ) < w_fn b * (b : ℚ)) ∧
            (∀ s ∈ steps, StepHolds C b s) := by
      intro k hk
      obtain ⟨b, hbpos, hbeq, hb9, hbw, _, _, hhelpers, steps, hval, hholds⟩ := hCcov_S₂ k hk
      obtain ⟨steps', hlen', hval', hholds'⟩ :=
        shorten_validChain (StepHolds C b) (.caller false) steps hval hholds
      exact ⟨steps', hlen', hval', fun s hs => mem_allEdgeSteps (hholds' s hs),
        b, hbpos, hbeq, hb9, hbw, hhelpers, hholds'⟩
    let pickSteps : ℕ → List (EdgeStep C.helpers.length) := fun k =>
      if hk : S₂ k then (hshort_exists k hk).choose else []
    obtain ⟨steps, _, hS₃⟩ := list_bounded_infOften_pigeonhole
      (allEdgeSteps C.helpers.length C.maxClock) (2 * C.helpers.length + 1)
      S₂ hS₂ pickSteps (fun k hk => by
        dsimp only [pickSteps]; rw [dite_eq_left hk]
        have hsp := (hshort_exists k hk).choose_spec
        exact ⟨hsp.1, hsp.2.2.1⟩)
    let S₃ : ℕ → Prop := fun k => S₂ k ∧ pickSteps k = steps
    have hsteps_valid : ValidChain C.helpers.length (.caller false) steps := by
      obtain ⟨k₀, _, hk₂, hpk⟩ := hS₃ 0
      have hsp := (hshort_exists k₀ hk₂).choose_spec
      have hst_eq : (hshort_exists k₀ hk₂).choose = steps := by
        dsimp only [pickSteps] at hpk; rwa [dite_eq_left hk₂] at hpk
      exact hst_eq ▸ hsp.2.1
    have hcon : ∀ e₁ e₂ t₁ t₂, EdgeStep.contact e₁ e₂ t₁ t₂ ∈ steps →
        (Labelled (formEndpt C.helpers st.form e₁) ↔ Labelled (formEndpt C.helpers st.form e₂)) := by
      intro e₁ e₂ t₁ t₂ hmem
      have h1 : ∀ k, S₃ k → ∃ x₁ : ℕ, (x₁ : ℚ) = evalAff (formEndpt C.helpers st.form e₁) (seq k) ∧
          ∃ x₂ : ℕ, (x₂ : ℚ) = evalAff (formEndpt C.helpers st.form e₂) (seq k) ∧
            shortcutStep^[t₁] x₁ = shortcutStep^[t₂] x₂ := by
        intro k ⟨hkS₂, hpk⟩
        have hsp := (hshort_exists k hkS₂).choose_spec
        have hst_eq : (hshort_exists k hkS₂).choose = steps := by
          dsimp only [pickSteps] at hpk; rwa [dite_eq_left hkS₂] at hpk
        obtain ⟨b, _, hbeq, _, _, _, hholds⟩ := hsp.2.2.2
        have hs := hholds (.contact e₁ e₂ t₁ t₂) (hst_eq ▸ hmem)
        obtain ⟨_, _, x₁, x₂, hx₁, hx₂, hmeet⟩ := hs
        refine ⟨x₁, ?_, x₂, ?_, hmeet⟩
        · rw [hx₁, eval_formEndpt C.helpers st.form (seq k) b hbeq e₁]
        · rw [hx₂, eval_formEndpt C.helpers st.form (seq k) b hbeq e₂]
      let x₁Of : ℕ → ℕ := fun k => if hk : S₃ k then (h1 k hk).choose else 0
      let x₂Of : ℕ → ℕ := fun k => if hk : S₃ k then (h1 k hk).choose_spec.2.choose else 0
      obtain ⟨w₁, _, hw₁_leg, hS₄⟩ := shortcut_iter_eval t₁ S₃ hS₃
        (formEndpt C.helpers st.form e₁) x₁Of (fun k hk => by
          dsimp only [x₁Of]; rw [dite_eq_left hk]
          exact (h1 k hk).choose_spec.1)
      let S₄ : ℕ → Prop := fun k => S₃ k ∧ ((shortcutStep^[t₁] (x₁Of k) : ℕ) : ℚ) =
          evalAff (applyWord w₁ (formEndpt C.helpers st.form e₁)) (seq k)
      obtain ⟨w₂, _, hw₂_leg, hS₅⟩ := shortcut_iter_eval t₂ S₄ hS₄
        (formEndpt C.helpers st.form e₂) x₂Of (fun k ⟨hk, _⟩ => by
          dsimp only [x₂Of]; rw [dite_eq_left hk]
          exact (h1 k hk).choose_spec.2.choose_spec.1)
      have heq_aff : applyWord w₁ (formEndpt C.helpers st.form e₁) =
          applyWord w₂ (formEndpt C.helpers st.form e₂) := by
        apply aff_eq_of_infOften hS₅
        intro k ⟨⟨hk₃, hiter₁⟩, hiter₂⟩
        have hmeet : shortcutStep^[t₁] (x₁Of k) = shortcutStep^[t₂] (x₂Of k) := by
          dsimp only [x₁Of, x₂Of]; rw [dite_eq_left hk₃, dite_eq_left hk₃]
          exact (h1 k hk₃).choose_spec.2.choose_spec.2
        rw [← hiter₁, ← hiter₂, hmeet]
      exact labelled_of_applyWord_eq hw₁_leg hw₂_leg heq_aff
    have hdiff : Labelled (formEndpt C.helpers st.form (.caller false)) ≠
        Labelled (formEndpt C.helpers st.form (.caller true)) := by
      intro heq
      rcases st.hCross with ⟨h0, h1⟩ | ⟨h0, h1⟩
      · exact h1 (heq ▸ h0)
      · exact h0 (heq ▸ h1)
    obtain ⟨idx, hidx_cross⟩ := exists_crossing_gate
      (fun e => Labelled (formEndpt C.helpers st.form e)) hdiff
      (.caller false) steps hsteps_valid hdiff hcon
    let g := C.helpers.get idx
    have hg_mem : g ∈ C.helpers := List.get_mem C.helpers idx
    let form' := compAff g.u g.v st.form
    have hCross' : Crossing form' := by
      by_cases hl : Labelled form'
      · exact Or.inl ⟨hl, fun hu => hidx_cross (eq_iff_iff.mpr (iff_of_true hl hu))⟩
      · have hu : Labelled (upperAff form') := by
          by_contra hnu
          exact hidx_cross (eq_iff_iff.mpr (iff_of_false hl hnu))
        exact Or.inr ⟨hl, hu⟩
    have hc_exists : ∀ k, S₃ k → ∃ c : ℕ, 0 < c ∧ (c : ℚ) = evalAff form' (seq k) ∧
        c % 9 = 1 ∧ w_fn c * (c : ℚ) < st.w * evalAff st.form (seq k) := by
      intro k ⟨hkS₂, _⟩
      obtain ⟨_, _, _, b, _, hbeq, _, hbw, hhelpers, _⟩ := (hshort_exists k hkS₂).choose_spec
      obtain ⟨c, hcpos, hceq, hc9, hclt⟩ := hhelpers g hg_mem
      refine ⟨c, hcpos, ?_, hc9, ?_⟩
      · dsimp only [form']; rw [hceq, eval_compAff, ← hbeq]
      · rw [hbw, hbeq] at hclt
        exact hclt
    let pickC : ℕ → ℕ := fun k => if hk : S₃ k then (hc_exists k hk).choose else 1
    obtain ⟨w', hw'F, hS'⟩ := finset_infOften_pigeonhole F S₃ hS₃ (fun k => w_fn (pickC k))
      (fun k _ => hw_mem (pickC k))
    let S' : ℕ → Prop := fun k => S₃ k ∧ w_fn (pickC k) = w'
    have hEval' : ∀ k, S' k → ∃ c : ℕ, 0 < c ∧ (c : ℚ) = evalAff form' (seq k) ∧ c % 9 = 1 ∧ w_fn c = w' := by
      intro k ⟨hk₃, hwk⟩
      have hsp := (hc_exists k hk₃).choose_spec
      refine ⟨pickC k, ?_, ?_, ?_, hwk⟩
      · dsimp only [pickC]; rw [dite_eq_left hk₃]; exact hsp.1
      · dsimp only [pickC]; rw [dite_eq_left hk₃]; exact hsp.2.1
      · dsimp only [pickC]; rw [dite_eq_left hk₃]; exact hsp.2.2.1
    let st' : DescentState F w_fn :=
      { form := form'
        w := w'
        S := S'
        hw := hw'F
        hInf := hS'
        hSlope := mul_pos g.hu st.hSlope
        hCross := hCross'
        hEval := hEval' }
    have hlt_seq : ∀ k, S' k → st'.w * evalAff st'.form (seq k) < st.w * evalAff st.form (seq k) := by
      intro k ⟨hk₃, hwk⟩
      have hsp := (hc_exists k hk₃).choose_spec
      have hc_eq : (pickC k : ℚ) = evalAff form' (seq k) := by
        dsimp only [pickC]; rw [dite_eq_left hk₃]; exact hsp.2.1
      have hclt : w_fn (pickC k) * (pickC k : ℚ) < st.w * evalAff st.form (seq k) := by
        dsimp only [pickC]; rw [dite_eq_left hk₃]; exact hsp.2.2.2
      rw [hwk, hc_eq] at hclt
      exact hclt
    refine ⟨C, g, st', hCm, hg_mem, rfl, ?_⟩
    rcases lex_drop_of_seq hS' hlt_seq with hlt_slope | ⟨heq_slope, hlt_c⟩
    · exact Or.inl hlt_slope
    · refine Or.inr ⟨heq_slope, ?_, hlt_c⟩
      change w' * (g.u * st.form.c + g.v) - st.w * st.form.c = w' * g.v
      have hsl : (w' * g.u) * st.form.slope = st.w * st.form.slope := by
        change w' * (g.u * st.form.slope) = st.w * st.form.slope at heq_slope
        linarith
      have hwu : w' * g.u = st.w := mul_right_cancel₀ (ne_of_gt st.hSlope) hsl
      calc w' * (g.u * st.form.c + g.v) - st.w * st.form.c
          = (w' * g.u) * st.form.c + w' * g.v - st.w * st.form.c := by ring
        _ = st.w * st.form.c + w' * g.v - st.w * st.form.c := by rw [hwu]
        _ = w' * g.v := by ring
  let allHelpers := cells.flatMap (fun C => C.helpers)
  let allU : Finset ℚ := (allHelpers.map (fun g => g.u)).toFinset
  let allV : Finset ℚ := (allHelpers.map (fun g => g.v)).toFinset
  let slopeRatios : Finset ℚ := (F ×ˢ F ×ˢ allU).image (fun p => (p.1 / p.2.1) * p.2.2)
  let strictRatios : Finset ℚ := slopeRatios.filter (· < 1)
  let interceptDrops : Finset ℚ := (F ×ˢ allV).image (fun p => p.1 * p.2)
  let negDrops : Finset ℚ := interceptDrops.filter (· < 0)
  let r_max : ℚ := if h : strictRatios.Nonempty then strictRatios.max' h else 1 / 2
  let δ_min : ℚ := if h : negDrops.Nonempty then -(negDrops.max' h) else 1
  have hr_pos : 0 < r_max := by
    by_cases h : strictRatios.Nonempty
    · dsimp only [r_max]; rw [dite_eq_left h]
      have hm := (Finset.mem_filter.mp (Finset.max'_mem strictRatios h)).1
      simp only [slopeRatios, Finset.mem_image, Finset.mem_product] at hm
      obtain ⟨⟨w₁, w₂, u⟩, ⟨hw₁, hw₂, hu⟩, heq⟩ := hm
      have hu_pos : 0 < u := by
        simp only [allU, List.mem_toFinset, List.mem_map, allHelpers, List.mem_flatMap] at hu
        obtain ⟨g, ⟨_, _, _⟩, rfl⟩ := hu
        exact g.hu
      rw [← heq]
      exact mul_pos (div_pos (hFpos w₁ hw₁) (hFpos w₂ hw₂)) hu_pos
    · dsimp only [r_max]; rw [dite_eq_right h]; norm_num
  have hr_lt : r_max < 1 := by
    by_cases h : strictRatios.Nonempty
    · dsimp only [r_max]; rw [dite_eq_left h]
      exact (Finset.mem_filter.mp (Finset.max'_mem strictRatios h)).2
    · dsimp only [r_max]; rw [dite_eq_right h]; norm_num
  have hδ_pos : 0 < δ_min := by
    by_cases h : negDrops.Nonempty
    · dsimp only [δ_min]; rw [dite_eq_left h]
      have hm := (Finset.mem_filter.mp (Finset.max'_mem negDrops h)).2
      linarith
    · dsimp only [δ_min]; rw [dite_eq_right h]; norm_num
  let w_min := F.min' hFne
  have hwmin_pos : 0 < w_min := hFpos w_min (Finset.min'_mem F hFne)
  have state_bounds : ∀ st : DescentState F w_fn,
      w_min / 7 ≤ st.w * st.form.slope ∧ -7 * (st.w * st.form.slope) < st.w * st.form.c ∧
        st.w * st.form.c ≤ 0 := by
    intro st
    obtain ⟨h3_7, h3_9⟩ := isThreeInt_of_seq st.hInf st.form (fun k hk => by
      obtain ⟨b, _, hbeq, hb9, _⟩ := st.hEval k hk
      exact ⟨b, hbeq, hb9⟩)
    obtain ⟨hsl, hc_lo, hc_hi⟩ := crossing_bounds st.hCross st.hSlope h3_7 h3_9
    have hwle : w_min ≤ st.w := Finset.min'_le F st.w st.hw
    have hwpos : 0 < st.w := hFpos st.w st.hw
    refine ⟨?_, ?_, ?_⟩
    · calc w_min / 7 = w_min * (1 / 7) := by ring
        _ ≤ st.w * (1 / 7) := mul_le_mul_of_nonneg_right hwle (by norm_num)
        _ ≤ st.w * st.form.slope := mul_le_mul_of_nonneg_left hsl (le_of_lt hwpos)
    · have : -7 * st.form.slope < st.form.c := hc_lo
      nlinarith
    · exact mul_nonpos_of_nonneg_of_nonpos (le_of_lt hwpos) hc_hi
  have ratio_le : ∀ {C : AffineCell} {g : AffineHelper} {st st' : DescentState F w_fn},
      C ∈ cells → g ∈ C.helpers → st'.form = compAff g.u g.v st.form →
      st'.w * st'.form.slope < st.w * st.form.slope →
      st'.w * st'.form.slope ≤ r_max * (st.w * st.form.slope) := by
    intro C g st st' hCm hg hf hlt
    have hgu : g.u ∈ allU := by
      simp only [allU, List.mem_toFinset, List.mem_map, allHelpers, List.mem_flatMap]
      exact ⟨g, ⟨C, hCm, hg⟩, rfl⟩
    have hratio_eq : st'.w * st'.form.slope = ((st'.w / st.w) * g.u) * (st.w * st.form.slope) := by
      rw [hf]
      change st'.w * (g.u * st.form.slope) = ((st'.w / st.w) * g.u) * (st.w * st.form.slope)
      have hwne : st.w ≠ 0 := ne_of_gt (hFpos st.w st.hw)
      field_simp
    have hr_lt1 : (st'.w / st.w) * g.u < 1 := by
      have hpos_prod : 0 < st.w * st.form.slope := mul_pos (hFpos st.w st.hw) st.hSlope
      nlinarith
    have hmem_strict : (st'.w / st.w) * g.u ∈ strictRatios := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨(st'.w, st.w, g.u), ?_, rfl⟩, hr_lt1⟩
      exact Finset.mem_product.mpr ⟨st'.hw, Finset.mem_product.mpr ⟨st.hw, hgu⟩⟩
    have hne : strictRatios.Nonempty := ⟨_, hmem_strict⟩
    have hle_rmax : (st'.w / st.w) * g.u ≤ r_max := by
      dsimp only [r_max]; rw [dite_eq_left hne]
      exact Finset.le_max' strictRatios _ hmem_strict
    rw [hratio_eq]
    exact mul_le_mul_of_nonneg_right hle_rmax (le_of_lt (mul_pos (hFpos st.w st.hw) st.hSlope))
  have drop_le : ∀ {C : AffineCell} {g : AffineHelper} {st st' : DescentState F w_fn},
      C ∈ cells → g ∈ C.helpers → st'.w * g.v < 0 →
      st'.w * g.v ≤ -δ_min := by
    intro C g st st' hCm hg hneg
    have hgv : g.v ∈ allV := by
      simp only [allV, List.mem_toFinset, List.mem_map, allHelpers, List.mem_flatMap]
      exact ⟨g, ⟨C, hCm, hg⟩, rfl⟩
    have hmem : st'.w * g.v ∈ negDrops :=
      Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨(st'.w, g.v),
        Finset.mem_product.mpr ⟨st'.hw, hgv⟩, rfl⟩, hneg⟩
    have hne : negDrops.Nonempty := ⟨_, hmem⟩
    have hle := Finset.le_max' negDrops _ hmem
    dsimp only [δ_min]; rw [dite_eq_left hne]
    linarith
  have outer_ind : ∀ (M : ℕ) (st : DescentState F w_fn),
      r_max ^ M * (st.w * st.form.slope) < w_min / 7 → False := by
    intro M
    induction M with
    | zero =>
      intro st hlt
      rw [pow_zero, one_mul] at hlt
      exact absurd (state_bounds st).1 (not_le_of_gt hlt)
    | succ M ih =>
      have inner_ind : ∀ (J : ℕ) (st : DescentState F w_fn),
          r_max ^ (M + 1) * (st.w * st.form.slope) < w_min / 7 →
          7 * (st.w * st.form.slope) + st.w * st.form.c < (J : ℚ) * δ_min → False := by
        intro J
        induction J with
        | zero =>
          intro st _ hJ
          simp only [Nat.cast_zero, zero_mul] at hJ
          have hlo := (state_bounds st).2.1
          linarith
        | succ J ihJ =>
          intro st hM hJ
          obtain ⟨C, g, st', hCm, hg, hform, hdrop⟩ := step_state st
          rcases hdrop with hlt_sl | ⟨heq_sl, hdiff_c, hlt_c⟩
          · apply ih st'
            have hle_sl := ratio_le hCm hg hform hlt_sl
            have hrM : 0 ≤ r_max ^ M := pow_nonneg (le_of_lt hr_pos) M
            calc r_max ^ M * (st'.w * st'.form.slope)
                ≤ r_max ^ M * (r_max * (st.w * st.form.slope)) := mul_le_mul_of_nonneg_left hle_sl hrM
              _ = r_max ^ (M + 1) * (st.w * st.form.slope) := by rw [pow_succ']; ring
              _ < w_min / 7 := hM
          · apply ihJ st'
            · rwa [heq_sl]
            · have hneg_gv : st'.w * g.v < 0 := by linarith
              have hdrop_gv := drop_le (st := st) (st' := st') hCm hg hneg_gv
              have hc_bound : st'.w * st'.form.c ≤ st.w * st.form.c - δ_min := by linarith
              rw [heq_sl]
              push_cast at hJ ⊢
              linarith
      intro st hM
      obtain ⟨J, hJ⟩ := exists_nat_gt ((7 * (st.w * st.form.slope) + st.w * st.form.c) / δ_min)
      have hJmul : 7 * (st.w * st.form.slope) + st.w * st.form.c < (J : ℚ) * δ_min :=
        (div_lt_iff₀ hδ_pos).mp hJ
      exact inner_ind J st hM hJmul
  have hb₀ : ∀ k : ℕ, ∃ b : ℕ, 0 < b ∧ (b : ℚ) = evalAff baseForm (seq k) ∧ b % 9 = 1 := by
    intro k
    have hs7 := seq_ge_seven k
    refine ⟨(16 * seq k - 12), by omega, ?_, ?_⟩
    · have hge : 12 ≤ 16 * seq k := by omega
      dsimp only [evalAff, baseForm]
      rw [Nat.cast_sub hge]
      push_cast; ring
    · have hmod9 : seq k ≡ 7 [MOD 9] := by
        have h9 : 9 ∣ 3 ^ (k + 2) := by
          rw [show (9 : ℕ) = 3 ^ 2 by decide]
          exact Nat.pow_dvd_pow 3 (by omega)
        exact (seq_mod3 k).of_dvd h9
      change (seq k) % 9 = 7 % 9 at hmod9
      omega
  let pickB : ℕ → ℕ := fun k => (hb₀ k).choose
  obtain ⟨w₀, hw₀F, hS₀⟩ := finset_infOften_pigeonhole F (fun _ => True)
    (fun N => ⟨N, le_rfl, trivial⟩) (fun k => w_fn (pickB k)) (fun k _ => hw_mem (pickB k))
  let st₀ : DescentState F w_fn :=
    { form := baseForm
      w := w₀
      S := fun k => True ∧ w_fn (pickB k) = w₀
      hw := hw₀F
      hInf := hS₀
      hSlope := by unfold baseForm; norm_num
      hCross := base_crossing
      hEval := fun k ⟨_, hwk⟩ => by
        have hsp := (hb₀ k).choose_spec
        exact ⟨pickB k, hsp.1, hsp.2.1, hsp.2.2, hwk⟩ }
  have hS₀_pos : 0 < st₀.w * st₀.form.slope := mul_pos (hFpos st₀.w st₀.hw) st₀.hSlope
  obtain ⟨M, hM⟩ := exists_pow_lt_of_lt_one (div_pos (by linarith : 0 < w_min / 7) hS₀_pos) hr_lt
  have hM' : r_max ^ M * (st₀.w * st₀.form.slope) < w_min / 7 := by
    exact (lt_div_iff₀ hS₀_pos).mp hM
  exact outer_ind M st₀ hM'

#print axioms labelled_const_le_neg_one
#print axioms labelled_cut_pos
#print axioms crossing_bounds
#print axioms base_crossing
#print axioms no_finite_recursive_affine_cover

end CollatzConjecture.FiniteFeeTableObstruction
