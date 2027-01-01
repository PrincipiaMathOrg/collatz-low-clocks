import Collatz.Reduction

/-!
# Dual-Base Sparse-Weight Core (Binary NAF & Balanced Ternary Gap-Splitting + LTE + Syracuse Bridge)

Core definitions and elementary theorems for the Dual-Base Sparse-Weight Rigidity approach:
1. Binary Non-Adjacent Form (`nafWeight`) and exact gap-splitting additivity (`3 * |Y| < 2 ^ E`).
2. Balanced ternary (`bal3Weight`), exact gap-splitting additivity (`2 * |Y| < 3 ^ E`), and parity.
3. All-exponent elementary LTE weight-growth theorems:
   - `nafWeight_three_pow_mul_ge_three`: `∀ L ≥ 3, ∀ U > 0, nafWeight U ≤ 2 → 3 ≤ nafWeight (3 ^ L * U)`.
   - `bal3Weight_two_pow_mul_ge_four`: `∀ A ≥ 4, ∀ V > 0, bal3Weight V ≤ 2 → 4 ≤ bal3Weight (2 ^ A * V)`.
4. Computable Syracuse step (`syracuseVal`, `syracuseStep`, `syracuseHalvings`, `syracuseCarry`),
   exact affine trajectory identity, carry bounds, and bridge to `collatzStep`.
-/

namespace CollatzConjecture
namespace DualBaseSparseWeightRigidity

/-! ## Section 1: Binary NAF weight and exact gap-splitting additivity -/

/-- Fuel-bounded minimal signed binary (NAF) weight; structurally recursive so `decide` reduces it. -/
def nafWeightFuel : ℕ → ℕ → ℕ
  | 0, _ => 0
  | _, 0 => 0
  | f + 1, n =>
    if n % 2 = 0 then nafWeightFuel f (n / 2)
    else if n % 4 = 1 then 1 + nafWeightFuel f (n / 4)
    else 1 + nafWeightFuel f ((n + 1) / 4)

/-- Minimal signed binary (Non-Adjacent Form) weight of a natural number. -/
def nafWeightAux (n : ℕ) : ℕ := nafWeightFuel n n

private theorem nafWeightFuel_eq_of_le :
    ∀ (n f₁ f₂ : ℕ), n ≤ f₁ → n ≤ f₂ → nafWeightFuel f₁ n = nafWeightFuel f₂ n := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro f₁ f₂ h₁ h₂
    cases n with
    | zero => cases f₁ <;> cases f₂ <;> rfl
    | succ m =>
      obtain ⟨g₁, rfl⟩ : ∃ g₁, f₁ = g₁ + 1 := ⟨f₁ - 1, by omega⟩
      obtain ⟨g₂, rfl⟩ : ∃ g₂, f₂ = g₂ + 1 := ⟨f₂ - 1, by omega⟩
      simp only [nafWeightFuel]
      split_ifs with h2 h4
      · exact ih ((m + 1) / 2) (by omega) g₁ g₂ (by omega) (by omega)
      · exact congrArg (1 + ·) (ih ((m + 1) / 4) (by omega) g₁ g₂ (by omega) (by omega))
      · exact congrArg (1 + ·) (ih ((m + 2) / 4) (by omega) g₁ g₂ (by omega) (by omega))

@[simp] theorem nafWeightAux_zero : nafWeightAux 0 = 0 := rfl

theorem nafWeightAux_succ (m : ℕ) :
    nafWeightAux (m + 1) =
      if (m + 1) % 2 = 0 then nafWeightAux ((m + 1) / 2)
      else if (m + 1) % 4 = 1 then 1 + nafWeightAux ((m + 1) / 4)
      else 1 + nafWeightAux ((m + 2) / 4) := by
  change nafWeightFuel (m + 1) (m + 1) = _
  simp only [nafWeightFuel]
  split_ifs with h2 h4
  · exact nafWeightFuel_eq_of_le ((m + 1) / 2) m ((m + 1) / 2) (by omega) le_rfl
  · exact congrArg (1 + ·) (nafWeightFuel_eq_of_le ((m + 1) / 4) m ((m + 1) / 4) (by omega) le_rfl)
  · exact congrArg (1 + ·) (nafWeightFuel_eq_of_le ((m + 2) / 4) m ((m + 2) / 4) (by omega) le_rfl)

/-- Minimal signed binary (NAF) weight of an integer. -/
def nafWeight (z : ℤ) : ℕ := nafWeightAux z.natAbs

@[simp] theorem nafWeight_zero : nafWeight 0 = 0 := rfl

@[simp] theorem nafWeight_neg (z : ℤ) : nafWeight (-z) = nafWeight z := by
  simp [nafWeight]

theorem nafWeightAux_eq_zero_iff (n : ℕ) : nafWeightAux n = 0 ↔ n = 0 := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero => simp
    | succ m =>
      rw [nafWeightAux_succ]
      split_ifs with h2 h4
      · rw [ih ((m + 1) / 2) (by omega)]
        exact ⟨fun h => by simpa [h, h2] using (Nat.div_add_mod (m + 1) 2).symm, False.elim⟩
      · simp
      · simp

theorem nafWeight_eq_zero_iff (z : ℤ) : nafWeight z = 0 ↔ z = 0 := by
  rw [nafWeight, nafWeightAux_eq_zero_iff, Int.natAbs_eq_zero]

theorem nafWeight_pos_of_ne_zero {z : ℤ} (hz : z ≠ 0) : 1 ≤ nafWeight z := by
  have h := (nafWeight_eq_zero_iff z).not.mpr hz
  omega

theorem nafWeightAux_two_mul (n : ℕ) : nafWeightAux (2 * n) = nafWeightAux n := by
  cases n with
  | zero => simp
  | succ m =>
    have h1 : 2 * (m + 1) = (2 * m + 1) + 1 := by omega
    rw [h1, nafWeightAux_succ]
    have hev : ((2 * m + 1) + 1) % 2 = 0 := by omega
    simp only [hev, ↓reduceIte]
    congr 1
    omega

theorem nafWeight_two_mul (z : ℤ) : nafWeight (2 * z) = nafWeight z := by
  unfold nafWeight
  rw [Int.natAbs_mul, show Int.natAbs 2 = 2 from rfl, nafWeightAux_two_mul]

theorem nafWeight_two_pow_mul (k : ℕ) (z : ℤ) : nafWeight ((2 : ℤ) ^ k * z) = nafWeight z := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', mul_assoc, nafWeight_two_mul, ih]

theorem nafWeight_of_mod4_one {z : ℤ} (h : z % 4 = 1) :
    nafWeight z = 1 + nafWeight ((z - 1) / 4) := by
  unfold nafWeight
  obtain ⟨q, rfl⟩ : ∃ q : ℤ, z = 4 * q + 1 := ⟨z / 4, by omega⟩
  have hq : (4 * q + 1 - 1) / 4 = q := by omega
  rw [hq]
  rcases le_or_gt 0 q with hge | hlt
  · lift q to ℕ using hge
    have hn : (4 * (q : ℤ) + 1).natAbs = 4 * q + 1 := by omega
    rw [hn, Int.natAbs_natCast, nafWeightAux_succ]
    have h2 : (4 * q + 1) % 2 ≠ 0 := by omega
    have h4 : (4 * q + 1) % 4 = 1 := by omega
    simp only [h2, h4, ↓reduceIte]
    congr 2
    omega
  · obtain ⟨r, hr⟩ : ∃ r : ℕ, q = -(r + 1 : ℕ) := ⟨(-q - 1).toNat, by omega⟩
    subst hr
    have hn : (4 * (-(↑(r + 1) : ℤ)) + 1).natAbs = (4 * r + 2) + 1 := by omega
    have hqn : (-(↑(r + 1) : ℤ)).natAbs = r + 1 := by omega
    rw [hn, hqn, nafWeightAux_succ]
    have h2 : ((4 * r + 2) + 1) % 2 ≠ 0 := by omega
    have h4 : ((4 * r + 2) + 1) % 4 ≠ 1 := by omega
    simp only [h2, h4, ↓reduceIte]
    congr 2
    omega

theorem nafWeight_of_mod4_three {z : ℤ} (h : z % 4 = 3) :
    nafWeight z = 1 + nafWeight ((z + 1) / 4) := by
  have hneg : (-z) % 4 = 1 := by omega
  rw [← nafWeight_neg z, nafWeight_of_mod4_one hneg, ← nafWeight_neg ((z + 1) / 4)]
  congr 2
  omega

/-- Exact NAF gap-splitting additivity: if `3 * |Y| < 2 ^ E`, then the NAF representations
of `2 ^ E * M` and `Y` are separated by at least one zero bit, so their weights add exactly. -/
theorem nafWeight_add_pow_two :
    ∀ (E : ℕ) (M Y : ℤ), 3 * |Y| < (2 : ℤ) ^ E →
      nafWeight ((2 : ℤ) ^ E * M + Y) = nafWeight M + nafWeight Y := by
  intro E
  induction E using Nat.strong_induction_on with
  | ind E ih =>
    intro M Y hY
    rcases lt_or_ge E 2 with hlt | hge
    · have hY0 : Y = 0 := by
        have hnn : 0 ≤ |Y| := abs_nonneg Y
        have habs : |Y| = 0 := by interval_cases E <;> norm_num at hY <;> omega
        exact abs_eq_zero.mp habs
      subst hY0
      simp [nafWeight_two_pow_mul]
    · have hmod : Y % 4 = 0 ∨ Y % 4 = 1 ∨ Y % 4 = 2 ∨ Y % 4 = 3 := by omega
      rcases hmod with h0 | h1 | h2 | h3
      · obtain ⟨y, rfl⟩ : ∃ y : ℤ, Y = 2 * y := ⟨Y / 2, by omega⟩
        have hE1 : (2 : ℤ) ^ E = 2 * (2 : ℤ) ^ (E - 1) := by
          rw [← pow_succ', show E - 1 + 1 = E by omega]
        rw [hE1, show 2 * (2 : ℤ) ^ (E - 1) * M + 2 * y = 2 * ((2 : ℤ) ^ (E - 1) * M + y) by ring]
        rw [nafWeight_two_mul, nafWeight_two_mul]
        apply ih (E - 1) (by omega)
        rw [abs_mul, show |(2 : ℤ)| = 2 from rfl] at hY
        omega
      · have hE2 : (2 : ℤ) ^ E = 4 * (2 : ℤ) ^ (E - 2) := by
          have : E = (E - 2) + 2 := by omega
          conv_lhs => rw [this, pow_add]
          ring
        have hmodL : ((2 : ℤ) ^ E * M + Y) % 4 = 1 := by
          rw [hE2, mul_assoc]; omega
        rw [nafWeight_of_mod4_one hmodL, nafWeight_of_mod4_one h1]
        have hdiv : ((2 : ℤ) ^ E * M + Y - 1) / 4 = (2 : ℤ) ^ (E - 2) * M + (Y - 1) / 4 := by
          rw [hE2, mul_assoc]; omega
        rw [hdiv]
        have hq : 3 * |(Y - 1) / 4| < (2 : ℤ) ^ (E - 2) := by
          have h3nd : ∀ n : ℕ, (2 : ℤ) ^ n % 3 ≠ 0 := by
            intro n; induction n with
            | zero => norm_num
            | succ k ihk => rw [pow_succ, Int.mul_emod]; omega
          have hnd := h3nd (E - 2)
          rw [hE2] at hY
          have hY1 : -(4 * (2 : ℤ) ^ (E - 2)) < 3 * Y ∧ 3 * Y < 4 * (2 : ℤ) ^ (E - 2) := by
            have := abs_lt.mp (show |3 * Y| < 4 * (2 : ℤ) ^ (E - 2) by
              rw [abs_mul, show |(3 : ℤ)| = 3 from rfl]; exact hY)
            exact this
          have hq1 : -((2 : ℤ) ^ (E - 2)) < 3 * ((Y - 1) / 4) ∧ 3 * ((Y - 1) / 4) < (2 : ℤ) ^ (E - 2) := by
            omega
          have hq2 := abs_lt.mpr hq1
          rw [abs_mul, show |(3 : ℤ)| = 3 from rfl] at hq2
          exact hq2
        rw [ih (E - 2) (by omega) M ((Y - 1) / 4) hq]
        omega
      · obtain ⟨y, rfl⟩ : ∃ y : ℤ, Y = 2 * y := ⟨Y / 2, by omega⟩
        have hE1 : (2 : ℤ) ^ E = 2 * (2 : ℤ) ^ (E - 1) := by
          rw [← pow_succ', show E - 1 + 1 = E by omega]
        rw [hE1, show 2 * (2 : ℤ) ^ (E - 1) * M + 2 * y = 2 * ((2 : ℤ) ^ (E - 1) * M + y) by ring]
        rw [nafWeight_two_mul, nafWeight_two_mul]
        apply ih (E - 1) (by omega)
        rw [abs_mul, show |(2 : ℤ)| = 2 from rfl] at hY
        omega
      · have hE2 : (2 : ℤ) ^ E = 4 * (2 : ℤ) ^ (E - 2) := by
          have : E = (E - 2) + 2 := by omega
          conv_lhs => rw [this, pow_add]
          ring
        have hmodL : ((2 : ℤ) ^ E * M + Y) % 4 = 3 := by
          rw [hE2, mul_assoc]; omega
        rw [nafWeight_of_mod4_three hmodL, nafWeight_of_mod4_three h3]
        have hdiv : ((2 : ℤ) ^ E * M + Y + 1) / 4 = (2 : ℤ) ^ (E - 2) * M + (Y + 1) / 4 := by
          rw [hE2, mul_assoc]; omega
        rw [hdiv]
        have hq : 3 * |(Y + 1) / 4| < (2 : ℤ) ^ (E - 2) := by
          have h3nd : ∀ n : ℕ, (2 : ℤ) ^ n % 3 ≠ 0 := by
            intro n; induction n with
            | zero => norm_num
            | succ k ihk => rw [pow_succ, Int.mul_emod]; omega
          have hnd := h3nd (E - 2)
          rw [hE2] at hY
          have hY1 : -(4 * (2 : ℤ) ^ (E - 2)) < 3 * Y ∧ 3 * Y < 4 * (2 : ℤ) ^ (E - 2) := by
            have := abs_lt.mp (show |3 * Y| < 4 * (2 : ℤ) ^ (E - 2) by
              rw [abs_mul, show |(3 : ℤ)| = 3 from rfl]; exact hY)
            exact this
          have hq1 : -((2 : ℤ) ^ (E - 2)) < 3 * ((Y + 1) / 4) ∧ 3 * ((Y + 1) / 4) < (2 : ℤ) ^ (E - 2) := by
            omega
          have hq2 := abs_lt.mpr hq1
          rw [abs_mul, show |(3 : ℤ)| = 3 from rfl] at hq2
          exact hq2
        rw [ih (E - 2) (by omega) M ((Y + 1) / 4) hq]
        omega

theorem nafWeight_eq_one_iff (z : ℤ) :
    nafWeight z = 1 ↔ ∃ (e : ℕ) (s : ℤ), (s = 1 ∨ s = -1) ∧ z = s * (2 : ℤ) ^ e := by
  constructor
  · intro hz
    have hne : z ≠ 0 := by intro h; simp [h] at hz
    induction hn : z.natAbs using Nat.strong_induction_on generalizing z with
    | ind n ih =>
      by_cases h2 : z % 2 = 0
      · obtain ⟨w, rfl⟩ : ∃ w : ℤ, z = 2 * w := ⟨z / 2, by omega⟩
        rw [nafWeight_two_mul] at hz
        have hwne : w ≠ 0 := by omega
        have hwn : w.natAbs < n := by
          rw [← hn, Int.natAbs_mul]; simp; omega
        obtain ⟨e, s, hs, rfl⟩ := ih w.natAbs hwn w hz hwne rfl
        exact ⟨e + 1, s, hs, by rw [pow_succ]; ring⟩
      · have hmod : z % 4 = 1 ∨ z % 4 = 3 := by omega
        rcases hmod with h1 | h3
        · rw [nafWeight_of_mod4_one h1] at hz
          have hq0 : (z - 1) / 4 = 0 := (nafWeight_eq_zero_iff _).mp (by omega)
          exact ⟨0, 1, Or.inl rfl, by omega⟩
        · rw [nafWeight_of_mod4_three h3] at hz
          have hq0 : (z + 1) / 4 = 0 := (nafWeight_eq_zero_iff _).mp (by omega)
          exact ⟨0, -1, Or.inr rfl, by omega⟩
  · rintro ⟨e, s, hs, rfl⟩
    rw [mul_comm, nafWeight_two_pow_mul]
    rcases hs with rfl | rfl <;> decide

theorem nafWeight_le_two_odd {z : ℤ} (hodd : z % 2 ≠ 0) (hw : nafWeight z ≤ 2) :
    (z = 1 ∨ z = -1) ∨
      ∃ (e : ℕ) (s₁ s₀ : ℤ), 2 ≤ e ∧ (s₁ = 1 ∨ s₁ = -1) ∧ (s₀ = 1 ∨ s₀ = -1) ∧
        z = s₁ * (2 : ℤ) ^ e + s₀ := by
  have hmod : z % 4 = 1 ∨ z % 4 = 3 := by omega
  rcases hmod with h1 | h3
  · rw [nafWeight_of_mod4_one h1] at hw
    have hq : nafWeight ((z - 1) / 4) = 0 ∨ nafWeight ((z - 1) / 4) = 1 := by omega
    rcases hq with h0 | h1'
    · left; left
      have := (nafWeight_eq_zero_iff _).mp h0
      omega
    · right
      obtain ⟨e', s₁, hs₁, heq⟩ := (nafWeight_eq_one_iff _).mp h1'
      refine ⟨e' + 2, s₁, 1, by omega, hs₁, Or.inl rfl, ?_⟩
      have : z = 4 * ((z - 1) / 4) + 1 := by omega
      rw [this, heq, pow_add]
      ring
  · rw [nafWeight_of_mod4_three h3] at hw
    have hq : nafWeight ((z + 1) / 4) = 0 ∨ nafWeight ((z + 1) / 4) = 1 := by omega
    rcases hq with h0 | h1'
    · left; right
      have := (nafWeight_eq_zero_iff _).mp h0
      omega
    · right
      obtain ⟨e', s₁, hs₁, heq⟩ := (nafWeight_eq_one_iff _).mp h1'
      refine ⟨e' + 2, s₁, -1, by omega, hs₁, Or.inr rfl, ?_⟩
      have : z = 4 * ((z + 1) / 4) - 1 := by omega
      rw [this, heq, pow_add]
      ring

private theorem int_factor_two_pow (x : ℤ) (hx : x ≠ 0) :
    ∃ (k : ℕ) (u : ℤ), u % 2 ≠ 0 ∧ x = (2 : ℤ) ^ k * u := by
  induction hn : x.natAbs using Nat.strong_induction_on generalizing x with
  | ind n ih =>
    by_cases hxe : x % 2 = 0
    · obtain ⟨y, rfl⟩ : ∃ y : ℤ, x = 2 * y := ⟨x / 2, by omega⟩
      have hyne : y ≠ 0 := by omega
      have hylt : y.natAbs < n := by rw [← hn, Int.natAbs_mul]; simp; omega
      obtain ⟨k, u, hu, rfl⟩ := ih y.natAbs hylt y hyne rfl
      exact ⟨k + 1, u, hu, by rw [pow_succ']; ring⟩
    · exact ⟨0, x, hxe, by simp⟩

theorem nafWeight_le_three_pos_odd {z : ℤ} (hpos : 0 < z) (hodd : z % 2 = 1)
    (hw : nafWeight z ≤ 3) :
    nafWeight z ≤ 2 ∨
      ∃ (e₁ e₂ : ℕ) (s₁ s₀ : ℤ), 2 ≤ e₁ ∧ 2 ≤ e₂ - e₁ ∧
        (s₁ = 1 ∨ s₁ = -1) ∧ (s₀ = 1 ∨ s₀ = -1) ∧
        z = (2 : ℤ) ^ e₂ + s₁ * (2 : ℤ) ^ e₁ + s₀ := by
  by_cases h2 : nafWeight z ≤ 2
  · exact Or.inl h2
  · right
    have hw3 : nafWeight z = 3 := by omega
    have hmod : z % 4 = 1 ∨ z % 4 = 3 := by omega
    have step : ∃ (s₀ : ℤ) (q : ℤ), (s₀ = 1 ∨ s₀ = -1) ∧ z = 4 * q + s₀ ∧ nafWeight q = 2 := by
      rcases hmod with h1 | h3
      · rw [nafWeight_of_mod4_one h1] at hw3
        exact ⟨1, (z - 1) / 4, Or.inl rfl, by omega, by omega⟩
      · rw [nafWeight_of_mod4_three h3] at hw3
        exact ⟨-1, (z + 1) / 4, Or.inr rfl, by omega, by omega⟩
    obtain ⟨s₀, q, hs₀, hz, hqw⟩ := step
    have hqne : q ≠ 0 := by intro h; simp [h] at hqw
    obtain ⟨k, u, huodd, rfl⟩ := int_factor_two_pow q hqne
    rw [nafWeight_two_pow_mul] at hqw
    rcases nafWeight_le_two_odd huodd (le_of_eq hqw) with hu1 | ⟨d, s₂, s₁, hd, hs₂, hs₁, rfl⟩
    · rcases hu1 with rfl | rfl <;> exact absurd hqw (by decide)
    · have hs₂_pos : s₂ = 1 := by
        rcases hs₂ with rfl | rfl
        · rfl
        · exfalso
          have hpow : (4 : ℤ) ≤ (2 : ℤ) ^ d := by
            have : (2 : ℤ) ^ 2 ≤ (2 : ℤ) ^ d := pow_le_pow_right₀ (by norm_num) hd
            norm_num at this; exact this
          have hu_neg : (-1 : ℤ) * (2 : ℤ) ^ d + s₁ ≤ -3 := by
            rcases hs₁ with rfl | rfl <;> omega
          have hpk : (1 : ℤ) ≤ (2 : ℤ) ^ k := one_le_pow₀ (by norm_num)
          have : (2 : ℤ) ^ k * ((-1 : ℤ) * (2 : ℤ) ^ d + s₁) ≤ -3 := by nlinarith
          rcases hs₀ with rfl | rfl <;> omega
      subst hs₂_pos
      refine ⟨k + 2, k + 2 + d, s₁, s₀, by omega, by omega, hs₁, hs₀, ?_⟩
      rw [hz, pow_add, pow_add]
      ring

/-! ## Section 2: Balanced ternary weight and exact gap-splitting additivity -/

/-- Fuel-bounded minimal balanced ternary weight; structurally recursive so `decide` reduces it. -/
def bal3WeightFuel : ℕ → ℕ → ℕ
  | 0, _ => 0
  | _, 0 => 0
  | f + 1, n =>
    if n % 3 = 0 then bal3WeightFuel f (n / 3)
    else if n % 3 = 1 then 1 + bal3WeightFuel f (n / 3)
    else 1 + bal3WeightFuel f ((n + 1) / 3)

/-- Minimal balanced ternary weight of a natural number. -/
def bal3WeightAux (n : ℕ) : ℕ := bal3WeightFuel n n

private theorem bal3WeightFuel_eq_of_le :
    ∀ (n f₁ f₂ : ℕ), n ≤ f₁ → n ≤ f₂ → bal3WeightFuel f₁ n = bal3WeightFuel f₂ n := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro f₁ f₂ h₁ h₂
    cases n with
    | zero => cases f₁ <;> cases f₂ <;> rfl
    | succ m =>
      obtain ⟨g₁, rfl⟩ : ∃ g₁, f₁ = g₁ + 1 := ⟨f₁ - 1, by omega⟩
      obtain ⟨g₂, rfl⟩ : ∃ g₂, f₂ = g₂ + 1 := ⟨f₂ - 1, by omega⟩
      simp only [bal3WeightFuel]
      split_ifs with h0 h1
      · exact ih ((m + 1) / 3) (by omega) g₁ g₂ (by omega) (by omega)
      · exact congrArg (1 + ·) (ih ((m + 1) / 3) (by omega) g₁ g₂ (by omega) (by omega))
      · exact congrArg (1 + ·) (ih ((m + 2) / 3) (by omega) g₁ g₂ (by omega) (by omega))

@[simp] theorem bal3WeightAux_zero : bal3WeightAux 0 = 0 := rfl

theorem bal3WeightAux_succ (m : ℕ) :
    bal3WeightAux (m + 1) =
      if (m + 1) % 3 = 0 then bal3WeightAux ((m + 1) / 3)
      else if (m + 1) % 3 = 1 then 1 + bal3WeightAux ((m + 1) / 3)
      else 1 + bal3WeightAux ((m + 2) / 3) := by
  change bal3WeightFuel (m + 1) (m + 1) = _
  simp only [bal3WeightFuel]
  split_ifs with h0 h1
  · exact bal3WeightFuel_eq_of_le ((m + 1) / 3) m ((m + 1) / 3) (by omega) le_rfl
  · exact congrArg (1 + ·) (bal3WeightFuel_eq_of_le ((m + 1) / 3) m ((m + 1) / 3) (by omega) le_rfl)
  · exact congrArg (1 + ·) (bal3WeightFuel_eq_of_le ((m + 2) / 3) m ((m + 2) / 3) (by omega) le_rfl)

/-- Minimal balanced ternary weight of an integer. -/
def bal3Weight (z : ℤ) : ℕ := bal3WeightAux z.natAbs

@[simp] theorem bal3Weight_zero : bal3Weight 0 = 0 := rfl

@[simp] theorem bal3Weight_neg (z : ℤ) : bal3Weight (-z) = bal3Weight z := by
  simp [bal3Weight]

theorem bal3WeightAux_eq_zero_iff (n : ℕ) : bal3WeightAux n = 0 ↔ n = 0 := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero => simp
    | succ m =>
      rw [bal3WeightAux_succ]
      split_ifs with h0 h1
      · rw [ih ((m + 1) / 3) (by omega)]
        exact ⟨fun h => by simpa [h, h0] using (Nat.div_add_mod (m + 1) 3).symm, False.elim⟩
      · simp
      · simp

theorem bal3Weight_eq_zero_iff (z : ℤ) : bal3Weight z = 0 ↔ z = 0 := by
  rw [bal3Weight, bal3WeightAux_eq_zero_iff, Int.natAbs_eq_zero]

theorem bal3Weight_pos_of_ne_zero {z : ℤ} (hz : z ≠ 0) : 1 ≤ bal3Weight z := by
  have h := (bal3Weight_eq_zero_iff z).not.mpr hz
  omega

theorem bal3WeightAux_three_mul (n : ℕ) : bal3WeightAux (3 * n) = bal3WeightAux n := by
  cases n with
  | zero => simp
  | succ m =>
    have h1 : 3 * (m + 1) = (3 * m + 2) + 1 := by omega
    rw [h1, bal3WeightAux_succ]
    have h0 : ((3 * m + 2) + 1) % 3 = 0 := by omega
    simp only [h0, ↓reduceIte]
    congr 1
    omega

theorem bal3Weight_three_mul (z : ℤ) : bal3Weight (3 * z) = bal3Weight z := by
  unfold bal3Weight
  rw [Int.natAbs_mul, show Int.natAbs 3 = 3 from rfl, bal3WeightAux_three_mul]

theorem bal3Weight_three_pow_mul (k : ℕ) (z : ℤ) :
    bal3Weight ((3 : ℤ) ^ k * z) = bal3Weight z := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', mul_assoc, bal3Weight_three_mul, ih]

theorem bal3Weight_of_mod3_one {z : ℤ} (h : z % 3 = 1) :
    bal3Weight z = 1 + bal3Weight ((z - 1) / 3) := by
  unfold bal3Weight
  obtain ⟨q, rfl⟩ : ∃ q : ℤ, z = 3 * q + 1 := ⟨z / 3, by omega⟩
  have hq : (3 * q + 1 - 1) / 3 = q := by omega
  rw [hq]
  rcases le_or_gt 0 q with hge | hlt
  · lift q to ℕ using hge
    have hn : (3 * (q : ℤ) + 1).natAbs = 3 * q + 1 := by omega
    rw [hn, Int.natAbs_natCast, bal3WeightAux_succ]
    have h1 : (3 * q + 1) % 3 = 1 := by omega
    simp only [h1, one_ne_zero, ↓reduceIte]
    congr 2
    omega
  · obtain ⟨r, hr⟩ : ∃ r : ℕ, q = -(r + 1 : ℕ) := ⟨(-q - 1).toNat, by omega⟩
    subst hr
    have hn : (3 * (-(↑(r + 1) : ℤ)) + 1).natAbs = (3 * r + 1) + 1 := by omega
    have hqn : (-(↑(r + 1) : ℤ)).natAbs = r + 1 := by omega
    rw [hn, hqn, bal3WeightAux_succ]
    have h0 : ((3 * r + 1) + 1) % 3 ≠ 0 := by omega
    have h1 : ((3 * r + 1) + 1) % 3 ≠ 1 := by omega
    simp only [h0, h1, ↓reduceIte]
    congr 2
    omega

theorem bal3Weight_of_mod3_two {z : ℤ} (h : z % 3 = 2) :
    bal3Weight z = 1 + bal3Weight ((z + 1) / 3) := by
  have hneg : (-z) % 3 = 1 := by omega
  rw [← bal3Weight_neg z, bal3Weight_of_mod3_one hneg, ← bal3Weight_neg ((z + 1) / 3)]
  congr 2
  omega

/-- Parity invariance of balanced ternary weight: `bal3Weight z ≡ z (mod 2)`. -/
theorem bal3WeightAux_mod_two (n : ℕ) : bal3WeightAux n % 2 = n % 2 := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero => simp
    | succ m =>
      rw [bal3WeightAux_succ]
      split_ifs with h0 h1
      · rw [ih ((m + 1) / 3) (by omega)]; omega
      · have := ih ((m + 1) / 3) (by omega); omega
      · have := ih ((m + 2) / 3) (by omega); omega

theorem bal3Weight_mod_two (z : ℤ) : (bal3Weight z : ℤ) % 2 = z % 2 := by
  unfold bal3Weight
  have h := bal3WeightAux_mod_two z.natAbs
  omega

/-- Exact balanced-ternary gap-splitting additivity: if `2 * |Y| < 3 ^ E`, then
the balanced ternary digits of `3 ^ E * M` and `Y` occupy disjoint positions. -/
theorem bal3Weight_add_pow_three :
    ∀ (E : ℕ) (M Y : ℤ), 2 * |Y| < (3 : ℤ) ^ E →
      bal3Weight ((3 : ℤ) ^ E * M + Y) = bal3Weight M + bal3Weight Y := by
  intro E
  induction E with
  | zero =>
    intro M Y hY
    have hY0 : Y = 0 := by
      have hnn : 0 ≤ |Y| := abs_nonneg Y
      have habs : |Y| = 0 := by simp at hY; omega
      exact abs_eq_zero.mp habs
    subst hY0; simp
  | succ E ih =>
    intro M Y hY
    have hE : (3 : ℤ) ^ (E + 1) = 3 * (3 : ℤ) ^ E := by rw [pow_succ']
    have hodd3 : (3 : ℤ) ^ E % 2 = 1 := by
      clear ih hY M Y hE
      induction E with
      | zero => norm_num
      | succ k ihk => rw [pow_succ, Int.mul_emod, ihk]; norm_num
    have hmod : Y % 3 = 0 ∨ Y % 3 = 1 ∨ Y % 3 = 2 := by omega
    rcases hmod with h0 | h1 | h2
    · obtain ⟨y, rfl⟩ : ∃ y : ℤ, Y = 3 * y := ⟨Y / 3, by omega⟩
      rw [hE, show 3 * (3 : ℤ) ^ E * M + 3 * y = 3 * ((3 : ℤ) ^ E * M + y) by ring]
      rw [bal3Weight_three_mul, bal3Weight_three_mul]
      apply ih
      rw [abs_mul, show |(3 : ℤ)| = 3 from rfl] at hY
      omega
    · have hmodL : ((3 : ℤ) ^ (E + 1) * M + Y) % 3 = 1 := by rw [hE, mul_assoc]; omega
      rw [bal3Weight_of_mod3_one hmodL, bal3Weight_of_mod3_one h1]
      have hdiv : ((3 : ℤ) ^ (E + 1) * M + Y - 1) / 3 = (3 : ℤ) ^ E * M + (Y - 1) / 3 := by
        rw [hE, mul_assoc]; omega
      rw [hdiv]
      have hq : 2 * |(Y - 1) / 3| < (3 : ℤ) ^ E := by
        rw [hE] at hY
        have hY1 : -(3 * (3 : ℤ) ^ E) < 2 * Y ∧ 2 * Y < 3 * (3 : ℤ) ^ E :=
          abs_lt.mp (show |2 * Y| < 3 * (3 : ℤ) ^ E by
            rw [abs_mul, show |(2 : ℤ)| = 2 from rfl]; exact hY)
        have hq1 : -((3 : ℤ) ^ E) < 2 * ((Y - 1) / 3) ∧ 2 * ((Y - 1) / 3) < (3 : ℤ) ^ E := by
          omega
        have hq2 := abs_lt.mpr hq1
        rw [abs_mul, show |(2 : ℤ)| = 2 from rfl] at hq2
        exact hq2
      rw [ih M ((Y - 1) / 3) hq]
      omega
    · have hmodL : ((3 : ℤ) ^ (E + 1) * M + Y) % 3 = 2 := by rw [hE, mul_assoc]; omega
      rw [bal3Weight_of_mod3_two hmodL, bal3Weight_of_mod3_two h2]
      have hdiv : ((3 : ℤ) ^ (E + 1) * M + Y + 1) / 3 = (3 : ℤ) ^ E * M + (Y + 1) / 3 := by
        rw [hE, mul_assoc]; omega
      rw [hdiv]
      have hq : 2 * |(Y + 1) / 3| < (3 : ℤ) ^ E := by
        rw [hE] at hY
        have hY1 : -(3 * (3 : ℤ) ^ E) < 2 * Y ∧ 2 * Y < 3 * (3 : ℤ) ^ E :=
          abs_lt.mp (show |2 * Y| < 3 * (3 : ℤ) ^ E by
            rw [abs_mul, show |(2 : ℤ)| = 2 from rfl]; exact hY)
        have hq1 : -((3 : ℤ) ^ E) < 2 * ((Y + 1) / 3) ∧ 2 * ((Y + 1) / 3) < (3 : ℤ) ^ E := by
          omega
        have hq2 := abs_lt.mpr hq1
        rw [abs_mul, show |(2 : ℤ)| = 2 from rfl] at hq2
        exact hq2
      rw [ih M ((Y + 1) / 3) hq]
      omega

theorem bal3Weight_eq_one_iff (z : ℤ) :
    bal3Weight z = 1 ↔ ∃ (e : ℕ) (s : ℤ), (s = 1 ∨ s = -1) ∧ z = s * (3 : ℤ) ^ e := by
  constructor
  · intro hz
    have hne : z ≠ 0 := by intro h; simp [h] at hz
    induction hn : z.natAbs using Nat.strong_induction_on generalizing z with
    | ind n ih =>
      by_cases h3 : z % 3 = 0
      · obtain ⟨w, rfl⟩ : ∃ w : ℤ, z = 3 * w := ⟨z / 3, by omega⟩
        rw [bal3Weight_three_mul] at hz
        have hwne : w ≠ 0 := by omega
        have hwn : w.natAbs < n := by rw [← hn, Int.natAbs_mul]; simp; omega
        obtain ⟨e, s, hs, rfl⟩ := ih w.natAbs hwn w hz hwne rfl
        exact ⟨e + 1, s, hs, by rw [pow_succ]; ring⟩
      · have hmod : z % 3 = 1 ∨ z % 3 = 2 := by omega
        rcases hmod with h1 | h2
        · rw [bal3Weight_of_mod3_one h1] at hz
          have hq0 : (z - 1) / 3 = 0 := (bal3Weight_eq_zero_iff _).mp (by omega)
          exact ⟨0, 1, Or.inl rfl, by omega⟩
        · rw [bal3Weight_of_mod3_two h2] at hz
          have hq0 : (z + 1) / 3 = 0 := (bal3Weight_eq_zero_iff _).mp (by omega)
          exact ⟨0, -1, Or.inr rfl, by omega⟩
  · rintro ⟨e, s, hs, rfl⟩
    rw [mul_comm, bal3Weight_three_pow_mul]
    rcases hs with rfl | rfl <;> decide

private theorem int_factor_three_pow (x : ℤ) (hx : x ≠ 0) :
    ∃ (k : ℕ) (u : ℤ), u % 3 ≠ 0 ∧ x = (3 : ℤ) ^ k * u := by
  induction hn : x.natAbs using Nat.strong_induction_on generalizing x with
  | ind n ih =>
    by_cases hx3 : x % 3 = 0
    · obtain ⟨y, rfl⟩ : ∃ y : ℤ, x = 3 * y := ⟨x / 3, by omega⟩
      have hyne : y ≠ 0 := by omega
      have hylt : y.natAbs < n := by rw [← hn, Int.natAbs_mul]; simp; omega
      obtain ⟨k, u, hu, rfl⟩ := ih y.natAbs hylt y hyne rfl
      exact ⟨k + 1, u, hu, by rw [pow_succ']; ring⟩
    · exact ⟨0, x, hx3, by simp⟩

theorem bal3Weight_le_two_coprime3 {z : ℤ} (hc : z % 3 ≠ 0) (hw : bal3Weight z ≤ 2) :
    (z = 1 ∨ z = -1) ∨
      ∃ (e : ℕ) (s₁ s₀ : ℤ), 1 ≤ e ∧ (s₁ = 1 ∨ s₁ = -1) ∧ (s₀ = 1 ∨ s₀ = -1) ∧
        z = s₁ * (3 : ℤ) ^ e + s₀ := by
  have hmod : z % 3 = 1 ∨ z % 3 = 2 := by omega
  rcases hmod with h1 | h2
  · rw [bal3Weight_of_mod3_one h1] at hw
    have hq : bal3Weight ((z - 1) / 3) = 0 ∨ bal3Weight ((z - 1) / 3) = 1 := by omega
    rcases hq with h0 | h1'
    · left; left; have := (bal3Weight_eq_zero_iff _).mp h0; omega
    · right
      obtain ⟨e', s₁, hs₁, heq⟩ := (bal3Weight_eq_one_iff _).mp h1'
      refine ⟨e' + 1, s₁, 1, by omega, hs₁, Or.inl rfl, ?_⟩
      have : z = 3 * ((z - 1) / 3) + 1 := by omega
      rw [this, heq, pow_succ]; ring
  · rw [bal3Weight_of_mod3_two h2] at hw
    have hq : bal3Weight ((z + 1) / 3) = 0 ∨ bal3Weight ((z + 1) / 3) = 1 := by omega
    rcases hq with h0 | h1'
    · left; right; have := (bal3Weight_eq_zero_iff _).mp h0; omega
    · right
      obtain ⟨e', s₁, hs₁, heq⟩ := (bal3Weight_eq_one_iff _).mp h1'
      refine ⟨e' + 1, s₁, -1, by omega, hs₁, Or.inr rfl, ?_⟩
      have : z = 3 * ((z + 1) / 3) - 1 := by omega
      rw [this, heq, pow_succ]; ring

theorem bal3Weight_le_three_pos_odd_coprime3 {z : ℤ} (hpos : 0 < z) (hodd : z % 2 = 1)
    (hc : z % 3 ≠ 0) (hw : bal3Weight z ≤ 3) :
    z = 1 ∨
      ∃ (e₁ e₂ : ℕ) (s₁ s₀ : ℤ), 1 ≤ e₁ ∧ 1 ≤ e₂ - e₁ ∧
        (s₁ = 1 ∨ s₁ = -1) ∧ (s₀ = 1 ∨ s₀ = -1) ∧
        z = (3 : ℤ) ^ e₂ + s₁ * (3 : ℤ) ^ e₁ + s₀ := by
  have hpar := bal3Weight_mod_two z
  by_cases hw1 : bal3Weight z ≤ 1
  · left
    have h1 : bal3Weight z = 1 := by omega
    obtain ⟨e, s, hs, rfl⟩ := (bal3Weight_eq_one_iff z).mp h1
    cases e with
    | zero => rcases hs with rfl | rfl <;> omega
    | succ e' =>
      exfalso; apply hc
      have h3d : (3 : ℤ) ∣ s * (3 : ℤ) ^ (e' + 1) := by
        rw [pow_succ]; exact ⟨s * (3 : ℤ) ^ e', by ring⟩
      exact Int.emod_eq_zero_of_dvd h3d
  · right
    have hw3 : bal3Weight z = 3 := by omega
    have step : ∃ (s₀ : ℤ) (q : ℤ), (s₀ = 1 ∨ s₀ = -1) ∧ z = 3 * q + s₀ ∧ bal3Weight q = 2 := by
      have hmod : z % 3 = 1 ∨ z % 3 = 2 := by omega
      rcases hmod with h1 | h2
      · rw [bal3Weight_of_mod3_one h1] at hw3
        exact ⟨1, (z - 1) / 3, Or.inl rfl, by omega, by omega⟩
      · rw [bal3Weight_of_mod3_two h2] at hw3
        exact ⟨-1, (z + 1) / 3, Or.inr rfl, by omega, by omega⟩
    obtain ⟨s₀, q, hs₀, hz, hqw⟩ := step
    have hqne : q ≠ 0 := by intro h; simp [h] at hqw
    obtain ⟨k, u, huc, rfl⟩ := int_factor_three_pow q hqne
    rw [bal3Weight_three_pow_mul] at hqw
    rcases bal3Weight_le_two_coprime3 huc (le_of_eq hqw) with hu1 | ⟨d, s₂, s₁, hd, hs₂, hs₁, rfl⟩
    · rcases hu1 with rfl | rfl <;> exact absurd hqw (by decide)
    · have hs₂_pos : s₂ = 1 := by
        rcases hs₂ with rfl | rfl
        · rfl
        · exfalso
          have hpow : (3 : ℤ) ≤ (3 : ℤ) ^ d := by
            have : (3 : ℤ) ^ 1 ≤ (3 : ℤ) ^ d := pow_le_pow_right₀ (by norm_num) hd
            simpa using this
          have hu_neg : (-1 : ℤ) * (3 : ℤ) ^ d + s₁ ≤ -2 := by
            rcases hs₁ with rfl | rfl <;> omega
          have hpk : (1 : ℤ) ≤ (3 : ℤ) ^ k := one_le_pow₀ (by norm_num)
          have : (3 : ℤ) ^ k * ((-1 : ℤ) * (3 : ℤ) ^ d + s₁) ≤ -2 := by nlinarith
          rcases hs₀ with rfl | rfl <;> omega
      subst hs₂_pos
      refine ⟨k + 1, k + 1 + d, s₁, s₀, by omega, by omega, hs₁, hs₀, ?_⟩
      rw [hz, pow_add, pow_succ]
      ring

/-! ## Section 3: Elementary 2-adic and 3-adic LTE weight-growth theorems -/

private theorem nat_pow_mod_one {a m : ℕ} (ha : a % m = 1) (n : ℕ) : a ^ n % m = 1 % m := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, Nat.mul_mod, ih, ha]; simp

private theorem int_pow_mod_one {a m : ℤ} (ha : a % m = 1) (n : ℕ) : a ^ n % m = 1 % m := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, Int.mul_emod, ih, ha]; simp

/-- Elementary 2-adic LTE for powers of 3: `2 ^ (k + 2) ∣ 3 ^ m - 1 → 2 ^ k ∣ m`. -/
theorem two_pow_dvd_of_dvd_three_pow_sub_one :
    ∀ (k m : ℕ), 2 ^ (k + 2) ∣ 3 ^ m - 1 → 2 ^ k ∣ m := by
  intro k
  induction k with
  | zero => intro m _; exact one_dvd m
  | succ k ih =>
    intro m hdiv
    have h4 : 4 ∣ 3 ^ m - 1 := dvd_trans (pow_dvd_pow 2 (by omega : 2 ≤ k + 1 + 2)) hdiv
    have hmeven : 2 ∣ m := by
      by_contra hodd
      have hmod : 3 ^ m % 4 = 3 := by
        obtain ⟨r, rfl⟩ : ∃ r, m = 2 * r + 1 := ⟨m / 2, by omega⟩
        rw [pow_succ, pow_mul, Nat.mul_mod]
        have h9 : (3 ^ 2) ^ r % 4 = 1 % 4 := nat_pow_mod_one (by norm_num) r
        rw [h9]
      have hpos : 1 ≤ 3 ^ m := Nat.one_le_pow m 3 (by norm_num)
      omega
    obtain ⟨r, rfl⟩ := hmeven
    have hfac : 3 ^ (2 * r) - 1 = (3 ^ r - 1) * (3 ^ r + 1) := by
      have h1 : 1 ≤ 3 ^ r := Nat.one_le_pow r 3 (by norm_num)
      zify [Nat.one_le_pow (2 * r) 3 (by norm_num), h1]
      rw [mul_comm 2 r, pow_mul]; ring
    rw [hfac] at hdiv
    rcases Nat.even_or_odd r with ⟨t, rfl⟩ | ⟨t, rfl⟩
    · have h9 : 3 ^ (t + t) % 4 = 1 := by
        rw [show t + t = 2 * t by omega, pow_mul]
        exact nat_pow_mod_one (a := 3 ^ 2) (m := 4) (by norm_num) t
      have h2p : 2 ^ (k + 1 + 2) = 2 ^ (k + 2) * 2 := by rw [pow_succ]
      obtain ⟨u, hu⟩ : ∃ u, 3 ^ (t + t) + 1 = 2 * u := ⟨(3 ^ (t + t) + 1) / 2, by omega⟩
      have huodd : u % 2 = 1 := by omega
      have hcop : Nat.Coprime (2 ^ (k + 2)) u := by
        apply Nat.Coprime.pow_left
        exact Nat.prime_two.coprime_iff_not_dvd.mpr (by omega)
      have hmul : 2 ^ (k + 2) ∣ (3 ^ (t + t) - 1) * u := by
        rw [h2p, hu, show (3 ^ (t + t) - 1) * (2 * u) = (3 ^ (t + t) - 1) * u * 2 by ring] at hdiv
        exact (Nat.mul_dvd_mul_iff_right (by norm_num : 0 < 2)).mp hdiv
      have hdvd2 : 2 ^ (k + 2) ∣ 3 ^ (t + t) - 1 := hcop.dvd_of_dvd_mul_right hmul
      obtain ⟨s, hs⟩ := ih (t + t) hdvd2
      exact ⟨s, by rw [hs, pow_succ']; ring⟩
    · have h3m : 3 ^ (2 * t + 1) % 8 = 3 := by
        rw [pow_succ, pow_mul, Nat.mul_mod]
        have h9 : (3 ^ 2) ^ t % 8 = 1 % 8 := nat_pow_mod_one (by norm_num) t
        rw [h9]
      have hk0 : k = 0 := by
        by_contra hkne
        have h16 : 16 ∣ (3 ^ (2 * t + 1) - 1) * (3 ^ (2 * t + 1) + 1) :=
          dvd_trans (pow_dvd_pow 2 (by omega : 4 ≤ k + 1 + 2)) hdiv
        have hpos : 1 ≤ 3 ^ (2 * t + 1) := Nat.one_le_pow _ 3 (by norm_num)
        obtain ⟨q, hq⟩ : ∃ q, 3 ^ (2 * t + 1) = 8 * q + 3 := ⟨3 ^ (2 * t + 1) / 8, by omega⟩
        rw [hq] at h16
        have : (8 * q + 3 - 1) * (8 * q + 3 + 1) = 16 * (4 * q ^ 2 + 3 * q) + 8 := by
          have : 8 * q + 3 - 1 = 8 * q + 2 := by omega
          rw [this]; ring
        rw [this] at h16
        omega
      subst hk0
      exact ⟨2 * t + 1, by ring⟩

/-- Exact 3-adic expansion of `2 ^ (2 * 3 ^ k)` modulo `3 ^ (k + 2)`. -/
private theorem two_pow_two_mul_three_pow_lift (k : ℕ) :
    ∃ u : ℤ, ¬ ((3 : ℤ) ∣ u) ∧
      ((2 : ℤ) ^ (2 * 3 ^ k) - (1 + (3 : ℤ) ^ (k + 1) * u)) % (3 : ℤ) ^ (k + 2) = 0 := by
  induction k with
  | zero => exact ⟨1, by omega, by norm_num⟩
  | succ k ih =>
    obtain ⟨u, hu3, hmod⟩ := ih
    obtain ⟨q, hq⟩ : ∃ q : ℤ,
        (2 : ℤ) ^ (2 * 3 ^ k) = 1 + (3 : ℤ) ^ (k + 1) * u + (3 : ℤ) ^ (k + 2) * q := by
      have hdiv : (3 : ℤ) ^ (k + 2) ∣ ((2 : ℤ) ^ (2 * 3 ^ k) - (1 + (3 : ℤ) ^ (k + 1) * u)) :=
        Int.dvd_of_emod_eq_zero hmod
      obtain ⟨q, hq⟩ := hdiv
      exact ⟨q, by linarith⟩
    refine ⟨u, hu3, ?_⟩
    apply Int.emod_eq_zero_of_dvd
    have hpow : (2 : ℤ) ^ (2 * 3 ^ (k + 1)) = ((2 : ℤ) ^ (2 * 3 ^ k)) ^ 3 := by
      rw [← pow_mul]; congr 1; rw [pow_succ]; ring
    rw [hpow, hq]
    set M' : ℤ := (3 : ℤ) ^ k
    have hM1 : (3 : ℤ) ^ (k + 1) = 3 * M' := by simp [M', pow_succ']
    have hM2 : (3 : ℤ) ^ (k + 2) = 9 * M' := by simp [M', pow_succ']; ring
    have hM3 : (3 : ℤ) ^ (k + 3) = 27 * M' := by simp [M', pow_succ']; ring
    rw [hM1, hM2, hM3]
    refine ⟨q + M' * (u + 3 * q) ^ 2 + M' ^ 2 * (u + 3 * q) ^ 3, ?_⟩
    ring

/-- Elementary 3-adic LTE for powers of 2: `3 ^ (k + 1) ∣ 2 ^ m - 1 → 2 * 3 ^ k ∣ m`. -/
theorem three_pow_dvd_of_dvd_two_pow_sub_one :
    ∀ (k m : ℕ), 3 ^ (k + 1) ∣ 2 ^ m - 1 → 2 * 3 ^ k ∣ m := by
  intro k
  induction k with
  | zero =>
    intro m hdiv
    simp only [pow_zero, mul_one] at hdiv ⊢
    by_contra hodd
    obtain ⟨r, rfl⟩ : ∃ r, m = 2 * r + 1 := ⟨m / 2, by omega⟩
    have h2m : 2 ^ (2 * r + 1) % 3 = 2 := by
      rw [pow_succ, pow_mul, Nat.mul_mod]
      have h4 : (2 ^ 2) ^ r % 3 = 1 % 3 := nat_pow_mod_one (by norm_num) r
      rw [h4]
    have hpos : 1 ≤ 2 ^ (2 * r + 1) := Nat.one_le_pow _ 2 (by norm_num)
    omega
  | succ k ih =>
    intro m hdiv
    have hprev : 2 * 3 ^ k ∣ m :=
      ih m (dvd_trans (pow_dvd_pow 3 (by omega : k + 1 ≤ k + 1 + 1)) hdiv)
    obtain ⟨t, rfl⟩ := hprev
    obtain ⟨u, hu3, hmod⟩ := two_pow_two_mul_three_pow_lift k
    -- Show a ^ t ≡ 1 + t * 3^(k+1) * u (mod 3^(k+2))
    set a : ℤ := (2 : ℤ) ^ (2 * 3 ^ k)
    set M : ℤ := (3 : ℤ) ^ (k + 1)
    have ha : (3 * M) ∣ (a - (1 + M * u)) := by
      have : (3 : ℤ) ^ (k + 2) = 3 * M := by simp [M, pow_succ']
      rw [← this]
      exact Int.dvd_of_emod_eq_zero hmod
    have hM3 : (3 : ℤ) ∣ M := by
      change (3 : ℤ) ∣ (3 : ℤ) ^ (k + 1)
      exact dvd_pow_self 3 (by omega)
    have hpow_t : ∀ s : ℕ, (3 * M) ∣ (a ^ s - (1 + (s : ℤ) * M * u)) := by
      intro s
      induction s with
      | zero => simp
      | succ s ihs =>
        obtain ⟨c1, hc1⟩ := ihs
        obtain ⟨c2, hc2⟩ := ha
        obtain ⟨M', hM'⟩ := hM3
        have ha_eq : a = 1 + M * u + 3 * M * c2 := by linarith
        have has_eq : a ^ s = 1 + (s : ℤ) * M * u + 3 * M * c1 := by linarith
        rw [pow_succ, has_eq, ha_eq]
        refine ⟨c1 + c2 + (s : ℤ) * M' * u ^ 2 + (s : ℤ) * M * u * c2 +
          M * u * c1 + 3 * M * c1 * c2, ?_⟩
        rw [hM']
        push_cast
        ring
    have hdvdZ : (3 * M) ∣ (a ^ t - 1) := by
      have h1 : 1 ≤ 2 ^ (2 * 3 ^ k * t) := Nat.one_le_pow _ 2 (by norm_num)
      have hz : ((3 ^ (k + 2) : ℕ) : ℤ) ∣ (((2 ^ (2 * 3 ^ k * t) - 1 : ℕ) : ℤ)) :=
        Int.natCast_dvd_natCast.mpr hdiv
      rw [Nat.cast_sub h1] at hz
      have h3M : ((3 ^ (k + 2) : ℕ) : ℤ) = 3 * M := by simp [M, pow_succ']
      have hat : (((2 ^ (2 * 3 ^ k * t) : ℕ) : ℤ)) = a ^ t := by
        simp [a, pow_mul]
      rw [h3M, hat] at hz
      simpa using hz
    have htu : (3 * M) ∣ ((t : ℤ) * M * u) := by
      have hdiff := dvd_sub hdvdZ (hpow_t t)
      have heq : a ^ t - 1 - (a ^ t - (1 + (t : ℤ) * M * u)) = (t : ℤ) * M * u := by ring
      rw [heq] at hdiff
      exact hdiff
    have hMpos : (0 : ℤ) < M := by positivity
    have h3tu : (3 : ℤ) ∣ (t : ℤ) * u := by
      have hrew : (t : ℤ) * M * u = ((t : ℤ) * u) * M := by ring
      rw [hrew, mul_comm (3 : ℤ) M] at htu
      rw [mul_comm ((t : ℤ) * u) M] at htu
      exact (mul_dvd_mul_iff_left (ne_of_gt hMpos)).mp htu
    have h3t : (3 : ℤ) ∣ (t : ℤ) := by
      have hmod0 : ((t : ℤ) * u) % 3 = 0 := Int.emod_eq_zero_of_dvd h3tu
      have hu12 : u % 3 = 1 ∨ u % 3 = 2 := by
        have : u % 3 ≠ 0 := fun h => hu3 (Int.dvd_of_emod_eq_zero h)
        omega
      have ht012 : (t : ℤ) % 3 = 0 ∨ (t : ℤ) % 3 = 1 ∨ (t : ℤ) % 3 = 2 := by omega
      have hmulmod : ((t : ℤ) * u) % 3 = (((t : ℤ) % 3) * (u % 3)) % 3 := Int.mul_emod _ _ _
      have ht0 : (t : ℤ) % 3 = 0 := by
        rcases hu12 with hu | hu <;> rcases ht012 with ht | ht | ht
        all_goals (rw [hu, ht] at hmulmod; omega)
      exact Int.dvd_of_emod_eq_zero ht0
    obtain ⟨s, hs⟩ := Int.natCast_dvd_natCast.mp h3t
    exact ⟨s, by rw [hs, pow_succ]; ring⟩

theorem three_pow_dvd_of_dvd_two_pow_add_one (k m : ℕ) (hdiv : 3 ^ (k + 1) ∣ 2 ^ m + 1) :
    3 ^ k ∣ m ∧ Odd m := by
  have h2m : 3 ^ (k + 1) ∣ 2 ^ (2 * m) - 1 := by
    have hfac : 2 ^ (2 * m) - 1 = (2 ^ m - 1) * (2 ^ m + 1) := by
      have h1 : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 (by norm_num)
      zify [Nat.one_le_pow (2 * m) 2 (by norm_num), h1]
      rw [mul_comm 2 m, pow_mul]; ring
    rw [hfac]
    exact dvd_mul_of_dvd_right hdiv _
  have hmul := three_pow_dvd_of_dvd_two_pow_sub_one k (2 * m) h2m
  obtain ⟨t, ht⟩ := hmul
  have hdvd : 3 ^ k ∣ m := ⟨t, by linarith⟩
  have hodd : Odd m := by
    by_contra hev
    rw [Nat.not_odd_iff_even] at hev
    obtain ⟨r, rfl⟩ := hev
    have h3 : 3 ∣ 2 ^ (r + r) + 1 := dvd_trans (pow_dvd_pow 3 (by omega : 1 ≤ k + 1)) hdiv
    have hmod : 2 ^ (r + r) % 3 = 1 := by
      rw [show r + r = 2 * r by omega, pow_mul]
      exact nat_pow_mod_one (a := 2 ^ 2) (m := 3) (by norm_num) r
    omega
  exact ⟨hdvd, hodd⟩

/-- Elementary all-`L` binary NAF weight growth: for `L ≥ 3` and `U > 0` with `nafWeight U ≤ 2`,
`nafWeight (3 ^ L * U) ≥ 3`. Uses only elementary 2-adic and 3-adic LTE (no Baker bounds). -/
theorem nafWeight_three_pow_mul_ge_three (L : ℕ) (hL : 3 ≤ L) (U : ℤ) (hU : 0 < U)
    (hw : nafWeight U ≤ 2) : 3 ≤ nafWeight ((3 : ℤ) ^ L * U) := by
  obtain ⟨k, u, huodd, rfl⟩ := int_factor_two_pow U (ne_of_gt hU)
  rw [nafWeight_two_pow_mul] at hw
  rw [show (3 : ℤ) ^ L * ((2 : ℤ) ^ k * u) = (2 : ℤ) ^ k * ((3 : ℤ) ^ L * u) by ring,
    nafWeight_two_pow_mul]
  have hupos : 0 < u := by
    have : (0 : ℤ) < (2 : ℤ) ^ k := by positivity
    nlinarith
  by_contra hlt
  have hw' : nafWeight ((3 : ℤ) ^ L * u) ≤ 2 := by omega
  have hprod_odd : ((3 : ℤ) ^ L * u) % 2 ≠ 0 := by
    have h3odd : (3 : ℤ) ^ L % 2 = 1 := by
      simpa using int_pow_mod_one (a := 3) (m := 2) (by norm_num) L
    rw [Int.mul_emod, h3odd]; omega
  -- Helper: `3 ^ m = 2 ^ f ± 1` has no solutions for `m ≥ 3`
  have no_catalan : ∀ (m f : ℕ) (η : ℤ), 3 ≤ m → (η = 1 ∨ η = -1) →
      (3 : ℤ) ^ m ≠ (2 : ℤ) ^ f + η := by
    intro m f η hm hη heq
    rcases hη with rfl | rfl
    · -- 3^m = 2^f + 1
      have hf3 : 3 ≤ f := by
        have : (27 : ℤ) ≤ (3 : ℤ) ^ m := by
          have := pow_le_pow_right₀ (by norm_num : (1 : ℤ) ≤ 3) hm
          norm_num at this; exact this
        by_contra hflt
        interval_cases f <;> omega
      have h8 : (8 : ℤ) ∣ (3 : ℤ) ^ m - 1 := by
        have : (3 : ℤ) ^ m - 1 = (2 : ℤ) ^ f := by linarith
        rw [this]
        have h := pow_dvd_pow (2 : ℤ) hf3
        norm_num at h; exact h
      have h8n : 2 ^ (1 + 2) ∣ 3 ^ m - 1 := by
        have h1 : 1 ≤ 3 ^ m := Nat.one_le_pow m 3 (by norm_num)
        exact Int.natCast_dvd_natCast.mp (by rw [Nat.cast_sub h1]; simpa using h8)
      obtain ⟨r, rfl⟩ := two_pow_dvd_of_dvd_three_pow_sub_one 1 m h8n
      simp only [pow_one] at hm heq h8 h8n
      have hr2 : 2 ≤ r := by omega
      have hfac : ((3 : ℤ) ^ r - 1) * ((3 : ℤ) ^ r + 1) = (2 : ℤ) ^ f := by
        have : (3 : ℤ) ^ (2 * r) = ((3 : ℤ) ^ r) ^ 2 := by rw [mul_comm, pow_mul]
        nlinarith
      -- gcd(3^r - 1, 3^r + 1) = 2, so one of them must be 2, impossible since 3^r - 1 >= 8
      have hge8n : 8 ≤ 3 ^ r - 1 := by
        have := Nat.pow_le_pow_right (by norm_num : 1 ≤ 3) hr2
        norm_num at this; omega
      have h3r_nat : (3 ^ r - 1) * (3 ^ r + 1) = 2 ^ f := by
        have h1 : 1 ≤ 3 ^ r := Nat.one_le_pow r 3 (by norm_num)
        zify [h1]; exact hfac
      have hd1 : 3 ^ r - 1 ∣ 2 ^ f := ⟨3 ^ r + 1, h3r_nat.symm⟩
      have hd2 : 3 ^ r + 1 ∣ 2 ^ f := ⟨3 ^ r - 1, by rw [mul_comm]; exact h3r_nat.symm⟩
      obtain ⟨a, _, ha⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hd1
      obtain ⟨b, _, hb⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hd2
      have ha3 : 3 ≤ a := by
        by_contra halt; interval_cases a <;> omega
      have hb3 : 3 ≤ b := by
        have : 3 ^ r - 1 < 3 ^ r + 1 := by omega
        rw [ha, hb] at this
        by_contra hblt; interval_cases b <;> omega
      have hdiff : 2 ^ b - 2 ^ a = 2 := by omega
      have h4a : 4 ∣ 2 ^ a := pow_dvd_pow 2 (by omega : 2 ≤ a)
      have h4b : 4 ∣ 2 ^ b := pow_dvd_pow 2 (by omega : 2 ≤ b)
      have h4d : 4 ∣ 2 ^ b - 2 ^ a := Nat.dvd_sub h4b h4a
      rw [hdiff] at h4d; omega
    · -- 3^m = 2^f - 1, so 2^f = 3^m + 1; for f >= 3, 8 ∣ 3^m + 1, impossible (3^m ≡ 1 or 3 mod 8)
      have hf3 : 3 ≤ f := by
        have : (27 : ℤ) ≤ (3 : ℤ) ^ m := by
          have := pow_le_pow_right₀ (by norm_num : (1 : ℤ) ≤ 3) hm
          norm_num at this; exact this
        by_contra hflt; interval_cases f <;> omega
      have hmod8 : (3 : ℤ) ^ m % 8 = 1 ∨ (3 : ℤ) ^ m % 8 = 3 := by
        clear heq hf3 hm hprod_odd hw' hlt hw hupos huodd
        induction m with
        | zero => left; norm_num
        | succ j ihj =>
          rw [pow_succ]; rcases ihj with h | h <;> [right; left] <;> omega
      have h2f8 : (2 : ℤ) ^ f % 8 = 0 := by
        have h8 : (8 : ℤ) ∣ (2 : ℤ) ^ f := by
          have h := pow_dvd_pow (2 : ℤ) hf3
          norm_num at h; exact h
        omega
      omega
  have hprod_ge27 : (27 : ℤ) ≤ (3 : ℤ) ^ L * u := by
    have : (27 : ℤ) ≤ (3 : ℤ) ^ L := by
      have := pow_le_pow_right₀ (by norm_num : (1 : ℤ) ≤ 3) hL
      norm_num at this; exact this
    nlinarith
  rcases nafWeight_le_two_odd hprod_odd hw' with h1 | ⟨f, s₂, η, hf, hs₂, hη, hprod_eq⟩
  · omega
  · have hs₂_pos : s₂ = 1 := by
      rcases hs₂ with rfl | rfl
      · rfl
      · have : (4 : ℤ) ≤ (2 : ℤ) ^ f := by
          have := pow_le_pow_right₀ (by norm_num : (1 : ℤ) ≤ 2) hf
          norm_num at this; exact this
        rcases hη with rfl | rfl <;> omega
    subst hs₂_pos
    simp only [one_mul] at hprod_eq
    rcases nafWeight_le_two_odd huodd hw with hu1 | ⟨d, s₁, ε, hd, hs₁, hε, rfl⟩
    · rcases hu1 with rfl | rfl
      · exact no_catalan L f η hL hη (by simpa using hprod_eq)
      · omega
    · have hs₁_pos : s₁ = 1 := by
        rcases hs₁ with rfl | rfl
        · rfl
        · have : (4 : ℤ) ≤ (2 : ℤ) ^ d := by
            have := pow_le_pow_right₀ (by norm_num : (1 : ℤ) ≤ 2) hd
            norm_num at this; exact this
          rcases hε with rfl | rfl <;> omega
      subst hs₁_pos
      simp only [one_mul] at hprod_eq
      -- Now 3^L * (2^d + ε) = 2^f + η with L ≥ 3, d ≥ 2, f ≥ 2
      have hf5 : 5 ≤ f := by
        have h3L : (27 : ℤ) ≤ (3 : ℤ) ^ L := by
          have := pow_le_pow_right₀ (by norm_num : (1 : ℤ) ≤ 3) hL
          norm_num at this; exact this
        have hu3 : (3 : ℤ) ≤ (2 : ℤ) ^ d + ε := by
          have : (4 : ℤ) ≤ (2 : ℤ) ^ d := by
            have := pow_le_pow_right₀ (by norm_num : (1 : ℤ) ≤ 2) hd
            norm_num at this; exact this
          rcases hε with rfl | rfl <;> omega
        have h81 : (81 : ℤ) ≤ (2 : ℤ) ^ f + η := by nlinarith
        by_contra hflt; interval_cases f <;> rcases hη with rfl | rfl <;> omega
      -- Step 1: 3-adic LTE gives a large lower bound on f: f ≥ 3^(L - 1) (and 2*3^(L-1) if η = -1)
      have h3L_dvd_f : (3 : ℤ) ^ L ∣ (2 : ℤ) ^ f + η := ⟨(2 : ℤ) ^ d + ε, hprod_eq.symm⟩
      have hf_lower : 3 ^ (L - 1) ≤ f := by
        rcases hη with rfl | rfl
        · have hdvdn : 3 ^ ((L - 1) + 1) ∣ 2 ^ f + 1 := by
            rw [show L - 1 + 1 = L by omega]
            exact Int.natCast_dvd_natCast.mp (by simpa using h3L_dvd_f)
          have ⟨h3k, _⟩ := three_pow_dvd_of_dvd_two_pow_add_one (L - 1) f hdvdn
          exact Nat.le_of_dvd (by omega) h3k
        · have hdvdn : 3 ^ ((L - 1) + 1) ∣ 2 ^ f - 1 := by
            rw [show L - 1 + 1 = L by omega]
            have h1 : 1 ≤ 2 ^ f := Nat.one_le_pow f 2 (by norm_num)
            exact Int.natCast_dvd_natCast.mp (by rw [Nat.cast_sub h1]; simpa [sub_eq_add_neg] using h3L_dvd_f)
          have h3k := three_pow_dvd_of_dvd_two_pow_sub_one (L - 1) f hdvdn
          have hposf : 0 < f := by omega
          have hle := Nat.le_of_dvd hposf h3k
          omega
      -- Step 2: 2-adic LTE gives an upper bound on d
      have hd_lt_f : d < f := by
        have h3L : (27 : ℤ) ≤ (3 : ℤ) ^ L := by
          have := pow_le_pow_right₀ (by norm_num : (1 : ℤ) ≤ 3) hL
          norm_num at this; exact this
        have : (2 : ℤ) ^ d < (2 : ℤ) ^ f := by
          have h4 : (4 : ℤ) ≤ (2 : ℤ) ^ d := by
            have := pow_le_pow_right₀ (by norm_num : (1 : ℤ) ≤ 2) hd
            norm_num at this; exact this
          rcases hε with rfl | rfl <;> rcases hη with rfl | rfl <;> nlinarith
        by_contra hge
        have : (2 : ℤ) ^ f ≤ (2 : ℤ) ^ d := pow_le_pow_right₀ (by norm_num) (by omega)
        omega
      have h2d_dvd : (2 : ℤ) ^ d ∣ ((3 : ℤ) ^ L * ε - η) := by
        refine ⟨(2 : ℤ) ^ (f - d) - (3 : ℤ) ^ L, ?_⟩
        have hfd : (2 : ℤ) ^ d * (2 : ℤ) ^ (f - d) = (2 : ℤ) ^ f := by
          rw [← pow_add, Nat.add_sub_cancel' (le_of_lt hd_lt_f)]
        linarith
      -- Case split on parity of L and sign ε*η
      rcases Nat.even_or_odd L with ⟨m, rfl⟩ | ⟨m, rfl⟩
      · -- L = m + m even: 3^L ≡ 1 (mod 4)
        have h3mod4 : (3 : ℤ) ^ (m + m) % 4 = 1 := by
          rw [show m + m = 2 * m by omega, pow_mul]
          exact int_pow_mod_one (a := (3 : ℤ) ^ 2) (m := 4) (by norm_num) m
        have h4d : (4 : ℤ) ∣ ((3 : ℤ) ^ (m + m) * ε - η) := by
          have h4p : (4 : ℤ) ∣ (2 : ℤ) ^ d := by
            have h := pow_dvd_pow (2 : ℤ) hd
            norm_num at h; exact h
          exact dvd_trans h4p h2d_dvd
        have hsame : ε = η := by
          rcases hε with rfl | rfl <;> rcases hη with rfl | rfl <;> omega
        subst hsame
        -- 2^d ∣ 3^(2m) - 1, so 2^(d-2) ∣ 2m, hence 2^d ≤ 8*m = 4*L
        have h2d_sub : 2 ^ ((d - 2) + 2) ∣ 3 ^ (m + m) - 1 := by
          rw [Nat.sub_add_cancel hd]
          have h1 : 1 ≤ 3 ^ (m + m) := Nat.one_le_pow _ 3 (by norm_num)
          apply Int.natCast_dvd_natCast.mp
          rw [Nat.cast_sub h1]
          rcases hε with rfl | rfl
          · simpa using h2d_dvd
          · have hneg : (3 : ℤ) ^ (m + m) * (-1) - (-1) = -((3 : ℤ) ^ (m + m) - 1) := by ring
            rw [hneg] at h2d_dvd
            simpa using dvd_neg.mp h2d_dvd
        have hdm : 2 ^ (d - 2) ∣ (m + m) := two_pow_dvd_of_dvd_three_pow_sub_one (d - 2) (m + m) h2d_sub
        have h2d_le : (2 : ℤ) ^ d ≤ 4 * (m + m : ℤ) := by
          have hle := Nat.le_of_dvd (by omega) hdm
          have : 2 ^ d = 4 * 2 ^ (d - 2) := by
            have := Nat.sub_add_cancel hd
            conv_lhs => rw [← this, pow_add]
            ring
          zify at hle this
          omega
        -- Compare size: 2^f + ε = 3^(2m) * (2^d + ε) ≤ 3^(2m) * (8m + 1) < 2^(3^(2m - 1)) - 1!
        -- Prove 3^(2m) * (8m + 1) + 1 < 2^(3^(2m - 1)) for m ≥ 2 (since 2m ≥ 3 ⇒ m ≥ 2)
        have hm2 : 2 ≤ m := by omega
        have h2f_ub : (2 : ℤ) ^ f ≤ (3 : ℤ) ^ (m + m) * (4 * (m + m : ℤ) + 1) + 1 := by
          have h3pos : (0 : ℤ) < (3 : ℤ) ^ (m + m) := by positivity
          rcases hε with rfl | rfl <;> nlinarith
        have hbig : (3 : ℤ) ^ (m + m) * (4 * (m + m : ℤ) + 1) + 1 < (2 : ℤ) ^ (3 ^ (m + m - 1)) := by
          clear h2f_ub h2d_le hdm h2d_sub h4d h2d_dvd hd_lt_f hf_lower h3L_dvd_f hf5 hprod_eq
            h3mod4 hprod_ge27 hprod_odd hw' hlt hw hupos huodd no_catalan hL hd hf
          induction m, hm2 using Nat.le_induction with
          | base => norm_num
          | succ r hr ihr =>
            have hstep_exp : 3 ^ (r + 1 + (r + 1) - 1) = 9 * 3 ^ (r + r - 1) := by
              have : r + 1 + (r + 1) - 1 = (r + r - 1) + 2 := by omega
              rw [this, pow_add]; ring
            rw [hstep_exp, mul_comm 9 _, pow_mul]
            have hpow3 : (3 : ℤ) ^ (r + 1 + (r + 1)) = 9 * (3 : ℤ) ^ (r + r) := by
              have : r + 1 + (r + 1) = (r + r) + 2 := by omega
              rw [this, pow_add]; ring
            rw [hpow3]
            have hB : (2 : ℤ) ^ (3 ^ (r + r - 1)) ≥ 2 ^ 27 := by
              apply pow_le_pow_right₀ (by norm_num)
              have : 3 ≤ r + r - 1 := by omega
              exact le_trans (by norm_num : 27 ≤ 3 ^ 3) (pow_le_pow_right₀ (by norm_num) this)
            have hlin : 9 * (3 : ℤ) ^ (r + r) * (4 * (r + 1 + (r + 1) : ℤ) + 1) + 1 ≤
                18 * ((3 : ℤ) ^ (r + r) * (4 * (r + r : ℤ) + 1) + 1) := by
              have h3pos : (0 : ℤ) < (3 : ℤ) ^ (r + r) := by positivity
              have : (4 * ((r + 1 + (r + 1) : ℕ) : ℤ) + 1) ≤ 2 * (4 * ((r + r : ℕ) : ℤ) + 1) := by
                push_cast; omega
              nlinarith
            have h9 : (18 : ℤ) * ((2 : ℤ) ^ (3 ^ (r + r - 1))) ≤ ((2 : ℤ) ^ (3 ^ (r + r - 1))) ^ 9 := by
              have hX : (18 : ℤ) ≤ ((2 : ℤ) ^ (3 ^ (r + r - 1))) ^ 8 := by
                have h2 : (2 : ℤ) ≤ (2 : ℤ) ^ (3 ^ (r + r - 1)) := by omega
                have := pow_le_pow_left₀ (by norm_num : (0 : ℤ) ≤ 2) h2 8
                norm_num at this; omega
              have hposX : (0 : ℤ) ≤ (2 : ℤ) ^ (3 ^ (r + r - 1)) := by positivity
              have : ((2 : ℤ) ^ (3 ^ (r + r - 1))) ^ 9 = ((2 : ℤ) ^ (3 ^ (r + r - 1))) ^ 8 *
                  (2 : ℤ) ^ (3 ^ (r + r - 1)) := by rw [pow_succ]
              rw [this]; nlinarith
            push_cast at hlin ⊢
            linarith
        have h2f_lb : (2 : ℤ) ^ (3 ^ (m + m - 1)) ≤ (2 : ℤ) ^ f :=
          pow_le_pow_right₀ (by norm_num) hf_lower
        linarith
      · -- L = 2*m + 1 odd (m ≥ 1): 3^L ≡ 3 (mod 8), so 2^d ∣ 3^L * ε - η forces ε = -η and d = 2!
        have h3mod8 : (3 : ℤ) ^ (2 * m + 1) % 8 = 3 := by
          rw [pow_succ, pow_mul, Int.mul_emod]
          have h9 : ((3 : ℤ) ^ 2) ^ m % 8 = 1 % 8 := int_pow_mod_one (by norm_num) m
          rw [h9]; norm_num
        have h4d : (4 : ℤ) ∣ ((3 : ℤ) ^ (2 * m + 1) * ε - η) := by
          have h4p : (4 : ℤ) ∣ (2 : ℤ) ^ d := by
            have h := pow_dvd_pow (2 : ℤ) hd
            norm_num at h; exact h
          exact dvd_trans h4p h2d_dvd
        have hopp : ε = -η := by
          rcases hε with rfl | rfl <;> rcases hη with rfl | rfl <;> omega
        have hd2 : d = 2 := by
          by_contra hne
          have h8d : (8 : ℤ) ∣ ((3 : ℤ) ^ (2 * m + 1) * ε - η) := by
            have h8p : (8 : ℤ) ∣ (2 : ℤ) ^ d := by
              have h := pow_dvd_pow (2 : ℤ) (by omega : 3 ≤ d)
              norm_num at h; exact h
            exact dvd_trans h8p h2d_dvd
          rcases hε with rfl | rfl <;> rcases hη with rfl | rfl <;> omega
        subst hd2
        rcases hε with rfl | rfl
        · -- ε = 1, η = -1: 5 * 3^(2m+1) = 2^f - 1 with 2m+1 ≥ 3
          have hηn : η = -1 := by omega
          subst hηn
          -- 9 ∣ 2^f - 1 ⇒ 6 ∣ f ⇒ 7 ∣ 2^f - 1 = 5 * 3^(2m+1), impossible!
          have h9 : 3 ^ (1 + 1) ∣ 2 ^ f - 1 := by
            have h1 : 1 ≤ 2 ^ f := Nat.one_le_pow f 2 (by norm_num)
            have h9z : (9 : ℤ) ∣ (2 : ℤ) ^ f - 1 := by
              have h9L : (9 : ℤ) ∣ (3 : ℤ) ^ (2 * m + 1) := by
                have := pow_dvd_pow (3 : ℤ) (by omega : 2 ≤ 2 * m + 1)
                norm_num at this; exact this
              have : (2 : ℤ) ^ f - 1 = (3 : ℤ) ^ (2 * m + 1) * 5 := by linarith
              rw [this]; exact dvd_mul_of_dvd_left h9L 5
            exact Int.natCast_dvd_natCast.mp (by rw [Nat.cast_sub h1]; simpa using h9z)
          have h6f : 2 * 3 ^ 1 ∣ f := three_pow_dvd_of_dvd_two_pow_sub_one 1 f h9
          obtain ⟨t, ht⟩ := h6f
          have h7 : (7 : ℤ) ∣ (2 : ℤ) ^ f - 1 := by
            rw [ht, show 2 * 3 ^ 1 * t = 3 * (2 * t) by omega, pow_mul]
            have h8m : ∀ n : ℕ, (8 : ℤ) ^ n % 7 = 1 := by
              intro n; induction n with
              | zero => norm_num
              | succ j ihj => rw [pow_succ]; omega
            have := h8m (2 * t)
            norm_num at this ⊢
            omega
          have h7p : (7 : ℤ) ∣ 5 * (3 : ℤ) ^ (2 * m + 1) := by
            have : 5 * (3 : ℤ) ^ (2 * m + 1) = (2 : ℤ) ^ f - 1 := by linarith
            rw [this]; exact h7
          have h7_not : ¬ ((7 : ℤ) ∣ 5 * (3 : ℤ) ^ (2 * m + 1)) := by
            have hmod7 : ∀ n : ℕ, (3 : ℤ) ^ n % 7 ≠ 0 := by
              intro n; induction n with
              | zero => norm_num
              | succ j ihj => rw [pow_succ]; omega
            have := hmod7 (2 * m + 1)
            omega
          exact h7_not h7p
        · -- ε = -1, η = 1: 3 * 3^(2m+1) = 3^(2m+2) = 2^f + 1, impossible by no_catalan!
          have hηp : η = 1 := by omega
          subst hηp
          apply no_catalan (2 * m + 2) f 1 (by omega) (Or.inl rfl)
          rw [pow_succ]
          linarith

/-- Elementary all-`A` balanced ternary weight growth: for `A ≥ 4` and `V > 0` with
`bal3Weight V ≤ 2`, `bal3Weight (2 ^ A * V) ≥ 4`. Uses only parity and elementary LTE. -/
theorem bal3Weight_two_pow_mul_ge_four (A : ℕ) (hA : 4 ≤ A) (V : ℤ) (hV : 0 < V)
    (hw : bal3Weight V ≤ 2) : 4 ≤ bal3Weight ((2 : ℤ) ^ A * V) := by
  obtain ⟨k, v, hvc, rfl⟩ := int_factor_three_pow V (ne_of_gt hV)
  rw [bal3Weight_three_pow_mul] at hw
  rw [show (2 : ℤ) ^ A * ((3 : ℤ) ^ k * v) = (3 : ℤ) ^ k * ((2 : ℤ) ^ A * v) by ring,
    bal3Weight_three_pow_mul]
  have hvpos : 0 < v := by
    have : (0 : ℤ) < (3 : ℤ) ^ k := by positivity
    nlinarith
  have heven : ((2 : ℤ) ^ A * v) % 2 = 0 := by
    have h2A : (2 : ℤ) ∣ (2 : ℤ) ^ A := dvd_pow_self 2 (by omega)
    have : (2 : ℤ) ∣ (2 : ℤ) ^ A * v := dvd_mul_of_dvd_left h2A v
    omega
  have hpar := bal3Weight_mod_two ((2 : ℤ) ^ A * v)
  by_contra hlt
  have hw2 : bal3Weight ((2 : ℤ) ^ A * v) ≤ 2 := by omega
  have hpc : ((2 : ℤ) ^ A * v) % 3 ≠ 0 := by
    have h2m : ∀ n : ℕ, (2 : ℤ) ^ n % 3 = 1 ∨ (2 : ℤ) ^ n % 3 = 2 := by
      intro n; induction n with
      | zero => left; norm_num
      | succ j ihj => rw [pow_succ, Int.mul_emod]; rcases ihj with h | h <;> rw [h] <;> norm_num
    have h2A := h2m A
    have hv12 : v % 3 = 1 ∨ v % 3 = 2 := by omega
    rw [Int.mul_emod]
    rcases h2A with h2 | h2 <;> rcases hv12 with hv | hv <;> rw [h2, hv] <;> norm_num
  have hge16 : (16 : ℤ) ≤ (2 : ℤ) ^ A * v := by
    have : (16 : ℤ) ≤ (2 : ℤ) ^ A := by
      have := pow_le_pow_right₀ (by norm_num : (1 : ℤ) ≤ 2) hA
      norm_num at this; exact this
    nlinarith
  rcases bal3Weight_le_two_coprime3 hpc hw2 with h1 | ⟨f, s₂, η, hf, hs₂, hη, hprod_eq⟩
  · omega
  · have hs₂_pos : s₂ = 1 := by
      rcases hs₂ with rfl | rfl
      · rfl
      · have : (3 : ℤ) ≤ (3 : ℤ) ^ f := by
          have := pow_le_pow_right₀ (by norm_num : (1 : ℤ) ≤ 3) hf
          simpa using this
        rcases hη with rfl | rfl <;> omega
    subst hs₂_pos
    simp only [one_mul] at hprod_eq
    -- 2^A * v = 3^f + η with A ≥ 4; since 2^4 = 16 ∣ 3^f + η and 3^f + 1 ≢ 0 (mod 8), η = -1!
    have hη_neg : η = -1 := by
      rcases hη with rfl | rfl
      · exfalso
        have h8 : (8 : ℤ) ∣ (3 : ℤ) ^ f + 1 := by
          have h8A : (8 : ℤ) ∣ (2 : ℤ) ^ A := by
            have := pow_dvd_pow (2 : ℤ) (by omega : 3 ≤ A)
            norm_num at this; exact this
          rw [← hprod_eq]; exact dvd_mul_of_dvd_left h8A v
        have hmod8 : (3 : ℤ) ^ f % 8 = 1 ∨ (3 : ℤ) ^ f % 8 = 3 := by
          clear h8 hprod_eq hge16 hpc hw2 hlt hpar heven hw hvpos hvc hA hf
          induction f with
          | zero => left; norm_num
          | succ j ihj => rw [pow_succ]; rcases ihj with h | h <;> [right; left] <;> omega
        omega
      · rfl
    subst hη_neg
    -- 2^A ∣ 3^f - 1 ⇒ 2^(A - 2) ∣ f ⇒ f ≥ 2^(A - 2)
    have h2A_dvd : 2 ^ ((A - 2) + 2) ∣ 3 ^ f - 1 := by
      rw [Nat.sub_add_cancel (by omega : 2 ≤ A)]
      have h1 : 1 ≤ 3 ^ f := Nat.one_le_pow f 3 (by norm_num)
      apply Int.natCast_dvd_natCast.mp
      rw [Nat.cast_sub h1]
      exact ⟨v, by push_cast; linarith⟩
    have hf_dvd := two_pow_dvd_of_dvd_three_pow_sub_one (A - 2) f h2A_dvd
    have hf_pos : 0 < f := by omega
    have hf_lb : 2 ^ (A - 2) ≤ f := Nat.le_of_dvd hf_pos hf_dvd
    rcases bal3Weight_le_two_coprime3 hvc hw with hv1 | ⟨d, s₁, ε, hd, hs₁, hε, rfl⟩
    · -- v = 1: 2^A = 3^f - 1 with A ≥ 4, so f ≥ 2^(A-2) ≥ 4, hence 3^f - 1 ≥ 3^(2^(A-2)) - 1 > 2^A
      rcases hv1 with rfl | rfl
      · have hbig : (2 : ℤ) ^ A < (3 : ℤ) ^ (2 ^ (A - 2)) - 1 := by
          clear hprod_eq hf_lb hf_dvd h2A_dvd hge16 hpc hw2 hlt hpar heven hw hvpos hvc hf
          induction A, hA using Nat.le_induction with
          | base => norm_num
          | succ r hr ihr =>
            have hexp : 2 ^ (r + 1 - 2) = 2 * 2 ^ (r - 2) := by
              rw [show r + 1 - 2 = (r - 2) + 1 by omega, pow_succ']
            rw [hexp, pow_mul, pow_succ']
            have h3ge : (3 : ℤ) ^ (2 ^ (r - 2)) ≥ 81 := by
              have : 4 ≤ 2 ^ (r - 2) := by
                have := pow_le_pow_right₀ (by norm_num : 1 ≤ 2) (by omega : 2 ≤ r - 2)
                norm_num at this; exact this
              exact le_trans (by norm_num : (81 : ℤ) ≤ 3 ^ 4) (pow_le_pow_right₀ (by norm_num) this)
            have hsq : ((3 : ℤ) ^ 2) ^ (2 ^ (r - 2)) = ((3 : ℤ) ^ (2 ^ (r - 2))) ^ 2 := by
              rw [← pow_mul, ← pow_mul, mul_comm]
            rw [hsq]
            nlinarith
        have h3f : (3 : ℤ) ^ (2 ^ (A - 2)) ≤ (3 : ℤ) ^ f :=
          pow_le_pow_right₀ (by norm_num) hf_lb
        linarith
      · omega
    · -- v = 3^d + ε (d ≥ 1)
      have hs₁_pos : s₁ = 1 := by
        rcases hs₁ with rfl | rfl
        · rfl
        · have : (3 : ℤ) ≤ (3 : ℤ) ^ d := by
            have := pow_le_pow_right₀ (by norm_num : (1 : ℤ) ≤ 3) hd
            simpa using this
          rcases hε with rfl | rfl <;> omega
      subst hs₁_pos
      simp only [one_mul] at hprod_eq
      -- 2^A * (3^d + ε) = 3^f - 1 ⇒ 3^d ∣ 2^A * ε + 1 ⇒ 3^(d-1) ∣ A ⇒ 3^d ≤ 3*A
      have hd_lt_f : d < f := by
        have h16 : (16 : ℤ) ≤ (2 : ℤ) ^ A := by
          have := pow_le_pow_right₀ (by norm_num : (1 : ℤ) ≤ 2) hA
          norm_num at this; exact this
        have h3d : (3 : ℤ) ≤ (3 : ℤ) ^ d := by
          have := pow_le_pow_right₀ (by norm_num : (1 : ℤ) ≤ 3) hd
          simpa using this
        have : (3 : ℤ) ^ d < (3 : ℤ) ^ f := by
          rcases hε with rfl | rfl <;> nlinarith
        by_contra hge
        have : (3 : ℤ) ^ f ≤ (3 : ℤ) ^ d := pow_le_pow_right₀ (by norm_num) (by omega)
        omega
      have h3d_dvd : (3 : ℤ) ^ d ∣ ((2 : ℤ) ^ A * ε + 1) := by
        refine ⟨(3 : ℤ) ^ (f - d) - (2 : ℤ) ^ A, ?_⟩
        have hfd : (3 : ℤ) ^ d * (3 : ℤ) ^ (f - d) = (3 : ℤ) ^ f := by
          rw [← pow_add, Nat.add_sub_cancel' (le_of_lt hd_lt_f)]
        linarith
      have h3d_le : (3 : ℤ) ^ d ≤ 3 * (A : ℤ) := by
        rcases hε with rfl | rfl
        · have hdvdn : 3 ^ ((d - 1) + 1) ∣ 2 ^ A + 1 := by
            rw [Nat.sub_add_cancel hd]
            exact Int.natCast_dvd_natCast.mp (by simpa using h3d_dvd)
          have ⟨h3k, _⟩ := three_pow_dvd_of_dvd_two_pow_add_one (d - 1) A hdvdn
          have hle := Nat.le_of_dvd (by omega) h3k
          have hpow : 3 ^ d = 3 * 3 ^ (d - 1) := by
            conv_lhs => rw [← Nat.sub_add_cancel hd, pow_succ']
          zify at hle hpow; omega
        · have hdvdn : 3 ^ ((d - 1) + 1) ∣ 2 ^ A - 1 := by
            rw [Nat.sub_add_cancel hd]
            have h1 : 1 ≤ 2 ^ A := Nat.one_le_pow A 2 (by norm_num)
            apply Int.natCast_dvd_natCast.mp
            rw [Nat.cast_sub h1]
            have hneg : (2 : ℤ) ^ A * (-1) + 1 = -((2 : ℤ) ^ A - 1) := by ring
            rw [hneg] at h3d_dvd
            simpa using dvd_neg.mp h3d_dvd
          have h3k := three_pow_dvd_of_dvd_two_pow_sub_one (d - 1) A hdvdn
          have hle := Nat.le_of_dvd (by omega) h3k
          have hpow : 3 ^ d = 3 * 3 ^ (d - 1) := by
            conv_lhs => rw [← Nat.sub_add_cancel hd, pow_succ']
          zify at hle hpow; omega
      -- Now for A ≥ 5: 2^A * (3*A + 1) + 1 < 3^(2^(A-2))! Handle A = 4 directly.
      rcases eq_or_lt_of_le hA with rfl | hA5
      · -- A = 4: 3^d ≤ 12 ⇒ d ∈ {1, 2}, so v = 3^d + ε ∈ {2, 4, 8, 10}, check 16*v + 1 ≠ 3^f!
        have hd2 : d = 1 ∨ d = 2 := by
          have : d ≤ 2 := by
            by_contra hgt
            have := pow_le_pow_right₀ (by norm_num : (1 : ℤ) ≤ 3) (by omega : 3 ≤ d)
            norm_num at this; omega
          omega
        have h3f_val : (3 : ℤ) ^ f = 33 ∨ (3 : ℤ) ^ f = 65 ∨ (3 : ℤ) ^ f = 129 ∨ (3 : ℤ) ^ f = 161 := by
          rcases hd2 with rfl | rfl <;> rcases hε with rfl | rfl <;> norm_num at hprod_eq <;> omega
        have hf_ge4 : 4 ≤ f := by simpa using hf_lb
        have h3f_ge81 : (81 : ℤ) ≤ (3 : ℤ) ^ f := by
          have := pow_le_pow_right₀ (by norm_num : (1 : ℤ) ≤ 3) hf_ge4
          norm_num at this; exact this
        have hf_le4 : f ≤ 4 := by
          by_contra hgt
          have := pow_le_pow_right₀ (by norm_num : (1 : ℤ) ≤ 3) (by omega : 5 ≤ f)
          norm_num at this; omega
        have hf4 : f = 4 := by omega
        subst hf4; norm_num at h3f_val
      · -- A ≥ 5: 2^A * (3*A + 1) + 1 < 3^(2^(A - 2))
        have hA5' : 5 ≤ A := by omega
        have h3f_ub : (3 : ℤ) ^ f ≤ (2 : ℤ) ^ A * (3 * (A : ℤ) + 1) + 1 := by
          have h2pos : (0 : ℤ) < (2 : ℤ) ^ A := by positivity
          rcases hε with rfl | rfl <;> nlinarith
        have hbig : (2 : ℤ) ^ A * (3 * (A : ℤ) + 1) + 1 < (3 : ℤ) ^ (2 ^ (A - 2)) := by
          clear h3f_ub h3d_le h3d_dvd hd_lt_f hprod_eq hf_lb hf_dvd h2A_dvd hge16 hpc hw2 hlt hpar
            heven hw hvpos hvc hA hA5 hd hf
          induction A, hA5' using Nat.le_induction with
          | base => norm_num
          | succ r hr ihr =>
            have hexp : 2 ^ (r + 1 - 2) = 2 * 2 ^ (r - 2) := by
              rw [show r + 1 - 2 = (r - 2) + 1 by omega, pow_succ']
            rw [hexp, pow_mul, pow_succ']
            have hsq : ((3 : ℤ) ^ 2) ^ (2 ^ (r - 2)) = ((3 : ℤ) ^ (2 ^ (r - 2))) ^ 2 := by
              rw [← pow_mul, ← pow_mul, mul_comm]
            rw [hsq]
            have hX : (3 : ℤ) ^ (2 ^ (r - 2)) ≥ 6561 := by
              have : 8 ≤ 2 ^ (r - 2) := by
                have := pow_le_pow_right₀ (by norm_num : 1 ≤ 2) (by omega : 3 ≤ r - 2)
                norm_num at this; exact this
              exact le_trans (by norm_num : (6561 : ℤ) ≤ 3 ^ 8) (pow_le_pow_right₀ (by norm_num) this)
            have hlin : 2 * (2 : ℤ) ^ r * (3 * ((r + 1 : ℕ) : ℤ) + 1) + 1 ≤
                4 * ((2 : ℤ) ^ r * (3 * (r : ℤ) + 1) + 1) := by
              have h2pos : (0 : ℤ) < (2 : ℤ) ^ r := by positivity
              have : 3 * ((r + 1 : ℕ) : ℤ) + 1 ≤ 2 * (3 * (r : ℤ) + 1) := by push_cast; omega
              nlinarith
            nlinarith
        have h3f_lb : (3 : ℤ) ^ (2 ^ (A - 2)) ≤ (3 : ℤ) ^ f :=
          pow_le_pow_right₀ (by norm_num) hf_lb
        linarith

/-! ## Section 4: Computable Syracuse step and exact affine trajectory identities -/

/-- Fuel-bounded factor-of-2 stripper; structurally recursive so `decide` reduces it. -/
def stripTwosFuel : ℕ → ℕ → ℕ → ℕ × ℕ
  | 0, n, a => (a, n)
  | _, 0, a => (a, 0)
  | f + 1, n, a =>
    if n % 2 = 0 then stripTwosFuel f (n / 2) (a + 1) else (a, n)

/-- Strip all factors of 2 from `n`, returning `(v₂(n), n / 2^v₂(n))`. -/
def stripTwosAux (n a : ℕ) : ℕ × ℕ := stripTwosFuel n n a

private theorem stripTwosFuel_eq_of_le :
    ∀ (n f₁ f₂ a : ℕ), n ≤ f₁ → n ≤ f₂ → stripTwosFuel f₁ n a = stripTwosFuel f₂ n a := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro f₁ f₂ a h₁ h₂
    cases n with
    | zero => cases f₁ <;> cases f₂ <;> rfl
    | succ m =>
      obtain ⟨g₁, rfl⟩ : ∃ g₁, f₁ = g₁ + 1 := ⟨f₁ - 1, by omega⟩
      obtain ⟨g₂, rfl⟩ : ∃ g₂, f₂ = g₂ + 1 := ⟨f₂ - 1, by omega⟩
      simp only [stripTwosFuel]
      split_ifs with hev
      · exact ih ((m + 1) / 2) (by omega) g₁ g₂ (a + 1) (by omega) (by omega)
      · rfl

theorem stripTwosAux_succ (m a : ℕ) :
    stripTwosAux (m + 1) a =
      if (m + 1) % 2 = 0 then stripTwosAux ((m + 1) / 2) (a + 1) else (a, m + 1) := by
  change stripTwosFuel (m + 1) (m + 1) a = _
  simp only [stripTwosFuel]
  split_ifs with hev
  · exact stripTwosFuel_eq_of_le ((m + 1) / 2) m ((m + 1) / 2) (a + 1) (by omega) le_rfl
  · rfl

theorem stripTwosAux_spec (n a : ℕ) (hn : 0 < n) :
    2 ^ (stripTwosAux n a).1 * (stripTwosAux n a).2 = 2 ^ a * n ∧
    Odd (stripTwosAux n a).2 ∧ a ≤ (stripTwosAux n a).1 := by
  induction n using Nat.strong_induction_on generalizing a with
  | ind n ih =>
    cases n with
    | zero => omega
    | succ m =>
      rw [stripTwosAux_succ]
      split_ifs with hev
      · have hpos : 0 < (m + 1) / 2 := by omega
        obtain ⟨heq, hodd, hle⟩ := ih ((m + 1) / 2) (by omega) (a + 1) hpos
        refine ⟨?_, hodd, by omega⟩
        have hm2 : 2 * ((m + 1) / 2) = m + 1 := by omega
        rw [heq, pow_succ, mul_assoc, hm2]
      · refine ⟨rfl, ?_, le_rfl⟩
        exact Nat.odd_iff.mpr (by omega)

/-- The 2-adic valuation of `3 * x + 1`. -/
def syracuseVal (x : ℕ) : ℕ := (stripTwosAux (3 * x + 1) 0).1

/-- The accelerated odd Syracuse map `U(x) = (3 * x + 1) / 2 ^ v₂(3 * x + 1)`. -/
def syracuseStep (x : ℕ) : ℕ := (stripTwosAux (3 * x + 1) 0).2

theorem syracuse_spec (x : ℕ) :
    2 ^ syracuseVal x * syracuseStep x = 3 * x + 1 ∧ Odd (syracuseStep x) := by
  have ⟨heq, hodd, _⟩ := stripTwosAux_spec (3 * x + 1) 0 (by omega)
  simpa [syracuseVal, syracuseStep] using And.intro heq hodd

theorem syracuseVal_pos {x : ℕ} (hx : Odd x) : 1 ≤ syracuseVal x := by
  have ⟨heq, hodd⟩ := syracuse_spec x
  obtain ⟨r, rfl⟩ := hx
  obtain ⟨s, hs⟩ := hodd
  by_contra hlt
  have h0 : syracuseVal (2 * r + 1) = 0 := by omega
  rw [h0, hs] at heq
  omega

theorem syracuseStep_pos (x : ℕ) : 0 < syracuseStep x := by
  have ⟨_, hodd⟩ := syracuse_spec x
  obtain ⟨s, hs⟩ := hodd
  omega

theorem syracuseStep_not_dvd_three (x : ℕ) : ¬ (3 ∣ syracuseStep x) := by
  have ⟨heq, _⟩ := syracuse_spec x
  intro h3
  obtain ⟨q, hq⟩ := h3
  have h3x : 3 ∣ 3 * x + 1 := ⟨2 ^ syracuseVal x * q, by rw [← heq, hq]; ring⟩
  omega

theorem syracuseStep_iterate_odd (x : ℕ) (hx : Odd x) (j : ℕ) : Odd (syracuseStep^[j] x) := by
  induction j with
  | zero => simpa using hx
  | succ j _ =>
    rw [Function.iterate_succ_apply']
    exact (syracuse_spec _).2

/-- Cumulative halving count along the first `L` Syracuse steps from `x`. -/
def syracuseHalvings (x : ℕ) : ℕ → ℕ
  | 0 => 0
  | L + 1 => syracuseHalvings x L + syracuseVal (syracuseStep^[L] x)

/-- Exact affine carry along the first `L` Syracuse steps from `x`. -/
def syracuseCarry (x : ℕ) : ℕ → ℕ
  | 0 => 0
  | L + 1 => 3 * syracuseCarry x L + 2 ^ syracuseHalvings x L

theorem syracuse_affine (x L : ℕ) :
    2 ^ syracuseHalvings x L * syracuseStep^[L] x = 3 ^ L * x + syracuseCarry x L := by
  induction L with
  | zero => simp [syracuseHalvings, syracuseCarry]
  | succ L ih =>
    rw [syracuseHalvings, syracuseCarry, Function.iterate_succ_apply', pow_add, mul_assoc]
    rw [(syracuse_spec _).1, mul_add, mul_one,
      show 2 ^ syracuseHalvings x L * (3 * syracuseStep^[L] x) =
        3 * (2 ^ syracuseHalvings x L * syracuseStep^[L] x) by ring, ih, pow_succ']
    ring

theorem syracuseHalvings_ge_len (x : ℕ) (hx : Odd x) (L : ℕ) : L ≤ syracuseHalvings x L := by
  induction L with
  | zero => simp [syracuseHalvings]
  | succ L ih =>
    rw [syracuseHalvings]
    have h1 := syracuseVal_pos (syracuseStep_iterate_odd x hx L)
    omega

theorem syracuseCarry_not_dvd_three (x L : ℕ) (hL : 1 ≤ L) : ¬ (3 ∣ syracuseCarry x L) := by
  cases L with
  | zero => omega
  | succ L =>
    rw [syracuseCarry]
    have h2 : ∀ n : ℕ, 2 ^ n % 3 ≠ 0 := by
      intro n; induction n with
      | zero => norm_num
      | succ j ihj => rw [pow_succ]; omega
    have := h2 (syracuseHalvings x L)
    omega

theorem syracuseCarry_odd (x L : ℕ) (hL : 1 ≤ L) (hx : Odd x) : syracuseCarry x L % 2 = 1 := by
  induction L with
  | zero => omega
  | succ L ih =>
    cases L with
    | zero => simp [syracuseCarry, syracuseHalvings]
    | succ L' =>
      rw [syracuseCarry]
      have hge : 1 ≤ syracuseHalvings x (L' + 1) := by
        have := syracuseHalvings_ge_len x hx (L' + 1); omega
      have h2ev : 2 ^ syracuseHalvings x (L' + 1) % 2 = 0 := by
        have : 2 ∣ 2 ^ syracuseHalvings x (L' + 1) := dvd_pow_self 2 (by omega)
        omega
      have ih' := ih (by omega)
      omega

theorem syracuse_mul_le_four_pow (x : ℕ) (hx : 0 < x) (j : ℕ) :
    2 ^ syracuseHalvings x j * syracuseStep^[j] x ≤ 4 ^ j * x := by
  induction j with
  | zero => simp [syracuseHalvings]
  | succ j ih =>
    rw [syracuseHalvings, Function.iterate_succ_apply', pow_add, mul_assoc, (syracuse_spec _).1]
    have hpos : 1 ≤ syracuseStep^[j] x := by
      cases j with
      | zero => exact Nat.succ_le_of_lt hx
      | succ j' => rw [Function.iterate_succ_apply']; exact syracuseStep_pos _
    have hle : 3 * syracuseStep^[j] x + 1 ≤ 4 * syracuseStep^[j] x := by omega
    calc
      2 ^ syracuseHalvings x j * (3 * syracuseStep^[j] x + 1)
          ≤ 2 ^ syracuseHalvings x j * (4 * syracuseStep^[j] x) :=
        Nat.mul_le_mul_left _ hle
      _ = 4 * (2 ^ syracuseHalvings x j * syracuseStep^[j] x) := by ring
      _ ≤ 4 * (4 ^ j * x) := Nat.mul_le_mul_left _ ih
      _ = 4 ^ (j + 1) * x := by rw [pow_succ']; ring

theorem syracuseCarry_mul_floor_le (x M L : ℕ) (hx : 0 < x)
    (hfloor : ∀ j ≤ L, M ≤ syracuseStep^[j] x) :
    syracuseCarry x L * M ≤ (4 ^ L - 3 ^ L) * x := by
  induction L with
  | zero => simp [syracuseCarry]
  | succ L ih =>
    have ih' := ih (fun j hj => hfloor j (by omega))
    have hstep := syracuse_mul_le_four_pow x hx L
    have hM := hfloor L (by omega)
    have h2M : 2 ^ syracuseHalvings x L * M ≤ 4 ^ L * x :=
      le_trans (Nat.mul_le_mul_left _ hM) hstep
    rw [syracuseCarry, add_mul, mul_assoc]
    have h3le : 3 ^ L ≤ 4 ^ L := Nat.pow_le_pow_left (by norm_num) L
    have h3le' : 3 ^ (L + 1) ≤ 4 ^ (L + 1) := Nat.pow_le_pow_left (by norm_num) (L + 1)
    calc
      3 * (syracuseCarry x L * M) + 2 ^ syracuseHalvings x L * M
          ≤ 3 * ((4 ^ L - 3 ^ L) * x) + 4 ^ L * x := Nat.add_le_add (Nat.mul_le_mul_left 3 ih') h2M
      _ = (4 ^ (L + 1) - 3 ^ (L + 1)) * x := by
        zify [h3le, h3le']; rw [pow_succ', pow_succ']; ring

theorem syracuseCarry_backward_bound (x M L : ℕ)
    (hfloor : ∀ j ≤ L, M ≤ syracuseStep^[j] x) :
    3 * syracuseCarry x L * M ≤ L * 2 ^ syracuseHalvings x L * syracuseStep^[L] x := by
  -- Prove by induction on L: for every j ≤ L, 3^(L - j) * 2^A_j * x_j ≤ 2^A_L * x_L
  have hmono : ∀ a b : ℕ, a ≤ b →
      3 ^ (b - a) * 2 ^ syracuseHalvings x a * syracuseStep^[a] x ≤
        2 ^ syracuseHalvings x b * syracuseStep^[b] x := by
    intro a b hab
    induction b, hab using Nat.le_induction with
    | base => simp
    | succ b hab ihb =>
      rw [syracuseHalvings, Function.iterate_succ_apply', pow_add,
        mul_assoc (2 ^ syracuseHalvings x b), (syracuse_spec _).1]
      rw [show b + 1 - a = (b - a) + 1 by omega, pow_succ']
      calc
        3 * 3 ^ (b - a) * 2 ^ syracuseHalvings x a * syracuseStep^[a] x
            = 3 * (3 ^ (b - a) * 2 ^ syracuseHalvings x a * syracuseStep^[a] x) := by ring
        _ ≤ 3 * (2 ^ syracuseHalvings x b * syracuseStep^[b] x) := Nat.mul_le_mul_left 3 ihb
        _ = 2 ^ syracuseHalvings x b * (3 * syracuseStep^[b] x) := by ring
        _ ≤ 2 ^ syracuseHalvings x b * (3 * syracuseStep^[b] x + 1) :=
          Nat.mul_le_mul_left _ (by omega)
  -- Now prove 3 * C_L * M ≤ L * 2^A_L * x_L by induction on L
  induction L with
  | zero => simp [syracuseCarry]
  | succ L ih =>
    have ih' := ih (fun j hj => hfloor j (by omega))
    have hstep1 : 3 * (2 ^ syracuseHalvings x L * syracuseStep^[L] x) ≤
        2 ^ syracuseHalvings x (L + 1) * syracuseStep^[L + 1] x := by
      simpa [mul_assoc] using hmono L (L + 1) (by omega)
    have hstep2 : 3 * (2 ^ syracuseHalvings x L * M) ≤
        2 ^ syracuseHalvings x (L + 1) * syracuseStep^[L + 1] x :=
      le_trans (Nat.mul_le_mul_left 3 (Nat.mul_le_mul_left _ (hfloor L (by omega)))) hstep1
    rw [syracuseCarry]
    calc
      3 * (3 * syracuseCarry x L + 2 ^ syracuseHalvings x L) * M
          = 3 * (3 * syracuseCarry x L * M) + 3 * (2 ^ syracuseHalvings x L * M) := by ring
      _ ≤ 3 * (L * 2 ^ syracuseHalvings x L * syracuseStep^[L] x) +
            2 ^ syracuseHalvings x (L + 1) * syracuseStep^[L + 1] x :=
        Nat.add_le_add (Nat.mul_le_mul_left 3 ih') hstep2
      _ = L * (3 * (2 ^ syracuseHalvings x L * syracuseStep^[L] x)) +
            2 ^ syracuseHalvings x (L + 1) * syracuseStep^[L + 1] x := by ring
      _ ≤ L * (2 ^ syracuseHalvings x (L + 1) * syracuseStep^[L + 1] x) +
            2 ^ syracuseHalvings x (L + 1) * syracuseStep^[L + 1] x :=
        Nat.add_le_add_right (Nat.mul_le_mul_left L hstep1) _
      _ = (L + 1) * 2 ^ syracuseHalvings x (L + 1) * syracuseStep^[L + 1] x := by ring

/-- Connection between `syracuseStep` and `collatzStep`: one Syracuse step equals
`syracuseVal x + 1` ordinary `collatzStep` steps. -/
theorem collatzStep_iterate_eq_syracuseStep {x : ℕ} (hx : Odd x) :
    collatzStep^[syracuseVal x + 1] x = syracuseStep x := by
  have hodd : collatzStep x = 3 * x + 1 := by
    simp [collatzStep, Nat.not_even_iff_odd.mpr hx]
  have ⟨heq, _⟩ := syracuse_spec x
  rw [Function.iterate_succ_apply, hodd, ← heq]
  -- halving `syracuseVal x` times removes `2 ^ syracuseVal x`
  have hhalf : ∀ (a y : ℕ), collatzStep^[a] (2 ^ a * y) = y := by
    intro a
    induction a with
    | zero => intro y; simp
    | succ a iha =>
      intro y
      rw [Function.iterate_succ_apply, pow_succ', mul_assoc]
      have hev : Even (2 * (2 ^ a * y)) := ⟨2 ^ a * y, by ring⟩
      have hdiv : collatzStep (2 * (2 ^ a * y)) = 2 ^ a * y := by
        simp [collatzStep, hev]
      rw [hdiv, iha]
  exact hhalf (syracuseVal x) (syracuseStep x)

theorem collatzStep_iterate_syracuse_iter {x : ℕ} (hx : Odd x) (L : ℕ) :
    collatzStep^[syracuseHalvings x L + L] x = syracuseStep^[L] x := by
  induction L with
  | zero => simp [syracuseHalvings]
  | succ L ih =>
    rw [syracuseHalvings,
      show syracuseHalvings x L + syracuseVal (syracuseStep^[L] x) + (L + 1) =
        (syracuseVal (syracuseStep^[L] x) + 1) + (syracuseHalvings x L + L) by omega,
      Function.iterate_add_apply, ih, Function.iterate_succ_apply' syracuseStep L x]
    exact collatzStep_iterate_eq_syracuseStep (syracuseStep_iterate_odd x hx L)

end DualBaseSparseWeightRigidity
end CollatzConjecture
