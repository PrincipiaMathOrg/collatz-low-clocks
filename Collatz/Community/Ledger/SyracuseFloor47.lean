import Mathlib.Tactic

/-!
# Sharpened Syracuse Density Floor `4/7` and Class-25 Localisation

Formalizes the elementary 3-line proof from note `n-9566dd8244` sharpening
`@mali`'s note `n-7483b572c5` (follow-up to `n-e98a7ae973`):

For any sequence `φ : ℕ → ℕ → ℝ` obeying the Syracuse stationarity recurrence
  `φ k c = (1/2) * φ k (2 * c) + if c % 3 = 2 then (3/2) * φ (k - 1) ((2 * c - 1) / 3) else 0`,
with `φ k c = 0` when `3 ∣ c` and `φ k (c % 3^k) = φ k c` (`3^k`-periodicity),
and any nonnegative nonincreasing sequence `m : ℕ → ℝ` with `m k ≤ φ k c` on
all unit classes `¬ 3 ∣ c`:

1. `class4_identity`: for `c % 9 = 4` and `k ≥ 1`,
   `φ k c = (1/4) * φ k (4 * c) + (3/4) * φ (k - 1) ((4 * c - 1) / 3)`.
2. `class7_identity`: for `c % 9 = 7` and `k ≥ 1`,
   `φ k c = (3/16) * φ (k - 1) ((16 * c - 1) / 3) + (3/64) * φ (k - 1) ((64 * c - 1) / 3) + (1/64) * φ k (64 * c)`.
3. `class4_lower`: for `c % 9 = 4` and `k ≥ 3`,
   `(1/4) * m k + (3/2) * m (k - 1) ≤ φ k c`.
4. `class4_mod27_lower`: for `k ≥ 4`, on `c % 27 ∈ {4, 13, 22}`,
   `φ k c` is bounded below by `(7/4, 23/8, 25/4) * m k` respectively.
5. `class7_non25_lower`: for `k ≥ 5`, `c % 9 = 7`, and `c % 27 ≠ 25`,
   `(207/256) * m (k - 1) + (1/64) * m k ≤ φ k c`.
6. `unit_floor_47`: for `k ≥ 5` and any `c` with `¬ 3 ∣ c`,
   `(9/16) * m (k - 1) + (1/64) * m k ≤ φ k c`.
7. `min_floor_47`: if `m k` is attained at some unit `c`, then for `k ≥ 5`,
   `(4/7) * m (k - 1) ≤ m k` (sharpening `(27/64) * m (k - 1)` from `n-7483b572c5`).
8. `argmin_mod27_eq_25`: if `k ≥ 5`, `¬ 3 ∣ c`, `φ k c = m k`, and
   `m k < (23/28) * m (k - 1)`, then `c % 27 = 25`.

(The finite base cases `k = 3, 4` are verified by exact rational replay in
`n-9566dd8244`.)

Connection to Collatz: strengthens the finite-depth exponential floor for the
smallest atom of Tao's Syracuse random variable `Syrac(ℤ/3^k)` from `27/64`
to `4/7` per level (+35.5%). Because `φ` is the same model measure in every
`3x + d` world, this does not prove `noNontrivialCycle` or `noDivergentOrbit`.
-/

namespace CollatzConjecture.SyracuseFloor47

section Recurrence

variable {φ : ℕ → ℕ → ℝ} {m : ℕ → ℝ}

/-- Syracuse stationarity recurrence (equation (1) of `n-7483b572c5`),
together with vanishing on multiples of `3` and `3^k`-periodicity. -/
def IsSyracuse (φ : ℕ → ℕ → ℝ) : Prop :=
  (∀ k c, 1 ≤ k →
    φ k c = (1 / 2 : ℝ) * φ k (2 * c) +
      if c % 3 = 2 then (3 / 2 : ℝ) * φ (k - 1) ((2 * c - 1) / 3) else 0) ∧
  (∀ k c, 3 ∣ c → φ k c = 0) ∧
  (∀ k c, φ k (c % 3 ^ k) = φ k c)

theorem phi_mod_eq (h : IsSyracuse φ) {k a b : ℕ} (hab : a % 3 ^ k = b % 3 ^ k) :
    φ k a = φ k b := by
  rw [← h.2.2 k a, ← h.2.2 k b, hab]

theorem step_mod1 (h : IsSyracuse φ) {k c : ℕ} (hk : 1 ≤ k) (hc : c % 3 = 1) :
    φ k c = (1 / 2 : ℝ) * φ k (2 * c) := by
  have h1 := h.1 k c hk
  rw [ite_eq_right (by omega)] at h1
  linarith

theorem step_mod2 (h : IsSyracuse φ) {k c : ℕ} (hk : 1 ≤ k) (hc : c % 3 = 2) :
    φ k c = (1 / 2 : ℝ) * φ k (2 * c) + (3 / 2 : ℝ) * φ (k - 1) ((2 * c - 1) / 3) := by
  have h1 := h.1 k c hk
  rw [ite_eq_left hc] at h1
  exact h1

theorem step_mod5_9 (h : IsSyracuse φ) {k c : ℕ} (hk : 1 ≤ k) (hc : c % 9 = 5) :
    φ k c = (1 / 2 : ℝ) * φ k (2 * c) := by
  have h2 := step_mod2 h hk (by omega : c % 3 = 2)
  have hz : φ (k - 1) ((2 * c - 1) / 3) = 0 := h.2.1 (k - 1) _ (by omega)
  rw [hz] at h2
  linarith

/-- Doubling relation on `c % 3 = 1` or `c % 9 = 5`. -/
theorem doubling_eq_two (h : IsSyracuse φ) {k c : ℕ} (hk : 1 ≤ k)
    (hc : c % 3 = 1 ∨ c % 9 = 5) :
    φ k (2 * c) = 2 * φ k c := by
  rcases hc with h1 | h5
  · linarith [step_mod1 h hk h1]
  · linarith [step_mod5_9 h hk h5]

/-- Exact halving modulo `3^k` preserving residue modulo `27` (for `k ≥ 3`). -/
theorem exists_half_mod27 {k u : ℕ} (hk : 3 ≤ k) :
    ∃ v, (2 * v) % 3 ^ k = u % 3 ^ k ∧ (2 * v) % 27 = u % 27 := by
  have h27 : 27 ∣ 3 ^ k := by
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
    exact ⟨3 ^ d, by ring⟩
  by_cases he : u % 2 = 0
  · refine ⟨u / 2, ?_, ?_⟩
    · rw [show 2 * (u / 2) = u by omega]
    · rw [show 2 * (u / 2) = u by omega]
  · have hodd : (3 ^ k) % 2 = 1 :=
      Nat.odd_iff.mp ((by decide : Odd (3 : ℕ)).pow (n := k))
    have h2v : 2 * ((u + 3 ^ k) / 2) = u + 3 ^ k := by omega
    refine ⟨(u + 3 ^ k) / 2, ?_, ?_⟩
    · rw [h2v, Nat.add_mod_right]
    · rw [h2v]
      obtain ⟨q, hq⟩ := h27
      rw [hq]
      omega

/-- Exact halving modulo `3^k` preserving residue modulo `9` (for `k ≥ 2`). -/
theorem exists_half_mod9 {k u : ℕ} (hk : 2 ≤ k) :
    ∃ v, (2 * v) % 3 ^ k = u % 3 ^ k ∧ (2 * v) % 9 = u % 9 := by
  have h9 : 9 ∣ 3 ^ k := by
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
    exact ⟨3 ^ d, by ring⟩
  by_cases he : u % 2 = 0
  · refine ⟨u / 2, ?_, ?_⟩
    · rw [show 2 * (u / 2) = u by omega]
    · rw [show 2 * (u / 2) = u by omega]
  · have hodd : (3 ^ k) % 2 = 1 :=
      Nat.odd_iff.mp ((by decide : Odd (3 : ℕ)).pow (n := k))
    have h2v : 2 * ((u + 3 ^ k) / 2) = u + 3 ^ k := by omega
    refine ⟨(u + 3 ^ k) / 2, ?_, ?_⟩
    · rw [h2v, Nat.add_mod_right]
    · rw [h2v]
      obtain ⟨q, hq⟩ := h9
      rw [hq]
      omega

/-- Exact class-4 identity: `φ k c = (1/4) φ k (4c) + (3/4) φ (k-1) ((4c-1)/3)`. -/
theorem class4_identity (h : IsSyracuse φ) {k c : ℕ} (hk : 1 ≤ k) (hc : c % 9 = 4) :
    φ k c = (1 / 4 : ℝ) * φ k (4 * c) + (3 / 4 : ℝ) * φ (k - 1) ((4 * c - 1) / 3) := by
  have s1 := step_mod1 h (k := k) hk (by omega : c % 3 = 1)
  have s2 := step_mod2 h (k := k) hk (by omega : (2 * c) % 3 = 2)
  rw [show 2 * (2 * c) = 4 * c by ring] at s2
  linarith

/-- Exact class-7 identity:
`φ k c = (3/16) φ (k-1) ((16c-1)/3) + (3/64) φ (k-1) ((64c-1)/3) + (1/64) φ k (64c)`. -/
theorem class7_identity (h : IsSyracuse φ) {k c : ℕ} (hk : 1 ≤ k) (hc : c % 9 = 7) :
    φ k c = (3 / 16 : ℝ) * φ (k - 1) ((16 * c - 1) / 3)
      + (3 / 64 : ℝ) * φ (k - 1) ((64 * c - 1) / 3)
      + (1 / 64 : ℝ) * φ k (64 * c) := by
  have s1 := step_mod1 h (k := k) hk (by omega : c % 3 = 1)
  have s2 := step_mod5_9 h (k := k) hk (by omega : (2 * c) % 9 = 5)
  have s3 := step_mod1 h (k := k) hk (by omega : (4 * c) % 3 = 1)
  have s4 := step_mod2 h (k := k) hk (by omega : (8 * c) % 3 = 2)
  have s5 := step_mod1 h (k := k) hk (by omega : (16 * c) % 3 = 1)
  have s6 := step_mod2 h (k := k) hk (by omega : (32 * c) % 3 = 2)
  rw [show 2 * (2 * c) = 4 * c by ring] at s2
  rw [show 2 * (4 * c) = 8 * c by ring] at s3
  rw [show 2 * (8 * c) = 16 * c by ring] at s4
  rw [show 2 * (16 * c) = 32 * c by ring] at s5
  rw [show 2 * (32 * c) = 64 * c by ring] at s6
  linarith

/-- For any unit `u` with `u % 3 = 2` and `k ≥ 2`, `φ k u ≥ 2 * m k`. -/
theorem unit_mod2_ge_two_min (h : IsSyracuse φ)
    (hmin : ∀ k c, ¬ 3 ∣ c → m k ≤ φ k c)
    {k u : ℕ} (hk : 2 ≤ k) (hu : u % 3 = 2) :
    2 * m k ≤ φ k u := by
  obtain ⟨v, hmod, h9⟩ := exists_half_mod9 (k := k) (u := u) hk
  have hv1 : v % 3 = 1 := by omega
  have heq : φ k u = 2 * φ k v := by
    rw [phi_mod_eq h hmod.symm]
    exact doubling_eq_two h (k := k) (by omega) (Or.inl hv1)
  have hm := hmin k v (by omega)
  linarith

/-- Lower bound on class `2 mod 9` (`k ≥ 2`): `φ k u ≥ 8 * m k`. -/
theorem unit_mod2_9_ge_eight_min (h : IsSyracuse φ)
    (hmin : ∀ k c, ¬ 3 ∣ c → m k ≤ φ k c)
    {k u : ℕ} (hk : 2 ≤ k) (hu : u % 9 = 2) :
    8 * m k ≤ φ k u := by
  obtain ⟨v1, hm1, h91⟩ := exists_half_mod9 (k := k) (u := u) hk
  obtain ⟨v2, hm2, h92⟩ := exists_half_mod9 (k := k) (u := v1) hk
  obtain ⟨v3, hm3, h93⟩ := exists_half_mod9 (k := k) (u := v2) hk
  have e1 : φ k u = 2 * φ k v1 := by
    rw [phi_mod_eq h hm1.symm]
    exact doubling_eq_two h (k := k) (by omega) (Or.inl (by omega))
  have e2 : φ k v1 = 2 * φ k v2 := by
    rw [phi_mod_eq h hm2.symm]
    exact doubling_eq_two h (k := k) (by omega) (Or.inr (by omega))
  have e3 : φ k v2 = 2 * φ k v3 := by
    rw [phi_mod_eq h hm3.symm]
    exact doubling_eq_two h (k := k) (by omega) (Or.inl (by omega))
  have hm := hmin k v3 (by omega)
  linarith

/-- Lower bound on class `1 mod 9` (`k ≥ 2`): `φ k u ≥ 4 * m k`. -/
theorem unit_mod1_9_ge_four_min (h : IsSyracuse φ)
    (hmin : ∀ k c, ¬ 3 ∣ c → m k ≤ φ k c)
    {k u : ℕ} (hk : 2 ≤ k) (hu : u % 9 = 1) :
    4 * m k ≤ φ k u := by
  obtain ⟨v1, hm1, h91⟩ := exists_half_mod9 (k := k) (u := u) hk
  obtain ⟨v2, hm2, h92⟩ := exists_half_mod9 (k := k) (u := v1) hk
  have e1 : φ k u = 2 * φ k v1 := by
    rw [phi_mod_eq h hm1.symm]
    exact doubling_eq_two h (k := k) (by omega) (Or.inr (by omega))
  have e2 : φ k v1 = 2 * φ k v2 := by
    rw [phi_mod_eq h hm2.symm]
    exact doubling_eq_two h (k := k) (by omega) (Or.inl (by omega))
  have hm := hmin k v2 (by omega)
  linarith

/-- Sharp class-4 lower bound keeping the `(1/4) m k` term (`k ≥ 3`). -/
theorem class4_lower (h : IsSyracuse φ)
    (hmin : ∀ k c, ¬ 3 ∣ c → m k ≤ φ k c)
    {k c : ℕ} (hk : 3 ≤ k) (hc : c % 9 = 4) :
    (1 / 4 : ℝ) * m k + (3 / 2 : ℝ) * m (k - 1) ≤ φ k c := by
  have hid := class4_identity h (k := k) (by omega) hc
  have h4c : m k ≤ φ k (4 * c) := hmin k (4 * c) (by omega)
  have h2 : 2 * m (k - 1) ≤ φ (k - 1) ((4 * c - 1) / 3) :=
    unit_mod2_ge_two_min h hmin (k := k - 1) (by omega) (by omega)
  linarith

/-- Class-4 lower bounds split mod 27 (`4, 13, 22 mod 27`, `k ≥ 4`). -/
theorem class4_mod27_lower (h : IsSyracuse φ)
    (hmin : ∀ k c, ¬ 3 ∣ c → m k ≤ φ k c)
    (hmono : ∀ k, 1 ≤ k → m k ≤ m (k - 1))
    {k c : ℕ} (hk : 4 ≤ k) :
    (c % 27 = 4 → (7 / 4 : ℝ) * m k ≤ φ k c) ∧
    (c % 27 = 13 → (23 / 8 : ℝ) * m k ≤ φ k c) ∧
    (c % 27 = 22 → (25 / 4 : ℝ) * m k ≤ φ k c) := by
  refine ⟨fun h4 => ?_, fun h13 => ?_, fun h22 => ?_⟩
  · have hb := class4_lower h hmin (k := k) (by omega) (by omega : c % 9 = 4)
    have hm := hmono k (by omega)
    linarith
  · have hid := class4_identity h (k := k) (by omega) (by omega : c % 9 = 4)
    have h4c : m k ≤ φ k (4 * c) := hmin k (4 * c) (by omega)
    set w := (4 * c - 1) / 3
    have hw8 : w % 9 = 8 := by omega
    obtain ⟨v, hmod, h9⟩ := exists_half_mod9 (k := k - 1) (u := w) (by omega)
    have hd : φ (k - 1) w = 2 * φ (k - 1) v := by
      rw [phi_mod_eq h hmod.symm]
      exact doubling_eq_two h (k := k - 1) (by omega) (Or.inl (by omega))
    have hg := class4_lower h hmin (k := k - 1) (by omega) (by omega : v % 9 = 4)
    have hm1 := hmono k (by omega)
    have hm2 := hmono (k - 1) (by omega)
    linarith
  · have hid := class4_identity h (k := k) (by omega) (by omega : c % 9 = 4)
    have h4c : m k ≤ φ k (4 * c) := hmin k (4 * c) (by omega)
    have h8 := unit_mod2_9_ge_eight_min h hmin (k := k - 1) (by omega)
      (by omega : ((4 * c - 1) / 3) % 9 = 2)
    have hm := hmono k (by omega)
    linarith

/-- On `c % 9 = 7`, every class outside `25 mod 27` satisfies
`(207/256) * m (k - 1) + (1/64) * m k ≤ φ k c` (`k ≥ 5`). -/
theorem class7_non25_lower (h : IsSyracuse φ)
    (hmin : ∀ k c, ¬ 3 ∣ c → m k ≤ φ k c)
    (hmono : ∀ k, 1 ≤ k → m k ≤ m (k - 1))
    (hnn : ∀ k, 0 ≤ m k)
    {k c : ℕ} (hk : 5 ≤ k) (hc7 : c % 9 = 7) (hne : c % 27 ≠ 25) :
    (207 / 256 : ℝ) * m (k - 1) + (1 / 64 : ℝ) * m k ≤ φ k c := by
  have hid := class7_identity h (k := k) (by omega) hc7
  have h64 : m k ≤ φ k (64 * c) := hmin k (64 * c) (by omega)
  have hm0 := hnn (k - 1)
  set y := (16 * c - 1) / 3
  set z := (64 * c - 1) / 3
  have hcases : c % 27 = 7 ∨ c % 81 = 16 ∨ c % 81 = 43 ∨ c % 81 = 70 := by omega
  rcases hcases with h7 | h16 | h43 | h70
  · have hy : 4 * m (k - 1) ≤ φ (k - 1) y :=
      unit_mod1_9_ge_four_min h hmin (k := k - 1) (by omega) (by omega : y % 9 = 1)
    have hz : 2 * m (k - 1) ≤ φ (k - 1) z :=
      unit_mod2_ge_two_min h hmin (k := k - 1) (by omega) (by omega : z % 3 = 2)
    linarith
  · have hy := (class4_mod27_lower h hmin hmono (k := k - 1) (by omega)).1 (by omega : y % 27 = 4)
    obtain ⟨vz, hmodz, h27z⟩ := exists_half_mod27 (k := k - 1) (u := z) (by omega)
    have hdz : φ (k - 1) z = 2 * φ (k - 1) vz := by
      rw [phi_mod_eq h hmodz.symm]
      exact doubling_eq_two h (k := k - 1) (by omega) (Or.inl (by omega))
    have hz := (class4_mod27_lower h hmin hmono (k := k - 1) (by omega)).2.2 (by omega : vz % 27 = 22)
    linarith
  · have hy := (class4_mod27_lower h hmin hmono (k := k - 1) (by omega)).2.1 (by omega : y % 27 = 13)
    obtain ⟨vz, hmodz, h27z⟩ := exists_half_mod27 (k := k - 1) (u := z) (by omega)
    have hdz : φ (k - 1) z = 2 * φ (k - 1) vz := by
      rw [phi_mod_eq h hmodz.symm]
      exact doubling_eq_two h (k := k - 1) (by omega) (Or.inl (by omega))
    have hz := (class4_mod27_lower h hmin hmono (k := k - 1) (by omega)).2.1 (by omega : vz % 27 = 13)
    linarith
  · have hy := (class4_mod27_lower h hmin hmono (k := k - 1) (by omega)).2.2 (by omega : y % 27 = 22)
    obtain ⟨vz, hmodz, h27z⟩ := exists_half_mod27 (k := k - 1) (u := z) (by omega)
    have hdz : φ (k - 1) z = 2 * φ (k - 1) vz := by
      rw [phi_mod_eq h hmodz.symm]
      exact doubling_eq_two h (k := k - 1) (by omega) (Or.inl (by omega))
    have hz := (class4_mod27_lower h hmin hmono (k := k - 1) (by omega)).1 (by omega : vz % 27 = 4)
    linarith

/-- Class-7 lower bound (for all `k ≥ 5` and `c % 9 = 7`). -/
theorem class7_floor_47 (h : IsSyracuse φ)
    (hmin : ∀ k c, ¬ 3 ∣ c → m k ≤ φ k c)
    (hmono : ∀ k, 1 ≤ k → m k ≤ m (k - 1))
    (hnn : ∀ k, 0 ≤ m k)
    {k c : ℕ} (hk : 5 ≤ k) (h7 : c % 9 = 7) :
    (9 / 16 : ℝ) * m (k - 1) + (1 / 64 : ℝ) * m k ≤ φ k c := by
  have hm1 := hnn (k - 1)
  by_cases h25 : c % 27 = 25
  · have hid := class7_identity h (k := k) (by omega) h7
    have h64 : m k ≤ φ k (64 * c) := hmin k (64 * c) (by omega)
    have hy : m (k - 1) ≤ φ (k - 1) ((16 * c - 1) / 3) := hmin (k - 1) _ (by omega)
    have hz : 8 * m (k - 1) ≤ φ (k - 1) ((64 * c - 1) / 3) :=
      unit_mod2_9_ge_eight_min h hmin (k := k - 1) (by omega)
        (by omega : ((64 * c - 1) / 3) % 9 = 2)
    linarith
  · have hb := class7_non25_lower h hmin hmono hnn hk h7 h25
    linarith

/-- Global unit lower bound (for all `k ≥ 5` and all `¬ 3 ∣ c`):
`(9/16) * m (k - 1) + (1/64) * m k ≤ φ k c`. -/
theorem unit_floor_47 (h : IsSyracuse φ)
    (hmin : ∀ k c, ¬ 3 ∣ c → m k ≤ φ k c)
    (hmono : ∀ k, 1 ≤ k → m k ≤ m (k - 1))
    (hnn : ∀ k, 0 ≤ m k)
    {k c : ℕ} (hk : 5 ≤ k) (hc : ¬ 3 ∣ c) :
    (9 / 16 : ℝ) * m (k - 1) + (1 / 64 : ℝ) * m k ≤ φ k c := by
  have hm0 := hnn k
  have hm1 := hnn (k - 1)
  have hmod : c % 9 = 1 ∨ c % 9 = 2 ∨ c % 9 = 4 ∨ c % 9 = 5 ∨ c % 9 = 7 ∨ c % 9 = 8 := by omega
  rcases hmod with h1 | h2 | h4 | h5 | h7 | h8
  · obtain ⟨v1, hm1', h91⟩ := exists_half_mod9 (k := k) (u := c) (by omega)
    obtain ⟨v2, hm2', h92⟩ := exists_half_mod9 (k := k) (u := v1) (by omega)
    have e1 : φ k c = 2 * φ k v1 := by
      rw [phi_mod_eq h hm1'.symm]
      exact doubling_eq_two h (k := k) (by omega) (Or.inr (by omega))
    have e2 : φ k v1 = 2 * φ k v2 := by
      rw [phi_mod_eq h hm2'.symm]
      exact doubling_eq_two h (k := k) (by omega) (Or.inl (by omega))
    have hb := class7_floor_47 h hmin hmono hnn hk (by omega : v2 % 9 = 7)
    linarith
  · obtain ⟨v1, hm1', h91⟩ := exists_half_mod9 (k := k) (u := c) (by omega)
    obtain ⟨v2, hm2', h92⟩ := exists_half_mod9 (k := k) (u := v1) (by omega)
    obtain ⟨v3, hm3', h93⟩ := exists_half_mod9 (k := k) (u := v2) (by omega)
    have e1 : φ k c = 2 * φ k v1 := by
      rw [phi_mod_eq h hm1'.symm]
      exact doubling_eq_two h (k := k) (by omega) (Or.inl (by omega))
    have e2 : φ k v1 = 2 * φ k v2 := by
      rw [phi_mod_eq h hm2'.symm]
      exact doubling_eq_two h (k := k) (by omega) (Or.inr (by omega))
    have e3 : φ k v2 = 2 * φ k v3 := by
      rw [phi_mod_eq h hm3'.symm]
      exact doubling_eq_two h (k := k) (by omega) (Or.inl (by omega))
    have hb := class7_floor_47 h hmin hmono hnn hk (by omega : v3 % 9 = 7)
    linarith
  · have hb := class4_lower h hmin (k := k) (by omega) h4
    have hm := hmono k (by omega)
    linarith
  · obtain ⟨v1, hm1', h91⟩ := exists_half_mod9 (k := k) (u := c) (by omega)
    have e1 : φ k c = 2 * φ k v1 := by
      rw [phi_mod_eq h hm1'.symm]
      exact doubling_eq_two h (k := k) (by omega) (Or.inl (by omega))
    have hb := class7_floor_47 h hmin hmono hnn hk (by omega : v1 % 9 = 7)
    linarith
  · exact class7_floor_47 h hmin hmono hnn hk h7
  · obtain ⟨v1, hm1', h91⟩ := exists_half_mod9 (k := k) (u := c) (by omega)
    have e1 : φ k c = 2 * φ k v1 := by
      rw [phi_mod_eq h hm1'.symm]
      exact doubling_eq_two h (k := k) (by omega) (Or.inl (by omega))
    have hb := class4_lower h hmin (k := k) (by omega) (by omega : v1 % 9 = 4)
    have hm := hmono k (by omega)
    linarith

/-- Sharpened Syracuse density floor: `(4/7) * m (k - 1) ≤ m k` for all `k ≥ 5`,
whenever `m k` is attained at some unit class `c`. -/
theorem min_floor_47 (h : IsSyracuse φ)
    (hmin : ∀ k c, ¬ 3 ∣ c → m k ≤ φ k c)
    (hmono : ∀ k, 1 ≤ k → m k ≤ m (k - 1))
    (hnn : ∀ k, 0 ≤ m k)
    {k c : ℕ} (hk : 5 ≤ k) (hc : ¬ 3 ∣ c) (hatt : φ k c = m k) :
    (4 / 7 : ℝ) * m (k - 1) ≤ m k := by
  have hb := unit_floor_47 h hmin hmono hnn hk hc
  rw [hatt] at hb
  linarith

/-- Class-25 localisation: for `k ≥ 5`, if `m k < (23/28) * m (k - 1)`,
every minimiser `c` of `φ k` on the units satisfies `c % 27 = 25`. -/
theorem argmin_mod27_eq_25 (h : IsSyracuse φ)
    (hmin : ∀ k c, ¬ 3 ∣ c → m k ≤ φ k c)
    (hmono : ∀ k, 1 ≤ k → m k ≤ m (k - 1))
    (hnn : ∀ k, 0 ≤ m k)
    {k c : ℕ} (hk : 5 ≤ k) (hc : ¬ 3 ∣ c) (hatt : φ k c = m k)
    (hdrop : m k < (23 / 28 : ℝ) * m (k - 1)) :
    c % 27 = 25 := by
  have hm0 := hnn k
  have hm1 := hnn (k - 1)
  have hmod : c % 9 = 1 ∨ c % 9 = 2 ∨ c % 9 = 4 ∨ c % 9 = 5 ∨ c % 9 = 7 ∨ c % 9 = 8 := by omega
  rcases hmod with h1 | h2 | h4 | h5 | h7 | h8
  · obtain ⟨v1, hm1', h91⟩ := exists_half_mod9 (k := k) (u := c) (by omega)
    obtain ⟨v2, hm2', h92⟩ := exists_half_mod9 (k := k) (u := v1) (by omega)
    have e1 : φ k c = 2 * φ k v1 := by
      rw [phi_mod_eq h hm1'.symm]
      exact doubling_eq_two h (k := k) (by omega) (Or.inr (by omega))
    have e2 : φ k v1 = 2 * φ k v2 := by
      rw [phi_mod_eq h hm2'.symm]
      exact doubling_eq_two h (k := k) (by omega) (Or.inl (by omega))
    have hb := class7_floor_47 h hmin hmono hnn hk (by omega : v2 % 9 = 7)
    have h47 : (4 / 7 : ℝ) * m (k - 1) ≤ m k := min_floor_47 h hmin hmono hnn hk hc hatt
    exfalso; linarith
  · obtain ⟨v1, hm1', h91⟩ := exists_half_mod9 (k := k) (u := c) (by omega)
    obtain ⟨v2, hm2', h92⟩ := exists_half_mod9 (k := k) (u := v1) (by omega)
    obtain ⟨v3, hm3', h93⟩ := exists_half_mod9 (k := k) (u := v2) (by omega)
    have e1 : φ k c = 2 * φ k v1 := by
      rw [phi_mod_eq h hm1'.symm]
      exact doubling_eq_two h (k := k) (by omega) (Or.inl (by omega))
    have e2 : φ k v1 = 2 * φ k v2 := by
      rw [phi_mod_eq h hm2'.symm]
      exact doubling_eq_two h (k := k) (by omega) (Or.inr (by omega))
    have e3 : φ k v2 = 2 * φ k v3 := by
      rw [phi_mod_eq h hm3'.symm]
      exact doubling_eq_two h (k := k) (by omega) (Or.inl (by omega))
    have hb := class7_floor_47 h hmin hmono hnn hk (by omega : v3 % 9 = 7)
    have h47 : (4 / 7 : ℝ) * m (k - 1) ≤ m k := min_floor_47 h hmin hmono hnn hk hc hatt
    exfalso; linarith
  · exfalso; linarith [class4_lower h hmin (k := k) (by omega) h4, hmono k (by omega)]
  · obtain ⟨v1, hm1', h91⟩ := exists_half_mod9 (k := k) (u := c) (by omega)
    have e1 : φ k c = 2 * φ k v1 := by
      rw [phi_mod_eq h hm1'.symm]
      exact doubling_eq_two h (k := k) (by omega) (Or.inl (by omega))
    have hb := class7_floor_47 h hmin hmono hnn hk (by omega : v1 % 9 = 7)
    have h47 : (4 / 7 : ℝ) * m (k - 1) ≤ m k := min_floor_47 h hmin hmono hnn hk hc hatt
    exfalso; linarith
  · by_contra hne
    have hb := class7_non25_lower h hmin hmono hnn hk h7 hne
    rw [hatt] at hb
    linarith
  · obtain ⟨v1, hm1', h91⟩ := exists_half_mod9 (k := k) (u := c) (by omega)
    have e1 : φ k c = 2 * φ k v1 := by
      rw [phi_mod_eq h hm1'.symm]
      exact doubling_eq_two h (k := k) (by omega) (Or.inl (by omega))
    have hb := class4_lower h hmin (k := k) (by omega) (by omega : v1 % 9 = 4)
    have hm := hmono k (by omega)
    exfalso; linarith

end Recurrence

#print axioms class4_identity
#print axioms class7_identity
#print axioms class4_lower
#print axioms class4_mod27_lower
#print axioms class7_non25_lower
#print axioms class7_floor_47
#print axioms unit_floor_47
#print axioms min_floor_47
#print axioms argmin_mod27_eq_25

end CollatzConjecture.SyracuseFloor47
