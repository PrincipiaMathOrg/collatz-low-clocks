import Mathlib
import Collatz.Community.Ledger.CycleHeightFloor

/-!
# Principle P2: the exact denominator of the rational lap (height identity, arithmetic form)

Setting (n-64609ed9a0 §2): `N : Fin K → ℤ`, `2^{e_i} N_{i+1} = 3 N_i + D`, `x_i = N_i / D`.
With `G = gcd_i N_i`, `g = gcd(|D|, |G|)` (`P2gcd`) and `d_w = |D|/g` (`P2world`):
* `x_i = (N_i/g) / d_w` with `N_i/g` integral and `gcd(d_w, |G|/g) = 1`;
* (a) `d_w` is the least positive `m` with `m·x_i ∈ ℤ` for all `i`; in fact
  `m·x ∈ ℤ^K ↔ d_w ∣ m`;
* (b) the cycle relation alone gives `G ∣ D` (no condition on `D` mod 6), since
  `D = 2^{e_0} N_1 − 3 N_0`; hence `g = |G|`;
* combined with `CycleHeightFloor`: for `D` prime to 6, `sup_c cert(c) = d_w`
  unconditionally (floor for every `c`, equality for a Bézout `c`).
-/

namespace CollatzConjecture.Ceiling.CycleHeightIdentity

open Finset CollatzConjecture.Ceiling.CycleHeightFloor

/-- The rational lap `x_i = N_i / D`. -/
noncomputable def lap {K : ℕ} (D : ℤ) (N : Fin K → ℤ) (i : Fin K) : ℚ := (N i : ℚ) / D

theorem P2gcd_pos {K : ℕ} {D : ℤ} (hD : D ≠ 0) (N : Fin K → ℤ) : 0 < P2gcd D N :=
  Nat.gcd_pos_of_pos_left _ (Int.natAbs_pos.mpr hD)

theorem P2world_pos {K : ℕ} {D : ℤ} (hD : D ≠ 0) (N : Fin K → ℤ) : 0 < P2world D N :=
  Nat.div_pos (Nat.le_of_dvd (Int.natAbs_pos.mpr hD) (P2gcd_dvd_D D N)) (P2gcd_pos hD N)

/-- `gcd(d_w, |G|/g) = 1`: the reduced numerators `X = N/g` share no factor with `d_w`. -/
theorem coprime_world {K : ℕ} {D : ℤ} (hD : D ≠ 0) (N : Fin K → ℤ) :
    Nat.Coprime (P2world D N) ((univ.gcd N).natAbs / P2gcd D N) :=
  Nat.coprime_div_gcd_div_gcd (P2gcd_pos hD N)

/-- `x_i = X_i / d_w` with `X_i = N_i / g ∈ ℤ`. -/
theorem lap_eq {K : ℕ} {D : ℤ} (hD : D ≠ 0) (N : Fin K → ℤ) (i : Fin K) :
    ∃ X : ℤ, (P2gcd D N : ℤ) * X = N i ∧
      lap D N i = (X : ℚ) / (P2world D N * D.sign) := by
  obtain ⟨X, hX⟩ := P2gcd_dvd_N D N i
  refine ⟨X, hX.symm, ?_⟩
  have hg : (0 : ℚ) < P2gcd D N := by exact_mod_cast P2gcd_pos hD N
  have hw : (P2world D N : ℚ) * P2gcd D N = D.natAbs := by
    exact_mod_cast Nat.div_mul_cancel (P2gcd_dvd_D D N)
  have hDs : (D : ℚ) = (D.natAbs : ℚ) * D.sign := by
    have := Int.sign_mul_natAbs D
    have h1 : D = (D.natAbs : ℤ) * D.sign := by linarith
    have h2 := congrArg (fun z : ℤ => (z : ℚ)) h1
    simp only [Int.cast_mul, Int.cast_natCast] at h2
    exact h2
  have hs : (D.sign : ℚ) ≠ 0 := by
    intro h0
    have hDq : (D : ℚ) ≠ 0 := by exact_mod_cast hD
    rw [hDs, h0, mul_zero] at hDq
    exact hDq rfl
  have hwpos : (P2world D N : ℚ) ≠ 0 := by exact_mod_cast (P2world_pos hD N).ne'
  unfold lap
  rw [hX, hDs, ← hw]
  push_cast
  field_simp

/-- Natural-number core: with `g = gcd(a,b) > 0`, `a ∣ m·b ↔ a/g ∣ m`. -/
theorem dvd_mul_iff_div_gcd {a b m : ℕ} (ha : 0 < a) :
    a ∣ m * b ↔ a / Nat.gcd a b ∣ m := by
  have hg : 0 < Nat.gcd a b := Nat.gcd_pos_of_pos_left _ ha
  have cop := Nat.coprime_div_gcd_div_gcd (m := a) (n := b) hg
  have ea : a = a / Nat.gcd a b * Nat.gcd a b := (Nat.div_mul_cancel (Nat.gcd_dvd_left a b)).symm
  have eb : b = b / Nat.gcd a b * Nat.gcd a b := (Nat.div_mul_cancel (Nat.gcd_dvd_right a b)).symm
  constructor
  · intro h
    have h' : a / Nat.gcd a b * Nat.gcd a b ∣ m * (b / Nat.gcd a b) * Nat.gcd a b := by
      rw [← ea, mul_assoc, ← eb]; exact h
    have h'' := Nat.dvd_of_mul_dvd_mul_right hg h'
    exact cop.dvd_of_dvd_mul_right h''
  · intro h
    rw [ea]
    conv_rhs => rw [eb]
    rw [← mul_assoc]
    exact Nat.mul_dvd_mul_right (Dvd.dvd.mul_right h _) _

/-- **(a), divisibility form.** For `D ≠ 0` and any `m : ℕ`:
`m·x_i ∈ ℤ` for all `i` iff `d_w ∣ m`. -/
theorem integral_iff {K : ℕ} {D : ℤ} (hD : D ≠ 0) (N : Fin K → ℤ) (m : ℕ) :
    (∀ i, ∃ z : ℤ, (m : ℚ) * lap D N i = z) ↔ P2world D N ∣ m := by
  have hDq : (D : ℚ) ≠ 0 := by exact_mod_cast hD
  -- step 1: integrality ↔ D ∣ m N_i
  have step1 : (∀ i, ∃ z : ℤ, (m : ℚ) * lap D N i = z) ↔ ∀ i, D ∣ (m : ℤ) * N i := by
    refine forall_congr' fun i => ?_
    constructor
    · rintro ⟨z, hz⟩
      refine ⟨z, ?_⟩
      unfold lap at hz
      have : ((m : ℤ) * N i : ℚ) = (D * z : ℤ) := by
        push_cast; rw [← hz]; field_simp
      exact_mod_cast this
    · rintro ⟨z, hz⟩
      refine ⟨z, ?_⟩
      unfold lap
      have : ((m : ℚ) * N i) = D * z := by exact_mod_cast hz
      rw [mul_div_assoc', this]; field_simp
  -- step 2: ∀ i, D ∣ m N_i ↔ D ∣ m G
  have step2 : (∀ i, D ∣ (m : ℤ) * N i) ↔ D ∣ (m : ℤ) * univ.gcd N := by
    constructor
    · intro h
      have : D ∣ univ.gcd (fun i => (m : ℤ) * N i) := Finset.dvd_gcd fun i _ => h i
      rwa [Finset.gcd_mul_left, Int.normalize_natCast] at this
    · intro h i
      exact h.trans (mul_dvd_mul_left _ (Finset.gcd_dvd (mem_univ i)))
  rw [step1, step2, ← Int.natAbs_dvd_natAbs, Int.natAbs_mul, Int.natAbs_natCast]
  exact dvd_mul_iff_div_gcd (Int.natAbs_pos.mpr hD)

/-- `d_w` clears the lap. -/
theorem world_integral {K : ℕ} {D : ℤ} (hD : D ≠ 0) (N : Fin K → ℤ) :
    ∀ i, ∃ z : ℤ, (P2world D N : ℚ) * lap D N i = z :=
  (integral_iff hD N _).mpr dvd_rfl

/-- **(a)** `d_w` is the least positive `m` with `m·x ∈ ℤ^K`. -/
theorem world_least {K : ℕ} {D : ℤ} (hD : D ≠ 0) (N : Fin K → ℤ) {m : ℕ} (hm : 0 < m)
    (h : ∀ i, ∃ z : ℤ, (m : ℚ) * lap D N i = z) : P2world D N ≤ m :=
  Nat.le_of_dvd hm ((integral_iff hD N m).mp h)

theorem world_isLeast {K : ℕ} {D : ℤ} (hD : D ≠ 0) (N : Fin K → ℤ) :
    IsLeast {m : ℕ | 0 < m ∧ ∀ i, ∃ z : ℤ, (m : ℚ) * lap D N i = z} (P2world D N) :=
  ⟨⟨P2world_pos hD N, world_integral hD N⟩, fun _ hm => world_least hD N hm.1 hm.2⟩

/-- **(b) Primitivity.** From the cycle relation, `gcd_i N_i ∣ D` (any `D`, any `K ≥ 1`),
since `D = 2^{e_0} N_1 − 3 N_0`. -/
theorem gcd_dvd_D {K : ℕ} [NeZero K] {D : ℤ} (N : Fin K → ℤ) (e : Fin K → ℕ)
    (hcyc : ∀ i, 2 ^ e i * N (i + 1) = 3 * N i + D) : univ.gcd N ∣ D := by
  have h0 := hcyc 0
  have hD : D = 2 ^ e 0 * N (0 + 1) - 3 * N 0 := by linarith
  rw [hD]
  exact dvd_sub (Dvd.dvd.mul_left (Finset.gcd_dvd (mem_univ _)) _)
    (Dvd.dvd.mul_left (Finset.gcd_dvd (mem_univ _)) _)

/-- In the cycle case `g = |G|`, so `d_w = |D|/|gcd_i N_i|`. -/
theorem P2gcd_eq {K : ℕ} [NeZero K] {D : ℤ} (N : Fin K → ℤ) (e : Fin K → ℕ)
    (hcyc : ∀ i, 2 ^ e i * N (i + 1) = 3 * N i + D) :
    P2gcd D N = (univ.gcd N).natAbs :=
  Nat.gcd_eq_right (Int.natAbs_dvd_natAbs.mpr (gcd_dvd_D N e hcyc))

/-- In the cycle case the reduced numerators `X = N/G` are primitive and prime to `d_w`:
`gcd(d_w, |G|/g) = 1` with `|G|/g = 1`. -/
theorem reduced_gcd_one {K : ℕ} [NeZero K] {D : ℤ} (hD : D ≠ 0) (N : Fin K → ℤ)
    (e : Fin K → ℕ) (hcyc : ∀ i, 2 ^ e i * N (i + 1) = 3 * N i + D) :
    (univ.gcd N).natAbs / P2gcd D N = 1 := by
  rw [P2gcd_eq N e hcyc]
  have : (univ.gcd N).natAbs ≠ 0 := by
    rw [Int.natAbs_ne_zero]
    intro h0
    have := gcd_dvd_D N e hcyc
    rw [h0, zero_dvd_iff] at this
    exact hD this
  exact Nat.div_self (Nat.pos_of_ne_zero this)

/-- **Unconditional P2 height identity (sup form).** For a cycle relation with `|D|` prime
to 6: every certificate is bounded by `d_w`
(`2^a 3^b |D| ≤ d_w |c·N|` whenever `2^a, 3^b ∣ c·N ≠ 0`), and some `c` attains it
(`c·N ≠ 0`, `d_w |c·N| = |D|`). So `sup_c cert(c) = d_w`, the exact denominator of `x`. -/
theorem p2_sup_eq_world {K : ℕ} [NeZero K] {D : ℤ} (hD6 : Nat.Coprime D.natAbs 6)
    (N : Fin K → ℤ) (e : Fin K → ℕ) (hcyc : ∀ i, 2 ^ e i * N (i + 1) = 3 * N i + D) :
    (∀ (c : Fin K → ℤ) (a b : ℕ), ∑ i, c i * N i ≠ 0 → (2 : ℤ) ^ a ∣ ∑ i, c i * N i →
        (3 : ℤ) ^ b ∣ ∑ i, c i * N i →
        2 ^ a * 3 ^ b * D.natAbs ≤ P2world D N * (∑ i, c i * N i).natAbs) ∧
    (∃ c : Fin K → ℤ, ∑ i, c i * N i ≠ 0 ∧
        P2world D N * (∑ i, c i * N i).natAbs = D.natAbs) ∧
    IsLeast {m : ℕ | 0 < m ∧ ∀ i, ∃ z : ℤ, (m : ℚ) * lap D N i = z} (P2world D N) := by
  have hD : D ≠ 0 := by
    rintro rfl
    simp at hD6
  refine ⟨fun c a b hS h2 h3 => p2_floor hD6 N c hS h2 h3, ?_, world_isLeast hD N⟩
  obtain ⟨c, hc⟩ := p2_floor_sharp N (gcd_dvd_D N e hcyc)
  refine ⟨c, ?_, hc⟩
  intro h0
  rw [h0] at hc
  simp at hc
  exact hD (Int.natAbs_eq_zero.mp hc.symm)

end CollatzConjecture.Ceiling.CycleHeightIdentity

#print axioms CollatzConjecture.Ceiling.CycleHeightIdentity.world_isLeast
#print axioms CollatzConjecture.Ceiling.CycleHeightIdentity.lap_eq
#print axioms CollatzConjecture.Ceiling.CycleHeightIdentity.reduced_gcd_one
#print axioms CollatzConjecture.Ceiling.CycleHeightIdentity.p2_sup_eq_world
