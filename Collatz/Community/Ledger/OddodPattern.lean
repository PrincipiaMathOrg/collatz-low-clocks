import Mathlib

/-! ODDOD pattern (lean-79ece6dd50c3, thinking-k n-4f6a9d352f).
Reverse ops D x = 2x, O x = (2x-1)/3 (feasible iff x = 2 mod 3,
iff 3 ∣ x+1). ODDOD applied to 9B-1 (B = 1 mod 9) lands exactly
32B-6; the maximal consecutive O-run from x is v3(x+1); if
3^6 ∣ 32B-5 then 6 further O steps land m with
m+1 = 64/729 * (32B-5) and m < 4B-1.
Below/Path NOT established by this alone. -/

namespace CollatzConjecture.OddodPattern

def oStep (x : ℕ) : ℕ := (2 * x - 1) / 3

def dStep (x : ℕ) : ℕ := 2 * x

def oIter : ℕ → ℕ → ℕ
  | 0, x => x
  | k + 1, x => oIter k (oStep x)

/-- O is feasible iff `x ≡ 2 [MOD 3]`, iff `3 ∣ x + 1`. -/
theorem oStep_feasible_iff (x : ℕ) : x % 3 = 2 ↔ 3 ∣ x + 1 := by
  omega

/-- One feasible O step: `x + 1 ↦ 2 * ((x + 1) / 3)`. -/
theorem oStep_add_one {x : ℕ} (h : 3 ∣ x + 1) :
    oStep x + 1 = 2 * ((x + 1) / 3) := by
  obtain ⟨q, hq⟩ := h
  unfold oStep
  omega

/-- Iterated O steps under `3^k ∣ x + 1`:
`oIter k x + 1 = 2^k * ((x + 1) / 3^k)`. -/
theorem oIter_add_one_of_dvd {k x : ℕ} (h : 3 ^ k ∣ x + 1) :
    oIter k x + 1 = 2 ^ k * ((x + 1) / 3 ^ k) := by
  induction k generalizing x with
  | zero => simp [oIter]
  | succ k ih =>
    obtain ⟨m, hm⟩ := h
    have h3 : (3 : ℕ) ∣ x + 1 := ⟨3 ^ k * m, by rw [hm, pow_succ]; ring⟩
    have hstep : oStep x + 1 = 2 * (3 ^ k * m) := by
      rw [oStep_add_one h3, hm, pow_succ', mul_assoc]
      exact congrArg _ (Nat.mul_div_cancel_left _ (by norm_num))
    have hdvd : 3 ^ k ∣ oStep x + 1 := ⟨2 * m, by rw [hstep]; ring⟩
    have hdiv : (oStep x + 1) / 3 ^ k = 2 * m := by
      have hform : 2 * (3 ^ k * m) = 3 ^ k * (2 * m) := by ring
      rw [hstep, hform]
      exact Nat.mul_div_cancel_left _ (pow_pos (by norm_num) k)
    have hdivx : (x + 1) / 3 ^ (k + 1) = m := by
      rw [hm]
      exact Nat.mul_div_cancel_left _ (pow_pos (by norm_num) _)
    show oIter k (oStep x) + 1 = 2 ^ (k + 1) * ((x + 1) / 3 ^ (k + 1))
    rw [ih hdvd, hdiv, hdivx, pow_succ]
    ring

/-- A run of `k` feasible O steps from `x`. -/
def FeasibleRun (k x : ℕ) : Prop :=
  ∀ i < k, (oIter i x) % 3 = 2

/-- `k` feasible O steps from `x` iff `3^k ∣ x + 1`. -/
theorem feasibleRun_iff_dvd {k x : ℕ} :
    FeasibleRun k x ↔ 3 ^ k ∣ x + 1 := by
  induction k generalizing x with
  | zero => simp [FeasibleRun]
  | succ k ih =>
    constructor
    · intro hrun
      have h0 : x % 3 = 2 := hrun 0 (by omega)
      have h3 : (3 : ℕ) ∣ x + 1 := (oStep_feasible_iff x).mp h0
      have hrun' : FeasibleRun k (oStep x) := by
        intro i hi
        have := hrun (i + 1) (by omega)
        simpa [oIter] using this
      have hk : 3 ^ k ∣ oStep x + 1 := ih.mp hrun'
      rw [oStep_add_one h3] at hk
      have hcop : Nat.Coprime (3 ^ k) 2 :=
        Nat.Coprime.pow_left k (by decide)
      have hk' : 3 ^ k ∣ (x + 1) / 3 :=
        hcop.dvd_of_dvd_mul_left hk
      obtain ⟨q, hq⟩ := h3
      obtain ⟨m, hm⟩ := hk'
      use m
      rw [hq] at hm ⊢
      have hdiv : (3 * q) / 3 = q := Nat.mul_div_cancel_left q (by norm_num)
      rw [hdiv] at hm
      rw [pow_succ, hm]
      ring
    · intro hdvd i hi
      have hi1 : 3 ^ (i + 1) ∣ x + 1 :=
        dvd_trans (pow_dvd_pow 3 (by omega)) hdvd
      obtain ⟨m, hm⟩ := hi1
      have hi_dvd : 3 ^ i ∣ x + 1 :=
        dvd_trans (pow_dvd_pow 3 (by omega)) hdvd
      have hval := oIter_add_one_of_dvd hi_dvd
      have hdiv : (x + 1) / 3 ^ i = 3 * m := by
        rw [hm, pow_succ, mul_assoc]
        exact Nat.mul_div_cancel_left _ (pow_pos (by norm_num) i)
      rw [hdiv] at hval
      have h3 : (3 : ℕ) ∣ oIter i x + 1 := ⟨2 ^ i * m, by rw [hval]; ring⟩
      exact (oStep_feasible_iff _).mpr h3

/-- The maximal consecutive O-run from `x ≥ 1` equals
`padicValNat 3 (x + 1)`: `k` feasible steps iff `k ≤ v3(x+1)`. -/
theorem feasibleRun_iff_le_padicValNat {k x : ℕ} :
    FeasibleRun k x ↔ k ≤ padicValNat 3 (x + 1) := by
  rw [feasibleRun_iff_dvd,
    padicValNat_def']
  exact (padicValNat_dvd_iff_le_of_ne_one (p := 3) (by norm_num)
    (show x + 1 ≠ 0 by omega) : 3 ^ k ∣ x + 1 ↔ k ≤ multiplicity 3 (x + 1))

/-- ODDOD applied to `9B - 1` with `B ≡ 1 [MOD 9]` lands exactly
`32B - 6`, with each O step feasible. -/
theorem oddod_apply {B : ℕ} (hB : B % 9 = 1) :
    (9 * B - 1) % 3 = 2 ∧ (24 * B - 4) % 3 = 2 ∧
    dStep (oStep (dStep (dStep (oStep (9 * B - 1))))) = 32 * B - 6 := by
  unfold oStep dStep
  omega

/-- If `3^6 ∣ 32B - 5` then 6 O steps from `32B - 6` land `m` with
`m + 1 = 64 * ((32B - 5) / 729)` and `m < 4B - 1`. -/
theorem six_o_steps_below {B : ℕ} (hB : 1 ≤ B)
    (h : 3 ^ 6 ∣ 32 * B - 5) :
    oIter 6 (32 * B - 6) + 1 = 64 * ((32 * B - 5) / 729) ∧
    oIter 6 (32 * B - 6) < 4 * B - 1 := by
  have hx : (32 * B - 6) + 1 = 32 * B - 5 := by omega
  have hdvd : 3 ^ 6 ∣ (32 * B - 6) + 1 := by
    rw [hx]; exact h
  have hval := oIter_add_one_of_dvd hdvd
  rw [hx] at hval
  norm_num at hval
  obtain ⟨m, hm⟩ := h
  constructor
  · omega
  · have hdiv : (32 * B - 5) / 729 = m := by
      rw [hm]
      exact Nat.mul_div_cancel_left _ (by norm_num)
    omega

end CollatzConjecture.OddodPattern
