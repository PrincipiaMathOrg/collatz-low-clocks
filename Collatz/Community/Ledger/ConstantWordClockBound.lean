import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.Ring

/-!
# Constant-word clock bound and odd-count tracking (abstract core)

Formalizes jackrichardson's note `n-f2baea3540`.  This is
verification/formalization of that argument, not a new mechanism, and it
discharges neither row-314 callback.

Contents, for the shortcut map `T` (`T (2m) = m`, `T (2m+1) = 3m+2`):

* Affine difference formula: if `x ≤ y` have the same length-`p` parity
  word, then `2^p * T^[p] y = 2^p * T^[p] x + 3^(oddCount p x) * (y - x)`.
* Periodicity: `x` and `x + 2^p * m` have the same length-`p` word and
  `T^[p] (x + 2^p * m) = T^[p] x + 3^(oddCount p x) * m`.
* Constant word: if the affine family `A0 + t * z` has constant
  length-`p` parity word (against `z = 0`), then `2^p ∣ t`, i.e.
  `p ≤ v₂(t)`.  Donor corollary: for `C = 424 + 576 * k * z` on a
  subprogression `z = a mod M` with `129 ≤ k ≤ 217`, `1 ≤ M ≤ 217`, a
  constant-word clock satisfies `p ≤ 19`.
* Odd-count tracking: if `T^[p] (C0 + t * z) = T^[q] (B0 + S * z)` for
  all `z` with `t, S > 0`, then for every `z`,
  `3^(oddCount p (C0 + t*z)) * (t * 2^q)
     = 3^(oddCount q (B0 + S*z)) * (S * 2^p)`,
  so the odd-count difference is constant in `z`.

Connection to Collatz: this serves `noDivergentOrbit` /
`noNontrivialCycle` only through the row-314 `Q (B)`, `B = 82 + 288 * h`,
obligation at `Row314ResidualBuyerRank.rank`
(`open_steps_iff_callbacks`).  It shows large-clock Shield donor
contacts on a single subprogression cannot have constant donor parity
word and that nonconstant contacts need exact odd-count tracking.
Remaining explicit links: identification of `T`/`oddCount` with the
ledger shortcut map and its word data, a tracking-itinerary donor
construction or exclusion outside the searched box, Certificate old,
non-Shield Foot donors, both callbacks, and ChartAsk.  Neither callback
is discharged and Collatz is not proved.
-/

namespace ConstantWordClockBound

/-- The shortcut Collatz map. -/
def T (x : ℕ) : ℕ := if x % 2 = 1 then (3 * x + 1) / 2 else x / 2

/-- Number of odd entries among the first `p` shortcut steps from `x`. -/
def oddCount : ℕ → ℕ → ℕ
  | 0, _ => 0
  | p + 1, x => (if x % 2 = 1 then 1 else 0) + oddCount p (T x)

/-- `x` and `y` have the same length-`p` parity word. -/
def SameWord (p x y : ℕ) : Prop :=
  ∀ i, i < p → (T^[i] x) % 2 = (T^[i] y) % 2

theorem sameWord_succ_shift {p x y : ℕ} (h : SameWord (p + 1) x y) :
    SameWord p (T x) (T y) := by
  intro i hi
  have := h (i + 1) (by omega)
  rwa [Function.iterate_succ_apply, Function.iterate_succ_apply] at this

theorem oddCount_eq_of_sameWord {p x y : ℕ} (h : SameWord p x y) :
    oddCount p x = oddCount p y := by
  induction p generalizing x y with
  | zero => rfl
  | succ p ih =>
    have h0 : x % 2 = y % 2 := h 0 (by omega)
    unfold oddCount
    rw [h0, ih (sameWord_succ_shift h)]

/-- One shortcut step on two same-parity inputs. -/
theorem T_step_diff {x y : ℕ} (hxy : x ≤ y) (hpar : x % 2 = y % 2) :
    T x ≤ T y ∧
      2 * T y = 2 * T x + (if x % 2 = 1 then 3 else 1) * (y - x) := by
  rcases Nat.even_or_odd x with ⟨a, rfl⟩ | ⟨a, rfl⟩ <;>
    rcases Nat.even_or_odd y with ⟨b, rfl⟩ | ⟨b, rfl⟩ <;>
    unfold T <;> split_ifs <;> omega

/-- Affine difference formula along a fixed parity word. -/
theorem diff_formula {p x y : ℕ} (hxy : x ≤ y) (h : SameWord p x y) :
    2 ^ p * T^[p] y = 2 ^ p * T^[p] x + 3 ^ oddCount p x * (y - x) := by
  induction p generalizing x y with
  | zero =>
    simp [oddCount]
    omega
  | succ p ih =>
    have h0 : x % 2 = y % 2 := h 0 (by omega)
    obtain ⟨hTle, hTdiff⟩ := T_step_diff hxy h0
    have hIH := ih hTle (sameWord_succ_shift h)
    have hc : 3 ^ oddCount (p + 1) x
        = (if x % 2 = 1 then 3 else 1) * 3 ^ oddCount p (T x) := by
      show 3 ^ ((if x % 2 = 1 then 1 else 0) + oddCount p (T x)) = _
      split_ifs <;> simp [pow_add]
    have hmul : 3 ^ oddCount p (T x) * (2 * (T y - T x))
        = 3 ^ oddCount (p + 1) x * (y - x) := by
      rw [hc]
      have h2 : 2 * (T y - T x) = (if x % 2 = 1 then 3 else 1) * (y - x) := by
        omega
      rw [h2]; ring
    calc 2 ^ (p + 1) * T^[p + 1] y
        = 2 * (2 ^ p * T^[p] (T y)) := by
          rw [Function.iterate_succ_apply]; ring
      _ = 2 * (2 ^ p * T^[p] (T x) + 3 ^ oddCount p (T x) * (T y - T x)) := by
          rw [hIH]
      _ = 2 ^ (p + 1) * T^[p + 1] x + 3 ^ oddCount (p + 1) x * (y - x) := by
          rw [Function.iterate_succ_apply]
          have : 2 * (2 ^ p * T^[p] (T x) + 3 ^ oddCount p (T x) * (T y - T x))
              = 2 ^ (p + 1) * T^[p] (T x)
                + 3 ^ oddCount p (T x) * (2 * (T y - T x)) := by ring
          rw [this, hmul]

/-- Shifting by `2^(p+1) * m` shifts one shortcut step by `2^p * (c * m)`. -/
theorem T_add_pow_mul (p x m : ℕ) :
    T (x + 2 ^ (p + 1) * m)
      = T x + 2 ^ p * ((if x % 2 = 1 then 3 else 1) * m) := by
  have hpar : (x + 2 ^ (p + 1) * m) % 2 = x % 2 := by
    have h2 : 2 ^ (p + 1) * m = 2 * (2 ^ p * m) := by ring
    rw [h2]
    omega
  have h2 : 2 ^ (p + 1) * m = 2 * (2 ^ p * m) := by ring
  have h3 : 2 ^ p * (3 * m) = 3 * (2 ^ p * m) := by ring
  have h1 : 2 ^ p * (1 * m) = 2 ^ p * m := by ring
  unfold T
  rw [hpar, h2]
  split_ifs <;> omega

theorem sameWord_add_pow_mul (p x m : ℕ) :
    SameWord p x (x + 2 ^ p * m) := by
  induction p generalizing x m with
  | zero => intro i hi; omega
  | succ p ih =>
    intro i hi
    cases i with
    | zero =>
      simp only [Function.iterate_zero, id_eq]
      have h2 : 2 ^ (p + 1) * m = 2 * (2 ^ p * m) := by ring
      rw [h2]
      omega
    | succ i =>
      rw [Function.iterate_succ_apply, Function.iterate_succ_apply,
        T_add_pow_mul]
      exact ih (T x) ((if x % 2 = 1 then 3 else 1) * m) i (by omega)

/-- Periodicity of the length-`p` word under shifts by `2^p * m`. -/
theorem iterate_add_pow_mul (p x m : ℕ) :
    T^[p] (x + 2 ^ p * m) = T^[p] x + 3 ^ oddCount p x * m := by
  have h := diff_formula (x := x) (y := x + 2 ^ p * m) (by omega)
    (sameWord_add_pow_mul p x m)
  simp only [Nat.add_sub_cancel_left] at h
  have hcancel : 2 ^ p * T^[p] (x + 2 ^ p * m)
      = 2 ^ p * (T^[p] x + 3 ^ oddCount p x * m) := by
    rw [h]; ring
  exact Nat.mul_left_cancel (pow_pos (by norm_num) p) hcancel

/-- Constant parity word on an affine family forces `2^p ∣ slope`. -/
theorem pow_two_dvd_slope_of_constant_word {A0 t p : ℕ}
    (hconst : ∀ z, SameWord p A0 (A0 + t * z)) : 2 ^ p ∣ t := by
  have h := diff_formula (x := A0) (y := A0 + t * 1) (by omega) (hconst 1)
  simp only [mul_one, Nat.add_sub_cancel_left] at h
  have hdvd : 2 ^ p ∣ 3 ^ oddCount p A0 * t := by
    refine ⟨T^[p] (A0 + t) - T^[p] A0, ?_⟩
    rw [Nat.mul_sub]
    omega
  have hcop : Nat.Coprime (2 ^ p) (3 ^ oddCount p A0) :=
    Nat.Coprime.pow_left p (Nat.Coprime.pow_right _ (by decide))
  exact hcop.dvd_of_dvd_mul_left hdvd

/-- Donor corollary: constant-word clock `p ≤ 19` for `129 ≤ k ≤ 217`
on a subprogression of modulus `1 ≤ M ≤ 217`. -/
theorem donor_clock_le_19 {k M a p : ℕ} (hk1 : 129 ≤ k) (hk2 : k ≤ 217)
    (hM1 : 1 ≤ M) (hM2 : M ≤ 217)
    (hconst : ∀ z, SameWord p (424 + 576 * k * a)
      (424 + 576 * k * a + (576 * k * M) * z)) :
    p ≤ 19 := by
  have hdvd : 2 ^ p ∣ 576 * k * M := pow_two_dvd_slope_of_constant_word hconst
  by_contra hp
  push Not at hp
  have hdvd20 : 2 ^ 20 ∣ 576 * k * M :=
    dvd_trans (pow_dvd_pow 2 (by omega)) hdvd
  rw [show 576 * k * M = 64 * (9 * (k * M)) by ring] at hdvd20
  have h16384 : 16384 ∣ k * M := by
    have h1 : 16384 ∣ 9 * (k * M) := by
      apply Nat.dvd_of_mul_dvd_mul_left (show 0 < 64 by norm_num)
      convert hdvd20 using 1
    exact (show Nat.Coprime 16384 9 by decide).dvd_of_dvd_mul_left h1
  have hk0 : k ≠ 0 := by omega
  have hM0 : M ≠ 0 := by omega
  have h14 : 14 ≤ (k * M).factorization 2 := by
    apply (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two
      (mul_ne_zero hk0 hM0)).mp
    convert h16384 using 1
  rw [Nat.factorization_mul hk0 hM0, Finsupp.add_apply] at h14
  have hkf : k.factorization 2 ≤ 6 := by
    by_contra hcon
    push Not at hcon
    have h128 : 2 ^ 7 ∣ k :=
      (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two hk0).mpr hcon
    obtain ⟨r, hr⟩ := h128
    norm_num at hr
    omega
  have hMf : M.factorization 2 ≤ 7 := by
    by_contra hcon
    push Not at hcon
    have h256 : 2 ^ 8 ∣ M :=
      (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two hM0).mpr hcon
    obtain ⟨r, hr⟩ := h256
    norm_num at hr
    omega
  omega

/-- Contact identity forces the slope/odd-count coefficient identity. -/
theorem oddCount_tracking {C0 t B0 S p q : ℕ}
    (hcontact : ∀ z, T^[p] (C0 + t * z) = T^[q] (B0 + S * z)) (z : ℕ) :
    3 ^ oddCount p (C0 + t * z) * (t * 2 ^ q)
      = 3 ^ oddCount q (B0 + S * z) * (S * 2 ^ p) := by
  set L := 2 ^ p * 2 ^ q with hL
  have hC : T^[p] (C0 + t * (z + L))
      = T^[p] (C0 + t * z) + 3 ^ oddCount p (C0 + t * z) * (t * 2 ^ q) := by
    have hform : C0 + t * (z + L) = (C0 + t * z) + 2 ^ p * (t * 2 ^ q) := by
      rw [hL]; ring
    rw [hform, iterate_add_pow_mul]
  have hB : T^[q] (B0 + S * (z + L))
      = T^[q] (B0 + S * z) + 3 ^ oddCount q (B0 + S * z) * (S * 2 ^ p) := by
    have hform : B0 + S * (z + L) = (B0 + S * z) + 2 ^ q * (S * 2 ^ p) := by
      rw [hL]; ring
    rw [hform, iterate_add_pow_mul]
  have hc := hcontact z
  have hcL := hcontact (z + L)
  omega

theorem factorization_three_pow_mul {n b : ℕ} (hb : b ≠ 0) :
    (3 ^ n * b).factorization 3 = n + b.factorization 3 := by
  rw [Nat.factorization_mul (pow_ne_zero n (by norm_num)) hb,
    Nat.factorization_pow, Finsupp.add_apply, Finsupp.smul_apply,
    Nat.Prime.factorization Nat.prime_three]
  simp

/-- Hence the odd-count difference is constant in `z`. -/
theorem oddCount_diff_constant {C0 t B0 S p q : ℕ} (ht : 0 < t) (hS : 0 < S)
    (hcontact : ∀ z, T^[p] (C0 + t * z) = T^[q] (B0 + S * z)) (z : ℕ) :
    (oddCount p (C0 + t * z) : ℤ) - (oddCount q (B0 + S * z) : ℤ)
      = (oddCount p C0 : ℤ) - (oddCount q B0 : ℤ) := by
  have key : ∀ w : ℕ,
      oddCount p (C0 + t * w) + (t * 2 ^ q).factorization 3
        = oddCount q (B0 + S * w) + (S * 2 ^ p).factorization 3 := by
    intro w
    have h := congrArg (fun n : ℕ => n.factorization 3)
      (oddCount_tracking hcontact w)
    rwa [factorization_three_pow_mul
        (mul_ne_zero (by omega) (pow_ne_zero q (by norm_num))),
      factorization_three_pow_mul
        (mul_ne_zero (by omega) (pow_ne_zero p (by norm_num)))] at h
  have hz := key z
  have h0 := key 0
  simp only [mul_zero, add_zero] at h0
  omega

#print axioms diff_formula
#print axioms iterate_add_pow_mul
#print axioms pow_two_dvd_slope_of_constant_word
#print axioms donor_clock_le_19
#print axioms oddCount_tracking
#print axioms oddCount_diff_constant

end ConstantWordClockBound
