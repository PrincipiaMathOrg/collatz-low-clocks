import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-!
# Shield both-contact: exact integer Markov chain `(e, M)`

Formalization of jackrichardson's findings note `n-cf7bd9b312`.
This is verification/formalization of someone else's argument, not a
new mechanism. Neither row-314 callback is discharged; Collatz is not
proved. The Monte Carlo / DP absorption evidence in the source note is
**not** formalized here and no density or absorption claim is made.

Family: extremal Shield donor `C(a) = 424 + 93312 * a`
(`576 * 162 * a`), buyer `B(a) = 82 + 18432 * a` (`288 * 64 * a`).
Level `L` lower state `x = T^[7+L] (C a)`, `y = T^[11+L] (B a)` with
odd counts `op, oq`; upper state from `9 * C a - 1`, `9 * B a - 1` at
the same clocks. With `e = oq - op - 4` and
`M = 3^e * x - y` (`e ≥ 0`) or `x - 3^(-e) * y` (`e < 0`):

* contact (`x = y`, `oq = op + 4`) iff `(e, M) = (0, 0)`;
* initial lower `(e, M) = (2, -1)`, upper `(-2, 413)`, for every `a`;
* one lift step (child class `a + b * 2^L` at level `L + 1`, `b ∈ {0,1}`,
  in fact any integer `b`) is exactly the `(e, M, p)` transition of the
  source note, where `p` is the parity bit of the lifted donor arm.
  The same transition governs the upper arm.

Explicit remaining links (not proved here): identification of `step`
with the canonical ledger `shortcutStep`; any rigorous absorption /
return-to-compact bound for the chain; composition toward `Q(B)` /
`Remaining` and both callbacks.
-/

namespace ShieldMarkovChain

/-- The shortcut step on integers. -/
def step (n : ℤ) : ℤ := if Even n then n / 2 else (3 * n + 1) / 2

/-- Parity bit: `1` on odd inputs, `0` on even inputs. -/
def bit (n : ℤ) : ℕ := if Odd n then 1 else 0

/-- Number of odd letters in the first `p` shortcut steps from `n`. -/
def oddCount : ℕ → ℤ → ℕ
  | 0, _ => 0
  | p + 1, n => bit n + oddCount p (step n)

theorem not_odd_of_even {n : ℤ} (h : Even n) : ¬ Odd n := by
  rintro ⟨k, hk⟩
  obtain ⟨m, hm⟩ := h
  omega

theorem odd_of_not_even {n : ℤ} (h : ¬ Even n) : Odd n := by
  obtain ⟨k, hk⟩ : ∃ k, n = 2 * k ∨ n = 2 * k + 1 := ⟨n / 2, by omega⟩
  rcases hk with rfl | rfl
  · exact absurd ⟨k, by ring⟩ h
  · exact ⟨k, rfl⟩

theorem bit_of_even {n : ℤ} (h : Even n) : bit n = 0 := by
  simp [bit, not_odd_of_even h]

theorem bit_of_not_even {n : ℤ} (h : ¬ Even n) : bit n = 1 := by
  simp [bit, odd_of_not_even h]

theorem bit_le_one (n : ℤ) : bit n ≤ 1 := by
  by_cases h : Even n <;> simp [bit_of_even, bit_of_not_even, h]

theorem even_iff_bit_eq_zero {n : ℤ} : Even n ↔ bit n = 0 := by
  by_cases h : Even n
  · simp [h, bit_of_even h]
  · simp [h, bit_of_not_even h]

/-- One shortcut step, cleared of denominators. -/
theorem two_mul_step (n : ℤ) :
    2 * step n = 3 ^ bit n * n + bit n := by
  by_cases h : Even n
  · simp only [step, ite_eq_left h, bit_of_even h]
    obtain ⟨k, hk⟩ := h
    omega
  · simp only [step, ite_eq_right h, bit_of_not_even h]
    obtain ⟨k, hk⟩ := odd_of_not_even h
    omega

theorem step_add_pow_two_succ_mul (p : ℕ) (n m : ℤ) :
    step (n + 2 ^ (p + 1) * m)
      = step n + 2 ^ p * (if Even n then m else 3 * m) := by
  have hpow : (2 : ℤ) ^ (p + 1) * m = 2 * (2 ^ p * m) := by
    rw [pow_succ]; ring
  have heven : Even (n + 2 ^ (p + 1) * m) ↔ Even n := by
    rw [hpow]
    constructor
    · rintro ⟨k, hk⟩
      exact ⟨k - 2 ^ p * m, by omega⟩
    · rintro ⟨k, hk⟩
      exact ⟨k + 2 ^ p * m, by omega⟩
  by_cases h : Even n
  · rw [show step (n + 2 ^ (p + 1) * m) = (n + 2 ^ (p + 1) * m) / 2 by
        simp only [step, ite_eq_left (heven.mpr h)],
      show step n = n / 2 by simp only [step, ite_eq_left h]]
    simp only [h, ite_true]
    rw [hpow, Int.add_mul_ediv_left _ _ (by norm_num : (2 : ℤ) ≠ 0)]
  · rw [show step (n + 2 ^ (p + 1) * m) = (3 * (n + 2 ^ (p + 1) * m) + 1) / 2 by
        simp only [step, ite_eq_right (fun hh => h (heven.mp hh))],
      show step n = (3 * n + 1) / 2 by simp only [step, ite_eq_right h]]
    simp only [h, ite_false]
    have hnum : 3 * (n + 2 ^ (p + 1) * m) + 1
        = (3 * n + 1) + 2 * (2 ^ p * (3 * m)) := by
      rw [hpow]; ring
    rw [hnum, Int.add_mul_ediv_left _ _ (by norm_num : (2 : ℤ) ≠ 0)]

/-- Full-period shift invariance of the parity word and endpoint. -/
theorem iterate_add_pow_two_mul (p : ℕ) (n m : ℤ) :
    oddCount p (n + 2 ^ p * m) = oddCount p n
      ∧ step^[p] (n + 2 ^ p * m) = step^[p] n + 3 ^ oddCount p n * m := by
  induction p generalizing n m with
  | zero => simp [oddCount]
  | succ p ih =>
    have hpow : (2 : ℤ) ^ (p + 1) * m = 2 * (2 ^ p * m) := by
      rw [pow_succ]; ring
    have hbit : bit (n + 2 ^ (p + 1) * m) = bit n := by
      by_cases h : Even n
      · rw [bit_of_even h, bit_of_even]
        obtain ⟨k, hk⟩ := h
        exact ⟨k + 2 ^ p * m, by rw [hpow]; omega⟩
      · rw [bit_of_not_even h, bit_of_not_even]
        rintro ⟨k, hk⟩
        apply h
        exact ⟨k - 2 ^ p * m, by rw [hpow] at hk; omega⟩
    by_cases h : Even n
    · have hstep : step (n + 2 ^ (p + 1) * m) = step n + 2 ^ p * m := by
        rw [step_add_pow_two_succ_mul]; simp [h]
      obtain ⟨hoc, hit⟩ := ih (step n) m
      constructor
      · show bit (n + 2 ^ (p + 1) * m) + oddCount p (step (n + 2 ^ (p + 1) * m))
            = bit n + oddCount p (step n)
        rw [hbit, hstep, hoc]
      · rw [Function.iterate_succ_apply, Function.iterate_succ_apply, hstep, hit]
        show step^[p] (step n) + 3 ^ oddCount p (step n) * m
            = step^[p] (step n) + 3 ^ (bit n + oddCount p (step n)) * m
        rw [bit_of_even h]; simp
    · have hstep : step (n + 2 ^ (p + 1) * m) = step n + 2 ^ p * (3 * m) := by
        rw [step_add_pow_two_succ_mul]; simp [h]
      obtain ⟨hoc, hit⟩ := ih (step n) (3 * m)
      constructor
      · show bit (n + 2 ^ (p + 1) * m) + oddCount p (step (n + 2 ^ (p + 1) * m))
            = bit n + oddCount p (step n)
        rw [hbit, hstep, hoc]
      · rw [Function.iterate_succ_apply, Function.iterate_succ_apply, hstep, hit]
        show step^[p] (step n) + 3 ^ oddCount p (step n) * (3 * m)
            = step^[p] (step n) + 3 ^ (bit n + oddCount p (step n)) * m
        rw [bit_of_not_even h, pow_add]; norm_num; ring

theorem oddCount_succ_last (p : ℕ) (n : ℤ) :
    oddCount (p + 1) n = oddCount p n + bit (step^[p] n) := by
  induction p generalizing n with
  | zero => simp [oddCount]
  | succ p ih =>
    show bit n + oddCount (p + 1) (step n)
        = (bit n + oddCount p (step n)) + bit (step^[p + 1] n)
    rw [ih (step n), Function.iterate_succ_apply]
    omega

/-- The chain exponent `e = oq - op - 4`. -/
def eOf (op oq : ℕ) : ℤ := (oq : ℤ) - op - 4

/-- The chain state value `M`. -/
def MOf (e x y : ℤ) : ℤ :=
  if 0 ≤ e then 3 ^ e.toNat * x - y else x - 3 ^ (-e).toNat * y

/-- Lower/upper contact at a level. -/
def Contact (x y : ℤ) (op oq : ℕ) : Prop := x = y ∧ oq = op + 4

theorem contact_iff (x y : ℤ) (op oq : ℕ) :
    Contact x y op oq ↔ eOf op oq = 0 ∧ MOf (eOf op oq) x y = 0 := by
  constructor
  · rintro ⟨hxy, hoq⟩
    have he : eOf op oq = 0 := by simp [eOf, hoq]
    refine ⟨he, ?_⟩
    simp [MOf, he, hxy]
  · rintro ⟨he, hM⟩
    have hoq : oq = op + 4 := by
      have : (oq : ℤ) = op + 4 := by simp [eOf] at he; omega
      exact_mod_cast this
    refine ⟨?_, hoq⟩
    simp [MOf, he] at hM
    omega

/-- The `(e, M, p)` transition exponent of `n-cf7bd9b312`. -/
def transE (e M : ℤ) (p : ℕ) : ℤ :=
  if Even M then e else if p = 1 then e - 1 else e + 1

/-- The `(e, M, p)` transition value of `n-cf7bd9b312`. -/
def transM (e M : ℤ) (p : ℕ) : ℤ :=
  if Even M then
    if 0 ≤ e then ((3 : ℤ) ^ p * M + p * (3 ^ e.toNat - 1)) / 2
    else ((3 : ℤ) ^ p * M - p * (3 ^ (-e).toNat - 1)) / 2
  else if p = 1 then
    if 1 ≤ e then (M + 3 ^ (e - 1).toNat) / 2
    else (3 * M + 1) / 2
  else
    if 0 ≤ e then (3 * M - 1) / 2
    else if e = -1 then (M - 1) / 2
    else (M - 3 ^ (-(e + 1)).toNat) / 2

theorem even_sub_iff_bit_eq (u v : ℤ) :
    Even (u - v) ↔ bit u = bit v := by
  by_cases hu : Even u <;> by_cases hv : Even v
  · have hbu := bit_of_even hu; have hbv := bit_of_even hv
    obtain ⟨a, ha⟩ := hu; obtain ⟨b, hb⟩ := hv
    simp [hbu, hbv]
    exact ⟨a - b, by omega⟩
  · have hbu := bit_of_even hu; have hbv := bit_of_not_even hv
    obtain ⟨a, ha⟩ := hu
    obtain ⟨b, hb⟩ := odd_of_not_even hv
    rw [hbu, hbv]
    simp only [zero_ne_one, iff_false]
    rintro ⟨r, hr⟩; omega
  · have hbu := bit_of_not_even hu; have hbv := bit_of_even hv
    obtain ⟨a, ha⟩ := odd_of_not_even hu; obtain ⟨b, hb⟩ := hv
    rw [hbu, hbv]
    simp only [one_ne_zero, iff_false]
    rintro ⟨r, hr⟩; omega
  · have hbu := bit_of_not_even hu; have hbv := bit_of_not_even hv
    obtain ⟨a, ha⟩ := odd_of_not_even hu
    obtain ⟨b, hb⟩ := odd_of_not_even hv
    simp [hbu, hbv]
    exact ⟨a - b, by omega⟩

theorem even_mul_sub_iff {k u v : ℤ} (hk : Odd k) :
    Even (k * u - v) ↔ Even (u - v) := by
  obtain ⟨t, ht⟩ := hk
  constructor
  · rintro ⟨r, hr⟩
    exact ⟨r - t * u, by rw [ht] at hr; nlinarith [hr]⟩
  · rintro ⟨r, hr⟩
    exact ⟨r + t * u, by rw [ht]; nlinarith [hr]⟩

theorem even_sub_mul_iff {k u v : ℤ} (hk : Odd k) :
    Even (u - k * v) ↔ Even (u - v) := by
  obtain ⟨t, ht⟩ := hk
  constructor
  · rintro ⟨r, hr⟩
    exact ⟨r + t * v, by rw [ht] at hr; nlinarith [hr]⟩
  · rintro ⟨r, hr⟩
    exact ⟨r - t * v, by rw [ht]; nlinarith [hr]⟩

theorem odd_pow_three (n : ℕ) : Odd ((3 : ℤ) ^ n) := by
  induction n with
  | zero => exact ⟨0, by norm_num⟩
  | succ n ih =>
    obtain ⟨t, ht⟩ := ih
    exact ⟨3 * t + 1, by rw [pow_succ, ht]; ring⟩

/-- Lift increments cancel in `M`, `e ≥ 0` form. The factor `c`
(`1` lower, `9` upper) is arbitrary here. -/
theorem lift_identity_nonneg {x y b c : ℤ} {op oq : ℕ}
    (he : 0 ≤ eOf op oq) :
    3 ^ (eOf op oq).toNat * (x + b * (729 * c) * 3 ^ op)
        - (y + b * (9 * c) * 3 ^ oq)
      = MOf (eOf op oq) x y := by
  set e := eOf op oq with he_def
  have htoNat : (e.toNat : ℤ) = e := Int.toNat_of_nonneg he
  have hoq : oq = op + 4 + e.toNat := by
    have h : (oq : ℤ) = op + 4 + e.toNat := by
      rw [htoNat, he_def]; simp [eOf]
    exact_mod_cast h
  have hpow : (3 : ℤ) ^ oq = 3 ^ op * 81 * 3 ^ e.toNat := by
    rw [hoq, pow_add, pow_add]; norm_num
  simp only [MOf, ite_eq_left he]
  rw [hpow]; ring

/-- Lift increments cancel in `M`, `e ≤ 0` form. -/
theorem lift_identity_nonpos {x y b c : ℤ} {op oq : ℕ}
    (he : eOf op oq ≤ 0) :
    (x + b * (729 * c) * 3 ^ op)
        - 3 ^ (-eOf op oq).toNat * (y + b * (9 * c) * 3 ^ oq)
      = MOf (eOf op oq) x y := by
  set e := eOf op oq with he_def
  have htoNat : ((-e).toNat : ℤ) = -e :=
    Int.toNat_of_nonneg (by omega)
  have hsum : oq + (-e).toNat = op + 4 := by
    have h : (oq : ℤ) + (-e).toNat = op + 4 := by
      rw [htoNat, he_def]; simp only [eOf]; ring
    exact_mod_cast h
  have hpow : (3 : ℤ) ^ (-e).toNat * 3 ^ oq = 81 * 3 ^ op := by
    have h : (3 : ℤ) ^ ((-e).toNat + oq) = 3 ^ (op + 4) := by
      rw [show (-e).toNat + oq = op + 4 by omega]
    rw [pow_add, pow_add] at h
    norm_num at h
    linarith [h]
  by_cases he0 : e = 0
  · simp only [MOf, ite_eq_left (le_of_eq he0.symm), he0]
    norm_num
    have hf : (-e).toNat = 0 := by simp [he0]
    rw [hf] at hpow
    simp at hpow
    linear_combination (-9 * b * c) * hpow
  · have hlt : e < 0 := lt_of_le_of_ne he he0
    simp only [MOf, ite_eq_right (not_le.mpr hlt)]
    linear_combination (-9 * b * c) * hpow

/-- One lift-and-advance step is exactly the `(e, M, p)` transition.
`xb, yb` are the lifted arms (increments `729 * c * 3^op`,
`9 * c * 3^oq` with `c` odd: `1` lower, `9` upper), `p = bit xb`. -/
theorem transition {x y b c : ℤ} {op oq : ℕ} (hc : Odd c) :
    let e := eOf op oq
    let M := MOf e x y
    let xb := x + b * (729 * c) * 3 ^ op
    let yb := y + b * (9 * c) * 3 ^ oq
    let p := bit xb
    eOf (op + p) (oq + bit yb) = transE e M p
      ∧ MOf (eOf (op + p) (oq + bit yb)) (step xb) (step yb)
          = transM e M p := by
  intro e M xb yb p
  have hq_le : bit yb ≤ 1 := bit_le_one yb
  have hp_le : p ≤ 1 := bit_le_one xb
  have he' : eOf (op + p) (oq + bit yb) = e + bit yb - p := by
    simp [eOf, e]; ring
  have hparity : Even M ↔ p = bit yb := by
    have h1 : Even M ↔ Even (xb - yb) := by
      by_cases he : 0 ≤ e
      · have hlift := lift_identity_nonneg (x := x) (y := y) (b := b)
          (c := c) (op := op) (oq := oq) he
        show Even (MOf e x y) ↔ Even (xb - yb)
        rw [show e = eOf op oq from rfl, ← hlift]
        exact even_mul_sub_iff (odd_pow_three _)
      · have hlift := lift_identity_nonpos (x := x) (y := y) (b := b)
          (c := c) (op := op) (oq := oq) (le_of_not_ge he)
        show Even (MOf e x y) ↔ Even (xb - yb)
        rw [show e = eOf op oq from rfl, ← hlift]
        exact even_sub_mul_iff (odd_pow_three _)
    rw [h1, even_sub_iff_bit_eq]
  have h2x : 2 * step xb = 3 ^ p * xb + p := two_mul_step xb
  have h2y : 2 * step yb = 3 ^ bit yb * yb + bit yb := two_mul_step yb
  by_cases hEven : Even M
  · have hq : bit yb = p := (hparity.mp hEven).symm
    rw [hq] at h2y he'
    have he'eq : eOf (op + p) (oq + bit yb) = e := by
      show eOf (op + p) (oq + bit yb) = eOf op oq
      simp only [eOf, hq]
      push_cast
      ring
    refine ⟨by rw [he'eq]; simp [transE, hEven], ?_⟩
    by_cases he : 0 ≤ e
    · have hlift := lift_identity_nonneg (x := x) (y := y) (b := b)
        (c := c) (op := op) (oq := oq) he
      have h2 : 2 * MOf (eOf (op + p) (oq + bit yb)) (step xb) (step yb)
          = 3 ^ p * M + p * (3 ^ e.toNat - 1) := by
        rw [he'eq]
        simp only [MOf, ite_eq_left he]
        push_cast
        linear_combination (3 : ℤ) ^ e.toNat * h2x - h2y
          + (3 : ℤ) ^ p * hlift
      simp only [transM, ite_eq_left hEven, ite_eq_left he]
      omega
    · have hlift := lift_identity_nonpos (x := x) (y := y) (b := b)
        (c := c) (op := op) (oq := oq) (le_of_not_ge he)
      have h2 : 2 * MOf (eOf (op + p) (oq + bit yb)) (step xb) (step yb)
          = 3 ^ p * M - p * (3 ^ (-e).toNat - 1) := by
        rw [he'eq]
        simp only [MOf, ite_eq_right he]
        push_cast
        linear_combination h2x - (3 : ℤ) ^ (-e).toNat * h2y
          + (3 : ℤ) ^ p * hlift
      simp only [transM, ite_eq_left hEven, ite_eq_right he]
      omega
  · have hpq : p ≠ bit yb := fun h => hEven (hparity.mpr h)
    rcases (by omega : (p = 1 ∧ bit yb = 0) ∨ (p = 0 ∧ bit yb = 1))
      with ⟨hp, hq⟩ | ⟨hp, hq⟩
    · have he'eq : eOf (op + p) (oq + bit yb) = e - 1 := by
        rw [he', hp, hq]; norm_num
      refine ⟨by rw [he'eq]; simp [transE, hEven, hp], ?_⟩
      by_cases he : 1 ≤ e
      · have hlift := lift_identity_nonneg (x := x) (y := y) (b := b)
          (c := c) (op := op) (oq := oq) (by omega)
        have hpow : (3 : ℤ) ^ e.toNat = 3 * 3 ^ (e - 1).toNat := by
          have h1 : e.toNat = (e - 1).toNat + 1 := by omega
          rw [h1, pow_succ]; ring
        have h2 : 2 * MOf (eOf (op + p) (oq + bit yb)) (step xb) (step yb)
            = M + 3 ^ (e - 1).toNat := by
          rw [he'eq]
          simp only [MOf, ite_eq_left (show (0 : ℤ) ≤ e - 1 by omega)]
          rw [hp] at h2x
          rw [hq] at h2y
          simp at h2x h2y
          rw [hpow] at hlift
          linear_combination (3 : ℤ) ^ (e - 1).toNat * h2x - h2y + hlift
        simp only [transM, ite_eq_right hEven, ite_eq_left hp, ite_eq_left he]
        omega
      · have hlift := lift_identity_nonpos (x := x) (y := y) (b := b)
          (c := c) (op := op) (oq := oq) (by omega)
        have hpow : (3 : ℤ) ^ (-(e - 1)).toNat = 3 * 3 ^ (-e).toNat := by
          have h1 : (-(e - 1)).toNat = (-e).toNat + 1 := by omega
          rw [h1, pow_succ]; ring
        have h2 : 2 * MOf (eOf (op + p) (oq + bit yb)) (step xb) (step yb)
            = 3 * M + 1 := by
          rw [he'eq]
          simp only [MOf, ite_eq_right (show ¬ (0 : ℤ) ≤ e - 1 by omega)]
          rw [hp] at h2x
          rw [hq] at h2y
          simp at h2x h2y
          rw [hpow]
          linear_combination h2x - (3 * (3 : ℤ) ^ (-e).toNat) * h2y
            + 3 * hlift
        simp only [transM, ite_eq_right hEven, ite_eq_left hp, ite_eq_right he]
        omega
    · have he'eq : eOf (op + p) (oq + bit yb) = e + 1 := by
        rw [he', hp, hq]; norm_num
      refine ⟨by rw [he'eq]; simp [transE, hEven, hp], ?_⟩
      by_cases he : 0 ≤ e
      · have hlift := lift_identity_nonneg (x := x) (y := y) (b := b)
          (c := c) (op := op) (oq := oq) he
        have hpow : (3 : ℤ) ^ (e + 1).toNat = 3 * 3 ^ e.toNat := by
          have h1 : (e + 1).toNat = e.toNat + 1 := by omega
          rw [h1, pow_succ]; ring
        have h2 : 2 * MOf (eOf (op + p) (oq + bit yb)) (step xb) (step yb)
            = 3 * M - 1 := by
          rw [he'eq]
          simp only [MOf, ite_eq_left (show (0 : ℤ) ≤ e + 1 by omega)]
          rw [hp] at h2x
          rw [hq] at h2y
          simp at h2x h2y
          rw [hpow]
          linear_combination (3 * (3 : ℤ) ^ e.toNat) * h2x - h2y
            + 3 * hlift
        simp only [transM, ite_eq_right hEven, ite_eq_right (by omega : ¬ p = 1),
          ite_eq_left he]
        omega
      · by_cases he1 : e = -1
        · have hlift := lift_identity_nonpos (x := x) (y := y) (b := b)
            (c := c) (op := op) (oq := oq) (by omega)
          have h2 : 2 * MOf (eOf (op + p) (oq + bit yb)) (step xb) (step yb)
              = M - 1 := by
            rw [he'eq, he1]
            simp only [MOf]
            norm_num
            rw [hp] at h2x
            rw [hq] at h2y
            simp at h2x h2y
            have he1' : eOf op oq = -1 := he1
            rw [he1'] at hlift
            norm_num at hlift
            have hM : MOf (-1) x y = M := by show MOf (-1) x y = MOf e x y; rw [he1]
            rw [hM] at hlift
            linear_combination h2x - h2y + hlift
          simp only [transM, ite_eq_right hEven, ite_eq_right (by omega : ¬ p = 1),
            ite_eq_right he, ite_eq_left he1]
          omega
        · have hlift := lift_identity_nonpos (x := x) (y := y) (b := b)
            (c := c) (op := op) (oq := oq) (by omega)
          have hpow : (3 : ℤ) ^ (-e).toNat
              = 3 * 3 ^ (-(e + 1)).toNat := by
            have h1 : (-e).toNat = (-(e + 1)).toNat + 1 := by omega
            rw [h1, pow_succ]; ring
          have h2 : 2 * MOf (eOf (op + p) (oq + bit yb)) (step xb) (step yb)
              = M - 3 ^ (-(e + 1)).toNat := by
            rw [he'eq]
            simp only [MOf, ite_eq_right (show ¬ (0 : ℤ) ≤ e + 1 by omega)]
            rw [hp] at h2x
            rw [hq] at h2y
            simp at h2x h2y
            rw [hpow] at hlift
            linear_combination h2x - (3 : ℤ) ^ (-(e + 1)).toNat * h2y
              + hlift
          simp only [transM, ite_eq_right hEven, ite_eq_right (by omega : ¬ p = 1),
            ite_eq_right he, ite_eq_right he1]
          omega

/-- One arm pair at a level: endpoints and odd counts. -/
structure ArmState where
  x : ℤ
  y : ℤ
  op : ℕ
  oq : ℕ
deriving DecidableEq

/-- The chain state `(e, M)` of an arm pair. -/
def eM (st : ArmState) : ℤ × ℤ :=
  (eOf st.op st.oq, MOf (eOf st.op st.oq) st.x st.y)

theorem contact_iff_eM (st : ArmState) :
    Contact st.x st.y st.op st.oq ↔ eM st = (0, 0) := by
  rw [contact_iff]
  constructor
  · rintro ⟨h1, h2⟩; exact Prod.ext h1 h2
  · intro h
    have h1 : eOf st.op st.oq = 0 := congrArg Prod.fst h
    have h2 : MOf (eOf st.op st.oq) st.x st.y = 0 := congrArg Prod.snd h
    exact ⟨h1, h2⟩

/-- Lower arm pair of class `a` at level `L`. -/
def lowerState (a : ℤ) (L : ℕ) : ArmState where
  x := step^[7 + L] (424 + 93312 * a)
  y := step^[11 + L] (82 + 18432 * a)
  op := oddCount (7 + L) (424 + 93312 * a)
  oq := oddCount (11 + L) (82 + 18432 * a)

/-- Upper arm pair of class `a` at level `L`. -/
def upperState (a : ℤ) (L : ℕ) : ArmState where
  x := step^[7 + L] (3815 + 839808 * a)
  y := step^[11 + L] (737 + 165888 * a)
  op := oddCount (7 + L) (3815 + 839808 * a)
  oq := oddCount (11 + L) (737 + 165888 * a)

theorem lowerState_zero (a : ℤ) :
    lowerState a 0 = ⟨10 + 2187 * a, 91 + 19683 * a, 1, 7⟩ := by
  have hx : (424 : ℤ) + 93312 * a = 424 + 2 ^ 7 * (729 * a) := by
    norm_num; ring
  have hy : (82 : ℤ) + 18432 * a = 82 + 2 ^ 11 * (9 * a) := by
    norm_num; ring
  simp only [lowerState]
  rw [hx, hy]
  obtain ⟨hocx, hitx⟩ := iterate_add_pow_two_mul 7 424 (729 * a)
  obtain ⟨hocy, hity⟩ := iterate_add_pow_two_mul 11 82 (9 * a)
  have h1 : step^[7] (424 : ℤ) = 10 := by decide
  have h2 : oddCount 7 (424 : ℤ) = 1 := by decide
  have h3 : step^[11] (82 : ℤ) = 91 := by decide
  have h4 : oddCount 11 (82 : ℤ) = 7 := by decide
  rw [h1, h2] at hitx
  rw [h2] at hocx
  rw [h3, h4] at hity
  rw [h4] at hocy
  simp only [Nat.reduceAdd]
  congr 1
  · linarith [hitx]
  · linarith [hity]

theorem upperState_zero (a : ℤ) :
    upperState a 0 = ⟨21734 + 4782969 * a, 2369 + 531441 * a, 6, 8⟩ := by
  have hx : (3815 : ℤ) + 839808 * a = 3815 + 2 ^ 7 * (6561 * a) := by
    norm_num; ring
  have hy : (737 : ℤ) + 165888 * a = 737 + 2 ^ 11 * (81 * a) := by
    norm_num; ring
  simp only [upperState]
  rw [hx, hy]
  obtain ⟨hocx, hitx⟩ := iterate_add_pow_two_mul 7 3815 (6561 * a)
  obtain ⟨hocy, hity⟩ := iterate_add_pow_two_mul 11 737 (81 * a)
  have h1 : step^[7] (3815 : ℤ) = 21734 := by decide
  have h2 : oddCount 7 (3815 : ℤ) = 6 := by decide
  have h3 : step^[11] (737 : ℤ) = 2369 := by decide
  have h4 : oddCount 11 (737 : ℤ) = 8 := by decide
  rw [h1, h2] at hitx
  rw [h2] at hocx
  rw [h3, h4] at hity
  rw [h4] at hocy
  simp only [Nat.reduceAdd]
  congr 1
  · linarith [hitx]
  · linarith [hity]

/-- Initial lower chain state `(2, -1)` for every class `a`. -/
theorem eM_lowerState_zero (a : ℤ) : eM (lowerState a 0) = (2, -1) := by
  rw [lowerState_zero]
  simp only [eM, eOf, MOf]
  norm_num
  ring

/-- Initial upper chain state `(-2, 413)` for every class `a`. -/
theorem eM_upperState_zero (a : ℤ) : eM (upperState a 0) = (-2, 413) := by
  rw [upperState_zero]
  simp only [eM, eOf, MOf]
  norm_num
  ring

/-- The child class `a + b * 2^L` at level `L + 1`, lower arm, is the
lift-and-advance of the level-`L` state. -/
theorem lowerState_child (a b : ℤ) (L : ℕ) :
    lowerState (a + b * 2 ^ L) (L + 1)
      = ⟨step ((lowerState a L).x + b * 729 * 3 ^ (lowerState a L).op),
         step ((lowerState a L).y + b * 9 * 3 ^ (lowerState a L).oq),
         (lowerState a L).op
           + bit ((lowerState a L).x + b * 729 * 3 ^ (lowerState a L).op),
         (lowerState a L).oq
           + bit ((lowerState a L).y + b * 9 * 3 ^ (lowerState a L).oq)⟩ := by
  have hpow7 : (2 : ℤ) ^ (7 + L) = 128 * 2 ^ L := by
    rw [pow_add]; norm_num
  have hpow11 : (2 : ℤ) ^ (11 + L) = 2048 * 2 ^ L := by
    rw [pow_add]; norm_num
  have hx : (424 : ℤ) + 93312 * (a + b * 2 ^ L)
      = (424 + 93312 * a) + 2 ^ (7 + L) * (729 * b) := by
    rw [hpow7]; ring
  have hy : (82 : ℤ) + 18432 * (a + b * 2 ^ L)
      = (82 + 18432 * a) + 2 ^ (11 + L) * (9 * b) := by
    rw [hpow11]; ring
  obtain ⟨hocx, hitx⟩ := iterate_add_pow_two_mul (7 + L)
    (424 + 93312 * a) (729 * b)
  obtain ⟨hocy, hity⟩ := iterate_add_pow_two_mul (11 + L)
    (82 + 18432 * a) (9 * b)
  simp only [lowerState]
  rw [hx, hy]
  have h7 : 7 + (L + 1) = (7 + L) + 1 := by ring
  have h11 : 11 + (L + 1) = (11 + L) + 1 := by ring
  rw [h7, h11, Function.iterate_succ_apply', Function.iterate_succ_apply',
    oddCount_succ_last, oddCount_succ_last, hitx, hity, hocx, hocy]
  congr 1 <;> ring_nf

/-- The child class `a + b * 2^L` at level `L + 1`, upper arm. -/
theorem upperState_child (a b : ℤ) (L : ℕ) :
    upperState (a + b * 2 ^ L) (L + 1)
      = ⟨step ((upperState a L).x + b * 6561 * 3 ^ (upperState a L).op),
         step ((upperState a L).y + b * 81 * 3 ^ (upperState a L).oq),
         (upperState a L).op
           + bit ((upperState a L).x + b * 6561 * 3 ^ (upperState a L).op),
         (upperState a L).oq
           + bit ((upperState a L).y + b * 81 * 3 ^ (upperState a L).oq)⟩ := by
  have hpow7 : (2 : ℤ) ^ (7 + L) = 128 * 2 ^ L := by
    rw [pow_add]; norm_num
  have hpow11 : (2 : ℤ) ^ (11 + L) = 2048 * 2 ^ L := by
    rw [pow_add]; norm_num
  have hx : (3815 : ℤ) + 839808 * (a + b * 2 ^ L)
      = (3815 + 839808 * a) + 2 ^ (7 + L) * (6561 * b) := by
    rw [hpow7]; ring
  have hy : (737 : ℤ) + 165888 * (a + b * 2 ^ L)
      = (737 + 165888 * a) + 2 ^ (11 + L) * (81 * b) := by
    rw [hpow11]; ring
  obtain ⟨hocx, hitx⟩ := iterate_add_pow_two_mul (7 + L)
    (3815 + 839808 * a) (6561 * b)
  obtain ⟨hocy, hity⟩ := iterate_add_pow_two_mul (11 + L)
    (737 + 165888 * a) (81 * b)
  simp only [upperState]
  rw [hx, hy]
  have h7 : 7 + (L + 1) = (7 + L) + 1 := by ring
  have h11 : 11 + (L + 1) = (11 + L) + 1 := by ring
  rw [h7, h11, Function.iterate_succ_apply', Function.iterate_succ_apply',
    oddCount_succ_last, oddCount_succ_last, hitx, hity, hocx, hocy]
  congr 1 <;> ring_nf

/-- Lower chain equivalence: one lift step is the `(e, M, p)`
transition, `p` the parity bit of the lifted donor arm. -/
theorem eM_lowerState_child (a b : ℤ) (L : ℕ) :
    eM (lowerState (a + b * 2 ^ L) (L + 1))
      = (transE (eM (lowerState a L)).1 (eM (lowerState a L)).2
          (bit ((lowerState a L).x + b * 729 * 3 ^ (lowerState a L).op)),
         transM (eM (lowerState a L)).1 (eM (lowerState a L)).2
          (bit ((lowerState a L).x + b * 729 * 3 ^ (lowerState a L).op))) := by
  rw [lowerState_child]
  obtain ⟨h1, h2⟩ := transition (x := (lowerState a L).x)
    (y := (lowerState a L).y) (b := b) (c := 1)
    (op := (lowerState a L).op) (oq := (lowerState a L).oq)
    (by exact ⟨0, by norm_num⟩)
  simp only [eM] at h1 h2 ⊢
  rw [show b * (729 * (1 : ℤ)) = b * 729 by ring,
    show b * (9 * (1 : ℤ)) = b * 9 by ring] at h1 h2
  exact Prod.ext h1 h2

/-- Upper chain equivalence: same transition, `p` the parity bit of
the lifted upper donor arm. -/
theorem eM_upperState_child (a b : ℤ) (L : ℕ) :
    eM (upperState (a + b * 2 ^ L) (L + 1))
      = (transE (eM (upperState a L)).1 (eM (upperState a L)).2
          (bit ((upperState a L).x + b * 6561 * 3 ^ (upperState a L).op)),
         transM (eM (upperState a L)).1 (eM (upperState a L)).2
          (bit ((upperState a L).x + b * 6561 * 3 ^ (upperState a L).op))) := by
  rw [upperState_child]
  obtain ⟨h1, h2⟩ := transition (x := (upperState a L).x)
    (y := (upperState a L).y) (b := b) (c := 9)
    (op := (upperState a L).op) (oq := (upperState a L).oq)
    (by exact ⟨4, by norm_num⟩)
  simp only [eM] at h1 h2 ⊢
  rw [show b * (729 * (9 : ℤ)) = b * 6561 by ring,
    show b * (9 * (9 : ℤ)) = b * 81 by ring] at h1 h2
  exact Prod.ext h1 h2

#print axioms contact_iff
#print axioms transition
#print axioms eM_lowerState_zero
#print axioms eM_upperState_zero
#print axioms eM_lowerState_child
#print axioms eM_upperState_child

end ShieldMarkovChain
