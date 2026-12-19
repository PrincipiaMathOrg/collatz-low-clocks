import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.IntervalCases
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Shallow Interior licences: `r ≥ 4` case, forced prefix, sharp `D = 14` form

Formalization of the explicit core of jackrichardson's findings note
`n-e12288d461`. This is verification/formalization of someone else's
argument, not a new mechanism. Neither row-314 callback is discharged;
Collatz is not proved.

Setup (abstract, as in the note): parent `82 + 288h`, upper arm
`737 + 2592h = 9(82 + 288h) - 1`. A priced licence has chart length
`L` with `o` odd steps, then `r` genuine odd steps and `e` genuine
even steps, slope 3-adic valuation `q ≥ 2`, depth `D = r + o + q - 2`,
priced inequality `2^(L+r+e) < 3^(r+o)`, and licence equation
`3^r (α + βn + 1) = 2^r (2^e R + 1)` with `R = 737 + 2592h`.

Proved here:
* `r ≥ 4` forces `e ≥ 24` (mod 81) and then `r + o ≥ 42`, so
  `D ≥ 42 ≥ 14` in that case;
* the forced chart prefix `OEOEOEEOE` from `9c - 1 ≡ 193 (mod 512)`;
* the sharp `D = 14` form `C n = 1935154 + 18874368n`:
  chart word of length 21 with 13 odd steps,
  `T^[21] (9C n - 1) = 13240508 + 129140163n`, and on the solution
  progression `n = 37 + 64k`, `h = 2772816 + 4782969k`,
  `T^[22] (9C n - 1) = 737 + 2592h` with `C n < 82 + 288h`;
* a finite menu whose licence densities are each `≤ 3^(-14)` and
  sum to at least `1` has at least `3^14 = 4782969` licences.

Explicit remaining links (not proved here): the `r ≤ 3` alpha-mod-81
word DP excluding solutions with `L ≤ 20`; the density bound
`≤ 3^(-D)` per licence; identification of the abstract congruence
clauses / tariff price with the ledger `LowForm`/`price` definitions
(so tariff-1 for the sharp form is not reproved); Book/Eligible
realizability; lower-arm contact; composition toward
`Remaining`/`Q(B)` and both callbacks. The shortcut step is defined
in-file; identification with the canonical ledger `shortcutStep` is
part of that link.
-/

namespace ShallowInteriorLicenceDepth

/-- The shortcut Collatz step on naturals. -/
def T (n : ℕ) : ℕ := if n % 2 = 0 then n / 2 else (3 * n + 1) / 2

/-- Number of odd states among `x, T x, …, T^[j-1] x`. -/
def oddCount : ℕ → ℕ → ℕ
  | 0, _ => 0
  | j + 1, x => (if Odd x then 1 else 0) + oddCount j (T x)

/-- Licence depth `D = r + o + q - 2`, written to avoid truncation. -/
def depth (r o q : ℕ) : ℕ := r + o + (q - 2)

theorem depth_ge {r o q : ℕ} (hq : 2 ≤ q) : r + o ≤ depth r o q := by
  unfold depth; omega

theorem T_even {n : ℕ} (h : Even n) : T n = n / 2 := by
  unfold T
  rw [if_pos (Nat.even_iff.mp h)]

theorem T_odd {n : ℕ} (h : Odd n) : T n = (3 * n + 1) / 2 := by
  unfold T
  rw [if_neg (by rw [Nat.odd_iff] at h; omega)]

/-- Dyadic transport: shifting the start by a multiple of `2^j`
preserves the first `j` parities and shifts the `j`-th iterate by
`3^(odd count)` times the shift quotient. -/
theorem transport (j x k : ℕ) :
    T^[j] (x + 2 ^ j * k) = T^[j] x + 3 ^ oddCount j x * k := by
  induction j generalizing x k with
  | zero => simp [oddCount]
  | succ j ih =>
    have hpow : (2 : ℕ) ^ (j + 1) = 2 * 2 ^ j := by
      rw [pow_succ]; ring
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
    by_cases he : x % 2 = 0
    · have hT : T (x + 2 ^ (j + 1) * k) = T x + 2 ^ j * k := by
        obtain ⟨r, rfl⟩ : ∃ r, x = 2 * r := ⟨x / 2, by omega⟩
        have e1 : 2 * r + 2 ^ (j + 1) * k = 2 * (r + 2 ^ j * k) := by
          rw [hpow]; ring
        rw [e1, T_even ⟨r + 2 ^ j * k, by ring⟩, T_even ⟨r, by ring⟩]
        omega
      have hodd : ¬ Odd x := by
        rw [Nat.odd_iff]; omega
      have hoc : oddCount (j + 1) x = oddCount j (T x) := by
        simp [oddCount, hodd]
      rw [hT, ih, hoc]
    · have ho : x % 2 = 1 := by omega
      have hT : T (x + 2 ^ (j + 1) * k) = T x + 2 ^ j * (3 * k) := by
        obtain ⟨r, rfl⟩ : ∃ r, x = 2 * r + 1 := ⟨x / 2, by omega⟩
        have e1 : 2 * r + 1 + 2 ^ (j + 1) * k = 2 * (r + 2 ^ j * k) + 1 := by
          rw [hpow]; ring
        rw [e1, T_odd ⟨r + 2 ^ j * k, rfl⟩, T_odd ⟨r, rfl⟩]
        have h3 : 2 ^ j * (3 * k) = 3 * (2 ^ j * k) := by ring
        omega
      have hodd : Odd x := Nat.odd_iff.mpr ho
      have hoc : oddCount (j + 1) x = oddCount j (T x) + 1 := by
        simp [oddCount, hodd]
        omega
      rw [hT, ih, hoc, pow_succ]
      ring

/-- Parities before step `j` are unchanged by a `2^j`-multiple shift. -/
theorem parity_transport {i j x k : ℕ} (hij : i < j) :
    (T^[i] (x + 2 ^ j * k)) % 2 = (T^[i] x) % 2 := by
  obtain ⟨d, hd⟩ : ∃ d, j = i + 1 + d := ⟨j - i - 1, by omega⟩
  have hshift : 2 ^ j * k = 2 ^ i * (2 ^ (d + 1) * k) := by
    rw [hd, pow_add, pow_add]; ring
  rw [hshift, transport]
  have heven : 2 ∣ 3 ^ oddCount i x * (2 ^ (d + 1) * k) := by
    apply Dvd.dvd.mul_left
    exact Dvd.dvd.mul_right (dvd_pow_self 2 (Nat.succ_ne_zero d)) k
  omega

theorem oddCount_eq_sum (j x : ℕ) :
    oddCount j x =
      ∑ i ∈ Finset.range j, (if Odd (T^[i] x) then 1 else 0) := by
  induction j generalizing x with
  | zero => simp [oddCount]
  | succ j ih =>
    rw [Finset.sum_range_succ']
    simp only [Function.iterate_zero_apply]
    have hsum : (∑ i ∈ Finset.range j,
        (if Odd (T^[i + 1] x) then 1 else 0)) = oddCount j (T x) := by
      rw [ih]
      apply Finset.sum_congr rfl
      intro i _
      rw [Function.iterate_succ_apply]
    rw [hsum]
    show (if Odd x then 1 else 0) + oddCount j (T x) =
      oddCount j (T x) + (if Odd x then 1 else 0)
    rw [add_comm]

/-! ## The `r ≥ 4` case -/

/-- From the licence equation, `3^r` divides `2^e R + 1`. -/
theorem dvd_of_licence_eq {r e R A : ℕ}
    (h : 3 ^ r * A = 2 ^ r * (2 ^ e * R + 1)) :
    3 ^ r ∣ 2 ^ e * R + 1 := by
  have hdvd : 3 ^ r ∣ 2 ^ r * (2 ^ e * R + 1) := ⟨A, h.symm⟩
  have hcop : Nat.Coprime (3 ^ r) (2 ^ r) :=
    Nat.Coprime.pow r r (by decide)
  exact hcop.dvd_of_dvd_mul_left hdvd

/-- Mod-81 solvability forces `e ≥ 24` when `r ≥ 4` and `R ≡ 8 (mod 81)`
(in particular for `R = 737 + 2592h`). -/
theorem e_ge_24 {r e R : ℕ} (hr : 4 ≤ r) (hR : R % 81 = 8)
    (hdvd : 3 ^ r ∣ 2 ^ e * R + 1) : 24 ≤ e := by
  have h81 : 81 ∣ 2 ^ e * R + 1 := by
    have h1 : (3 : ℕ) ^ 4 ∣ 3 ^ r := pow_dvd_pow 3 hr
    have h2 : (3 : ℕ) ^ 4 = 81 := by norm_num
    rw [h2] at h1
    exact dvd_trans h1 hdvd
  obtain ⟨a, ha⟩ : ∃ a, R = 81 * a + 8 := ⟨R / 81, by omega⟩
  have hmod : (2 ^ (e + 3)) % 81 = 80 := by
    have heq : 2 ^ e * R + 1 = 81 * (2 ^ e * a) + (2 ^ (e + 3) + 1) := by
      rw [ha, pow_add]; ring
    rw [heq] at h81
    omega
  by_contra hlt
  push_neg at hlt
  interval_cases e <;> norm_num at hmod

/-- Priced inequality plus `e ≥ 24` forces `r + o ≥ 42`,
using the exact check `3^41 < 2^65`. -/
theorem r_add_o_ge_42 {L r o e : ℕ} (hoL : o ≤ L) (he : 24 ≤ e)
    (hpriced : 2 ^ (L + r + e) < 3 ^ (r + o)) : 42 ≤ r + o := by
  by_contra hlt
  push_neg at hlt
  set s := r + o with hs
  have h1 : 2 ^ (s + 24) ≤ 2 ^ (L + r + e) :=
    Nat.pow_le_pow_right (by norm_num) (by omega)
  have h2 : 2 ^ (s + 24) < 3 ^ s := lt_of_le_of_lt h1 hpriced
  have h3 : 2 ^ 65 < 3 ^ s * 2 ^ (41 - s) := by
    have hmul := Nat.mul_lt_mul_of_pos_right h2
      (pow_pos (by norm_num : 0 < 2) (41 - s))
    have hexp : s + 24 + (41 - s) = 65 := by omega
    rwa [← pow_add, hexp] at hmul
  have h4 : 3 ^ s * 2 ^ (41 - s) ≤ 3 ^ 41 := by
    calc 3 ^ s * 2 ^ (41 - s) ≤ 3 ^ s * 3 ^ (41 - s) :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by norm_num) _)
      _ = 3 ^ 41 := by rw [← pow_add]; congr 1; omega
  have h5 : (3 : ℕ) ^ 41 < 2 ^ 65 := by norm_num
  omega

/-- The `r ≥ 4` case of the depth bound: `D ≥ 42`, hence `D ≥ 14`. -/
theorem depth_ge_42_of_r_ge_four {L r o e q R : ℕ}
    (hq : 2 ≤ q) (hr : 4 ≤ r) (hR : R % 81 = 8) (hoL : o ≤ L)
    (hdvd : 3 ^ r ∣ 2 ^ e * R + 1)
    (hpriced : 2 ^ (L + r + e) < 3 ^ (r + o)) :
    42 ≤ depth r o q := by
  have he : 24 ≤ e := e_ge_24 hr hR hdvd
  have hro : 42 ≤ r + o := r_add_o_ge_42 hoL he hpriced
  exact le_trans hro (depth_ge hq)

/-- The upper arm satisfies the mod-81 hypothesis. -/
theorem upper_mod_81 (h : ℕ) : (737 + 2592 * h) % 81 = 8 := by omega

theorem upper_eq (h : ℕ) : 737 + 2592 * h = 9 * (82 + 288 * h) - 1 := by
  omega

/-! ## Forced chart prefix -/

/-- If the chart start is `193 (mod 512)` — as for tariff-1 classes
`c % 9216 ∈ {4402, 9010}` with slope divisible by `512`, since
`9c - 1 ≡ 193 (mod 512)` — the first nine parities are forced to
`OEOEOEEOE`, with odd count `4`. -/
theorem forced_prefix {x : ℕ} (hx : x % 512 = 193) :
    oddCount 9 x = 4 ∧
    ∀ i < 9, Odd (T^[i] x) ↔ i = 0 ∨ i = 2 ∨ i = 4 ∨ i = 7 := by
  obtain ⟨m, hm⟩ : ∃ m, x = 193 + 512 * m := ⟨x / 512, by omega⟩
  have hpar : ∀ i < 9, (T^[i] x) % 2 = (T^[i] 193) % 2 := by
    intro i hi
    have h512 : (512 : ℕ) * m = 2 ^ 9 * m := by norm_num
    rw [hm, h512]
    exact parity_transport hi
  have hodd : ∀ i < 9, Odd (T^[i] x) ↔ Odd (T^[i] 193) := by
    intro i hi
    rw [Nat.odd_iff, Nat.odd_iff, hpar i hi]
  have hbase : ∀ i < 9,
      Odd (T^[i] 193) ↔ i = 0 ∨ i = 2 ∨ i = 4 ∨ i = 7 := by
    intro i hi
    interval_cases i <;> decide
  constructor
  · rw [oddCount_eq_sum]
    have hsum : (∑ i ∈ Finset.range 9, (if Odd (T^[i] x) then 1 else 0)) =
        ∑ i ∈ Finset.range 9, (if Odd (T^[i] 193) then 1 else 0) := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [Finset.mem_range] at hi
      by_cases h : Odd (T^[i] 193)
      · rw [if_pos h, if_pos ((hodd i hi).mpr h)]
      · rw [if_neg h, if_neg (fun hx => h ((hodd i hi).mp hx))]
    rw [hsum]
    decide
  · intro i hi
    exact (hodd i hi).trans (hbase i hi)

theorem start_mod_512_of_class {c S n : ℕ}
    (hc : c % 9216 = 4402 ∨ c % 9216 = 9010) (hS : S % 512 = 0) :
    (9 * (c + S * n) - 1) % 512 = 193 := by
  obtain ⟨b, hb⟩ : ∃ b, S = 512 * b := ⟨S / 512, by omega⟩
  rcases hc with hc | hc
  · obtain ⟨a, ha⟩ : ∃ a, c = 9216 * a + 4402 := ⟨c / 9216, by omega⟩
    have heq : 9 * (c + S * n) - 1 = 193 + 512 * (162 * a + 77 + 9 * (b * n)) := by
      rw [ha, hb]; ring_nf; omega
    rw [heq]; omega
  · obtain ⟨a, ha⟩ : ∃ a, c = 9216 * a + 9010 := ⟨c / 9216, by omega⟩
    have heq : 9 * (c + S * n) - 1 = 193 + 512 * (162 * a + 158 + 9 * (b * n)) := by
      rw [ha, hb]; ring_nf; omega
    rw [heq]; omega

/-! ## Sharp `D = 14` form -/

/-- The sharp abstract Interior form `C n = 1935154 + 18874368n`,
slope `18874368 = 9 * 2^21`, so `q = 2`, `v2 = 21`. -/
def C (n : ℕ) : ℕ := 1935154 + 18874368 * n

/-- Solution-progression parent parameter `h = 2772816 + 4782969k`,
with `4782969 = 3^14`. -/
def hpar (k : ℕ) : ℕ := 2772816 + 4782969 * k

theorem slope_eq : 18874368 = 9 * 2 ^ 21 := by norm_num

theorem C_residues (n : ℕ) :
    C n % 9216 = 9010 ∧ C n % 4608 = 4402 ∧ C n % 576 = 370 := by
  unfold C; omega

theorem chart_base :
    T^[21] (9 * C 0 - 1) = 13240508 ∧ oddCount 21 (9 * C 0 - 1) = 13 := by
  decide

/-- Chart transport for the sharp form, uniformly in `n`:
word length `21`, odd count `13`, `α = 13240508`, `β = 129140163 = 3^17`. -/
theorem chart (n : ℕ) :
    T^[21] (9 * C n - 1) = 13240508 + 129140163 * n ∧
    oddCount 21 (9 * C n - 1) = 13 := by
  have hshift : 9 * C n - 1 = (9 * C 0 - 1) + 2 ^ 21 * (81 * n) := by
    unfold C; omega
  constructor
  · rw [hshift, transport, chart_base.1, chart_base.2]
    ring
  · rw [oddCount_eq_sum]
    have hbase := chart_base.2
    rw [oddCount_eq_sum] at hbase
    have hpar : ∀ i < 21,
        (if Odd (T^[i] (9 * C n - 1)) then 1 else 0) =
        (if Odd (T^[i] (9 * C 0 - 1)) then 1 else 0) := by
      intro i hi
      have hp : (T^[i] (9 * C n - 1)) % 2 = (T^[i] (9 * C 0 - 1)) % 2 := by
        rw [hshift]; exact parity_transport hi
      by_cases hodd : Odd (T^[i] (9 * C 0 - 1))
      · rw [if_pos hodd, if_pos]
        rw [Nat.odd_iff] at hodd ⊢; omega
      · rw [if_neg hodd, if_neg]
        rw [Nat.odd_iff] at hodd ⊢; omega
    rw [Finset.sum_congr rfl (fun i hi =>
      hpar i (Finset.mem_range.mp hi))]
    exact hbase

theorem solution_base :
    T^[22] (9 * C 37 - 1) = 737 + 2592 * hpar 0 ∧
    oddCount 22 (9 * C 37 - 1) = 14 := by
  decide

/-- Sharp licence contact on the solution progression:
`n = 37 + 64k`, `h = 2772816 + 4782969k`, `r = 1`, `e = 0`,
total odd count `14`, priced since `2^22 < 3^14`. -/
theorem sharp_contact (k : ℕ) :
    T^[22] (9 * C (37 + 64 * k) - 1) = 737 + 2592 * hpar k ∧
    C (37 + 64 * k) < 82 + 288 * hpar k ∧
    depth 1 13 2 = 14 ∧ (2 : ℕ) ^ 22 < 3 ^ 14 := by
  have hshift : 9 * C (37 + 64 * k) - 1 =
      (9 * C 37 - 1) + 2 ^ 22 * (2592 * k) := by
    unfold C; omega
  refine ⟨?_, ?_, by unfold depth; norm_num, by norm_num⟩
  · rw [hshift, transport, solution_base.1, solution_base.2]
    unfold hpar; ring
  · unfold C hpar; omega

/-! ## Menu-size corollary -/

/-- A finite menu of licences each of density at most `3^(-14)`
whose densities sum to at least `1` has at least `3^14` licences.
The per-licence density bound itself is an explicit hypothesis. -/
theorem menu_card_ge {ι : Type*} (s : Finset ι) (dens : ι → ℚ)
    (hbound : ∀ i ∈ s, dens i ≤ 1 / 4782969)
    (hsum : 1 ≤ ∑ i ∈ s, dens i) :
    4782969 ≤ s.card := by
  have hle : ∑ i ∈ s, dens i ≤ s.card * (1 / 4782969 : ℚ) := by
    calc ∑ i ∈ s, dens i ≤ ∑ _i ∈ s, (1 / 4782969 : ℚ) :=
          Finset.sum_le_sum hbound
      _ = s.card * (1 / 4782969 : ℚ) := by
          rw [Finset.sum_const, nsmul_eq_mul]
  have hcard : (1 : ℚ) ≤ s.card * (1 / 4782969 : ℚ) := le_trans hsum hle
  have hmul : (4782969 : ℚ) ≤ s.card := by
    have h := mul_le_mul_of_nonneg_left hcard
      (by norm_num : (0 : ℚ) ≤ 4782969)
    calc (4782969 : ℚ) = 4782969 * 1 := by ring
      _ ≤ 4782969 * (s.card * (1 / 4782969 : ℚ)) := h
      _ = s.card := by ring
  exact_mod_cast hmul

#print axioms depth_ge_42_of_r_ge_four
#print axioms forced_prefix
#print axioms chart
#print axioms sharp_contact
#print axioms menu_card_ge

end ShallowInteriorLicenceDepth
