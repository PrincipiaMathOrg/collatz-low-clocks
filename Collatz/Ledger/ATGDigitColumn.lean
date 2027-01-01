import Collatz.Ledger.ATGDigitRate
import Collatz.Ledger.ATGSeries

/-!
# An exact column for every chosen dyadic scale

Offsets are scalar sums in the original rectangle. A single column
reads every positive multiple of its successor below the row bound.
The statement for true finite labels includes every inserted halving.
-/

namespace CollatzConjecture.ATGDigitColumn
noncomputable section

open Finset Function ATGDigitBasis ATGDigitRank ATGDigitCells ATGDigitError
  ATGDigitRate ATGCopiedParity

variable {m ℓ D : ℕ}

theorem bit_one (j : Col m) (i : Fin m) :
    bits m j i = 1 ↔ Nat.testBit j.val i.val = true := by
  rw [Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_eq, Fin.ext_iff]
  rfl

theorem row_one (r : Row m) (i : Fin m) :
    (rows m r).2 i = 1 ↔ Nat.testBit r.val i.val = true := by
  let a : Col m := (finProdFinEquiv.symm r).2
  change bits m a i = 1 ↔ _
  rw [bit_one]
  change Nat.testBit (r.val % 2^m) i.val = true ↔ _
  simp [i.isLt]

theorem row_low (r : Row m) (j : Col m) (hℓ : 0 < ℓ) (hj : j.val = 2^ℓ-1)
    (hd : 2^ℓ ∣ r.val + j.val) : r.val % 2^ℓ = 1 := by
  have hw : 1 < (2:ℕ)^ℓ := Nat.one_lt_two_pow hℓ.ne'
  calc
    _ = (r.val + 2^ℓ) % 2^ℓ := (Nat.add_mod_right _ _).symm
    _ = (r.val + j.val + 1) % 2^ℓ := by congr 1; omega
    _ = 1 := by
      rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd hd, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt hw]

def allowance (ℓ i : ℕ) : ℕ :=
  (if i = 0 then 2 else 0) + (if i < ℓ then 0 else 1)

theorem allowance_sum (hℓ : 0 < ℓ) (hm : ℓ ≤ m) :
    (∑ i : Fin m, allowance ℓ i.val) = m-ℓ+2 := by
  rw [Fin.sum_univ_eq_sum_range (allowance ℓ)]
  have hm0 : 0 < m := by omega
  unfold allowance
  rw [sum_add_distrib]
  have h1 : (∑ i ∈ range m, if i = 0 then 2 else 0 : ℕ) = 2 := by simp [hm0]
  have h2 : (∑ i ∈ range m, if i < ℓ then 0 else 1 : ℕ) = m-ℓ := by
    have h3 : (∑ i ∈ range ℓ, if i < ℓ then 0 else 1 : ℕ) = 0 :=
      sum_eq_zero fun i hi => ite_eq_left (mem_range.mp hi)
    conv_lhs => rw [← Nat.add_sub_of_le hm, sum_range_add]
    rw [h3, zero_add]
    simp
  rw [h1, h2, add_comm]

theorem cell_price (r : Row m) (j : Col m) (hℓ : 0 < ℓ) (hm : ℓ ≤ m)
    (hj : j.val = 2^ℓ-1) (hd : 2^ℓ ∣ r.val + j.val) :
    price (site r j) ≤ m-ℓ+2 := by
  rw [← allowance_sum hℓ hm]
  apply sum_le_sum
  intro i _
  change (node ((rows m r).2 i) (bits m j i)).val ≤ allowance ℓ i.val
  have hb : bits m j i = 1 ↔ i.val < ℓ := by
    rw [bit_one, hj, Nat.testBit_two_pow_sub_one, decide_eq_true_eq]
  by_cases hi : i.val < ℓ
  · by_cases hz : i.val = 0
    · simp only [allowance, hz, hℓ, ite_true]
      omega
    have hr : (rows m r).2 i ≠ 1 := by
      rw [ne_eq, row_one, show r.val.testBit i.val = (r.val % 2^ℓ).testBit i.val by simp [hi],
        row_low r j hℓ hj hd, Nat.testBit_one_eq_true_iff_self_eq_zero]
      exact hz
    simp [node, hb.mpr hi, hr]
  · have hc : bits m j i = 0 := by
      have := mt hb.mp hi
      omega
    rw [hc]
    unfold node allowance
    split_ifs <;> simp_all

/-- No averaging over a choice of columns. -/
theorem column_exact (F : ℕ → ℤ) (q : ℕ) (r : Row m) (j : Col m)
    (hℓ : 0 < ℓ) (hm : ℓ ≤ m) (hj : j.val = 2^ℓ-1)
    (hd : 2^ℓ ∣ r.val + j.val) (hD : m-ℓ+2 ≤ D) :
    Z F D r j = F (r.val+j.val) ∧ E F D q r j = 0 ∧ G F D q r j = 0 := by
  have h := (cell_price r j hℓ hm hj hd).trans hD
  exact ⟨ATGDigitCells.exact F D r j h, vanish F D q r j h⟩

theorem internal (query : ATGSeries.Query) {L x : ℕ} (h : x ≤ L) (hn : x ≠ 1) :
    ATGSeries.label query L x = ATGSeries.label query L (shortcutStep x) := by
  classical
  cases query with
  | stay =>
    have hs : (∀ t : ℕ, shortcutStep^[t] x ≤ L) ↔
        (∀ t : ℕ, shortcutStep^[t] (shortcutStep x) ≤ L) := by
      constructor
      · intro a t
        exact a (t+1)
      · intro a t
        cases t with
        | zero => exact h
        | succ t => exact a t
    simp only [ATGSeries.label]
    exact if_congr hs rfl rfl
  | cycle =>
    have hc : (∃ t : ℕ, shortcutStep^[t] x = 1 ∨ L < shortcutStep^[t] x) ↔
        (∃ t : ℕ, shortcutStep^[t] (shortcutStep x) = 1 ∨
          L < shortcutStep^[t] (shortcutStep x)) := by
      constructor
      · rintro ⟨t, a⟩
        cases t with
        | zero => exact False.elim (a.elim hn (not_lt_of_ge h))
        | succ t => exact ⟨t, a⟩
      · rintro ⟨t, a⟩
        exact ⟨t+1, a⟩
    simp only [ATGSeries.label]
    exact if_congr hc rfl rfl

theorem halving (query : ATGSeries.Query) {L x d : ℕ} (h : 2^d*x ≤ L) :
    ATGSeries.label query L (2^d*x) = ATGSeries.label query L x := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [pow_succ', mul_assoc] at h ⊢
    have he : shortcutStep (2*(2^d*x)) = 2^d*x := by simp [shortcutStep]
    rw [internal query h (by omega), he, ih (by omega)]

def origin (m : ℕ) : ℕ := 32 * 2^m

def data (query : ATGSeries.Query) (m L : ℕ) (v : ℕ) : ℤ :=
  ATGSeries.label query L (origin m + v)

def Reads (query : ATGSeries.Query) (m L D q ℓ : ℕ) (j : Col m) : Prop :=
  j.val = 2^ℓ-1 ∧
  ∀ (x d : ℕ), ℓ ≤ d → origin m < 2^d*x → 2^d*x < 2 * origin m →
    ∃ r : Row m, origin m + (r.val + j.val) = 2^d*x ∧
      Z (data query m L) D r j = ATGSeries.label query L x ∧
      E (data query m L) D q r j = 0 ∧ G (data query m L) D q r j = 0

/-- One column works for all strides and all interior addresses simultaneously. -/
theorem common (query : ATGSeries.Query) {L : ℕ} (q : ℕ) (hL : 2 * origin m ≤ L)
    (hℓ : 0 < ℓ) (hm : ℓ ≤ m) (hD : m-ℓ+2 ≤ D) :
    ∃ j : Col m, Reads query m L D q ℓ j := by
  have hp : 0 < (2:ℕ)^ℓ := by positivity
  have he : 2^ℓ ≤ (2:ℕ)^m := pow_le_pow_right₀ (by decide) hm
  let j : Col m := ⟨2^ℓ-1, by omega⟩
  have hj : j.val = 2^ℓ-1 := rfl
  refine ⟨j, hj, ?_⟩
  intro x d hd h0 h1
  let v := 2^d*x - origin m
  have hv : 0 < v := by unfold v; omega
  have hdv : 2^ℓ ∣ v := Nat.dvd_sub
    (dvd_mul_of_dvd_left (pow_dvd_pow (2:ℕ) hd) x)
    (dvd_mul_of_dvd_right (pow_dvd_pow (2:ℕ) hm) 32)
  have hjv := Nat.le_of_dvd hv hdv
  have hr : v - j.val < origin m := by unfold v; omega
  let r : Row m := ⟨v-j.val, hr⟩
  have hsum : r.val + j.val = v := Nat.sub_add_cancel (by omega)
  have haddr : origin m + (r.val + j.val) = 2^d*x := by rw [hsum]; unfold v; omega
  have hd' : 2^ℓ ∣ r.val + j.val := by rw [hsum]; exact hdv
  obtain ⟨hZ, hE, hG⟩ := column_exact (data query m L) q r j hℓ hm hj hd' hD
  refine ⟨r, haddr, ?_, hE, hG⟩
  rw [hZ, data, haddr, halving query (h1.le.trans hL)]

/-- The rank, mixed error and simultaneous exact test concern the same matrix. -/
theorem mixed_readout (query : ATGSeries.Query) {L q : ℕ} (hm : 10240^2 ≤ m)
    (hL : 2 * origin m ≤ L) (hq : 1 ≤ q) (hq' : q ≤ m/64)
    (hu : ℓ ≤ m) (hl : margin m + 2 ≤ ℓ) :
    let F := data query m L
    let A : Table m := Z F (cutoff m)
    let B : Table m := G F (cutoff m) q
    let R : Table m := E F (cutoff m) q
    16 * (rational A).rank ≤ 2^m ∧
      (∀ i j, H F i j = A i j + B i j + R i j ∧ (2:ℤ)^q ∣ B i j) ∧
      Layout.energy R ^ 32 ≤ (8:ℤ)^32 * ((2:ℤ)^m)^63 ∧
      ∃ j : Col m, Reads query m L (cutoff m) q ℓ j := by
  obtain ⟨hr, hf, he⟩ := mixed (data query m L) hm hq hq'
  exact ⟨hr, hf, he, common query q hL (by omega) hu (by unfold cutoff; omega)⟩

end
end CollatzConjecture.ATGDigitColumn

#print axioms CollatzConjecture.ATGDigitColumn.bit_one
#print axioms CollatzConjecture.ATGDigitColumn.row_one
#print axioms CollatzConjecture.ATGDigitColumn.row_low
#print axioms CollatzConjecture.ATGDigitColumn.allowance_sum
#print axioms CollatzConjecture.ATGDigitColumn.cell_price
#print axioms CollatzConjecture.ATGDigitColumn.column_exact
#print axioms CollatzConjecture.ATGDigitColumn.internal
#print axioms CollatzConjecture.ATGDigitColumn.halving
#print axioms CollatzConjecture.ATGDigitColumn.common
#print axioms CollatzConjecture.ATGDigitColumn.mixed_readout
