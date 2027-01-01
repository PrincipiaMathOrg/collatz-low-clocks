import Mathlib

/-!
# PairDiffPositive: the pair-difference measure Π_T is positive-definite on ℤ; mixed ⟺ D odd

Source: notes agg-haar §1 (verdict (1)), confirmed by critic-148 §2.

Setting (bottom-ratio §1): a parity word is a set `u ⊆ [0, T)`, listed increasingly as
`u_(1) < … < u_(n)`. Its numerator is `A(u) = Σ_i 2^{u_(i)} 3^{n-i}` and `Y_u = A(u)/3^n`.
`Π_T(x)` counts ordered same-size pairs `(u, v)` on `[0, T)` (diagonal included) with
`D = Y_u − Y_v = x ∈ ℤ`. A pair is *mixed* if `0` lies in exactly one of `u, v`.

Main results.
* `autocorr_posDef` (abstract): a finite sum of fibre autocorrelations `Σ_k μ_k ⋆ μ̃_k`, with atoms
  at rational positions, restricted to integer lags, is positive-definite on ℤ:
  `Σ_{a,b∈S} c_a conj(c_b) Π(a − b) ≥ 0` (in `ℂ`, so the form is real and nonnegative).
* `Pi_eq_autocorr`: `Π_T` *is* such a sum (atoms = words, fibre key = size, weight 1).
* `Pi_posDef`: Π_T is positive-definite on ℤ.
* `Pi_twist_posDef`: the parity twist `(−1)^x Π_T(x)` is positive-definite on ℤ.
* `mixed_iff_odd` (parity lemma): for a same-size pair with `Y_u − Y_v = D ∈ ℤ`,
  the pair is mixed iff `D` is odd.
* `PiMix_eq`, `PiCom_eq`: `Π^{mix} = Π·1_{odd}`, `Π^{com} = Π·1_{even}`.
-/

open Finset ComplexOrder

namespace PairDiffPositive

/-! ## Abstract lemma: sums of autocorrelations are positive-definite on ℤ -/

/-- The sum over fibres `k` of the autocorrelations `μ_k ⋆ μ̃_k`, where `μ_k = Σ_{i ∈ I, key i = k}
w_i δ_{pos i}`, evaluated at an integer lag `x`. -/
noncomputable def autocorr {ι κ : Type*} [DecidableEq κ] (I : Finset ι) (key : ι → κ)
    (pos : ι → ℚ) (w : ι → ℂ) (x : ℤ) : ℂ :=
  ∑ i ∈ I, ∑ j ∈ I, if key i = key j ∧ pos i - pos j = (x : ℚ) then w i * star (w j) else 0

theorem autocorr_posDef {ι κ : Type*} [DecidableEq ι] [DecidableEq κ] (I : Finset ι)
    (key : ι → κ) (pos : ι → ℚ) (w : ι → ℂ) (S : Finset ℤ) (c : ℤ → ℂ) :
    0 ≤ ∑ a ∈ S, ∑ b ∈ S, c a * star (c b) * autocorr I key pos w (a - b) := by
  classical
  set P := I ×ˢ S with hP
  let g : ι × ℤ → κ × ℚ := fun p => (key p.1, pos p.1 - (p.2 : ℚ))
  let xx : ι × ℤ → ℂ := fun p => w p.1 * c p.2
  let F : κ × ℚ → ℂ := fun z => ∑ p ∈ P, if g p = z then xx p else 0
  have key_eq : ∀ p q : ι × ℤ, (g p = g q) ↔
      (key p.1 = key q.1 ∧ pos p.1 - pos q.1 = ((p.2 - q.2 : ℤ) : ℚ)) := by
    intro p q
    simp only [g, Prod.mk.injEq, Int.cast_sub]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨h1, by linarith⟩
    · rintro ⟨h1, h2⟩; exact ⟨h1, by linarith⟩
  have hsq : ∑ z ∈ P.image g, F z * star (F z) =
      ∑ p ∈ P, ∑ q ∈ P, if g p = g q then xx p * star (xx q) else 0 := by
    simp only [F, star_sum, sum_mul, mul_sum]
    rw [sum_comm]
    conv_rhs => rw [sum_comm]
    refine sum_congr rfl (fun p _ => ?_)
    rw [sum_comm]
    refine sum_congr rfl (fun q hq => ?_)
    have : ∀ z, ((if g q = z then xx q else 0) * star (if g p = z then xx p else 0)) =
        if g q = z then (if g q = g p then xx q * star (xx p) else 0) else 0 := by
      intro z
      by_cases h1 : g q = z
      · by_cases h2 : g p = z
        · rw [if_pos h1, if_pos h2, if_pos h1, if_pos (h1.trans h2.symm)]
        · rw [if_pos h1, if_neg h2, if_pos h1, if_neg (fun e => h2 (e.symm.trans h1))]; simp
      · rw [if_neg h1, if_neg h1]; simp
    rw [sum_congr rfl (fun z _ => this z)]
    rw [sum_ite_eq]
    simp [mem_image_of_mem g hq]
  have hnn : 0 ≤ ∑ z ∈ P.image g, F z * star (F z) :=
    sum_nonneg (fun z _ => by simpa using mul_star_self_nonneg (F z))
  have hrw : ∑ a ∈ S, ∑ b ∈ S, c a * star (c b) * autocorr I key pos w (a - b) =
      ∑ p ∈ P, ∑ q ∈ P, if g p = g q then xx p * star (xx q) else 0 := by
    have step : ∀ i a j b, (if g (i, a) = g (j, b) then xx (i, a) * star (xx (j, b)) else 0) =
        c a * star (c b) *
          (if key i = key j ∧ pos i - pos j = ((a - b : ℤ) : ℚ) then w i * star (w j) else 0) := by
      intro i a j b
      have := key_eq (i, a) (j, b)
      simp only at this
      by_cases h : key i = key j ∧ pos i - pos j = ((a - b : ℤ) : ℚ)
      · rw [if_pos h, if_pos (this.mpr h)]
        simp only [xx, star_mul]; ring
      · rw [if_neg h, if_neg (fun e => h (this.mp e))]; simp
    simp only [hP, sum_product, step, autocorr, mul_sum]
    -- LHS: Σ_a Σ_b Σ_i Σ_j ; RHS: Σ_i Σ_a Σ_j Σ_b
    calc _ = ∑ a ∈ S, ∑ i ∈ I, ∑ b ∈ S, ∑ j ∈ I, _ :=
          sum_congr rfl (fun a _ => sum_comm)
      _ = ∑ a ∈ S, ∑ i ∈ I, ∑ j ∈ I, ∑ b ∈ S, _ :=
          sum_congr rfl (fun a _ => sum_congr rfl (fun i _ => sum_comm))
      _ = _ := sum_comm
  rw [hrw, ← hsq]; exact hnn

/-! ## The concrete pair measure Π_T -/

/-- `A` of an increasing list `[a_1, …, a_n]`: `Σ_i 2^{a_i} 3^{n-i}`. -/
def listNum : List ℕ → ℕ
  | [] => 0
  | a :: l => 2 ^ a * 3 ^ l.length + listNum l

/-- The numerator `A(u) = Σ_i 2^{u_(i)} 3^{n-i}` of a parity word `u`. -/
def numer (u : Finset ℕ) : ℕ := listNum (u.sort (· ≤ ·))

/-- `Y_u = A(u) / 3^{|u|}`. -/
noncomputable def Y (u : Finset ℕ) : ℚ := (numer u : ℚ) / 3 ^ u.card

/-- Parity words on `[0, T)`. -/
def words (T : ℕ) : Finset (Finset ℕ) := (range T).powerset

/-- Ordered same-size pairs on `[0, T)`, diagonal included. -/
def pairs (T : ℕ) : Finset (Finset ℕ × Finset ℕ) :=
  (words T ×ˢ words T).filter (fun p => p.1.card = p.2.card)

/-- The pair-difference measure `Π_T(x) = #{(u, v) same size on [0,T) : Y_u − Y_v = x}`. -/
noncomputable def Pi (T : ℕ) (x : ℤ) : ℕ :=
  ((pairs T).filter (fun p => Y p.1 - Y p.2 = (x : ℚ))).card

/-- A pair is mixed if `0` lies in exactly one of the two words. -/
def Mixed (p : Finset ℕ × Finset ℕ) : Prop := ¬ ((0 ∈ p.1) ↔ (0 ∈ p.2))

instance (p : Finset ℕ × Finset ℕ) : Decidable (Mixed p) := by unfold Mixed; infer_instance

/-- The mixed part `Π^{mix}_T`. -/
noncomputable def PiMix (T : ℕ) (x : ℤ) : ℕ :=
  ((pairs T).filter (fun p => Mixed p ∧ Y p.1 - Y p.2 = (x : ℚ))).card

/-- The common part `Π^{com}_T`. -/
noncomputable def PiCom (T : ℕ) (x : ℤ) : ℕ :=
  ((pairs T).filter (fun p => ¬ Mixed p ∧ Y p.1 - Y p.2 = (x : ℚ))).card

/-- Factorization: `Π_T = Σ_n μ_n ⋆ μ̃_n` with `μ_n = Σ_{|u| = n} δ_{Y_u}` (integer lags only, so the
fibres are `(n, Y_u mod ℤ)`, as in agg-haar §1.1). -/
theorem Pi_eq_autocorr (T : ℕ) (x : ℤ) :
    (Pi T x : ℂ) = autocorr (words T) Finset.card Y (fun _ => 1) x := by
  classical
  simp only [autocorr, mul_one, star_one, Pi, pairs, filter_filter]
  rw [card_filter, Nat.cast_sum, sum_product]
  refine sum_congr rfl (fun i _ => sum_congr rfl (fun j _ => ?_))
  split_ifs <;> simp

/-- **Π_T is positive-definite on ℤ.** -/
theorem Pi_posDef (T : ℕ) (S : Finset ℤ) (c : ℤ → ℂ) :
    0 ≤ ∑ a ∈ S, ∑ b ∈ S, c a * star (c b) * (Pi T (a - b) : ℂ) := by
  simp only [Pi_eq_autocorr]
  exact autocorr_posDef _ _ _ _ S c

/-- The parity character `χ_½(x) = (−1)^x`. -/
def chiHalf (x : ℤ) : ℂ := if Even x then 1 else -1

theorem chiHalf_sub (a b : ℤ) : chiHalf (a - b) = chiHalf a * star (chiHalf b) := by
  unfold chiHalf
  have hab : Even (a - b) ↔ (Even a ↔ Even b) := Int.even_sub
  by_cases ha : Even a <;> by_cases hb : Even b <;> simp [ha, hb, hab]

/-- **The parity twist `χ_½ Π_T` is positive-definite on ℤ.** -/
theorem Pi_twist_posDef (T : ℕ) (S : Finset ℤ) (c : ℤ → ℂ) :
    0 ≤ ∑ a ∈ S, ∑ b ∈ S, c a * star (c b) * (chiHalf (a - b) * (Pi T (a - b) : ℂ)) := by
  have := Pi_posDef T S (fun a => c a * chiHalf a)
  convert this using 3 with a _ b _
  rw [chiHalf_sub, star_mul]; ring

/-! ## Parity lemma: mixed ⟺ D odd -/

theorem listNum_mod_two (l : List ℕ) : listNum l % 2 = l.count 0 % 2 := by
  induction l with
  | nil => simp [listNum]
  | cons a l ih =>
    simp only [listNum, List.count_cons]
    rcases Nat.eq_zero_or_pos a with rfl | ha
    · simp only [pow_zero, one_mul, beq_self_eq_true, ite_true]
      rw [Nat.add_mod, ih, Nat.pow_mod]; norm_num
      omega
    · have h2 : 2 ^ a % 2 = 0 := by
        obtain ⟨k, rfl⟩ : ∃ k, a = k + 1 := ⟨a - 1, by omega⟩
        simp [pow_succ, Nat.mul_mod_left]
      have hb : (a == 0) = false := by simp; omega
      rw [hb, Nat.add_mod, Nat.mul_mod, h2, ih]; simp

theorem numer_odd_iff (u : Finset ℕ) : Odd (numer u) ↔ 0 ∈ u := by
  have hnd := u.sort_nodup (· ≤ ·)
  rw [Nat.odd_iff, numer, listNum_mod_two]
  by_cases h : 0 ∈ u
  · rw [List.count_eq_one_of_mem hnd ((Finset.mem_sort _).mpr h)]; simp [h]
  · rw [List.count_eq_zero_of_not_mem (fun e => h ((Finset.mem_sort _).mp e))]; simp [h]

/-- **Parity lemma** (agg-haar §1.2, critic-148 §2). For a same-size pair with
`D = Y_u − Y_v ∈ ℤ`, the pair is mixed iff `D` is odd. -/
theorem mixed_iff_odd {u v : Finset ℕ} (hc : u.card = v.card) {D : ℤ}
    (hD : Y u - Y v = (D : ℚ)) : Mixed (u, v) ↔ Odd D := by
  have h3 : (3 : ℚ) ^ u.card ≠ 0 := pow_ne_zero _ (by norm_num)
  have hA : ((numer u : ℤ) - numer v) = 3 ^ u.card * D := by
    have : (numer u : ℚ) - numer v = 3 ^ u.card * D := by
      rw [← hD]; unfold Y; rw [hc] at h3 ⊢; field_simp
    exact_mod_cast this
  have hodd3 : Odd ((3 : ℤ) ^ u.card) := Odd.pow (by decide)
  have : Odd ((numer u : ℤ) - numer v) ↔ Odd D := by
    rw [hA, Int.odd_mul]; exact ⟨fun h => h.2, fun h => ⟨hodd3, h⟩⟩
  rw [← this, Int.odd_sub, ← Int.not_odd_iff_even]
  simp only [Int.odd_natCast, numer_odd_iff, Mixed]
  tauto

/-- `Π^{mix}_T = Π_T · 1_{odd}`. -/
theorem PiMix_eq (T : ℕ) (x : ℤ) : PiMix T x = if Odd x then Pi T x else 0 := by
  classical
  unfold PiMix Pi
  have key : ∀ p ∈ pairs T, (Mixed p ∧ Y p.1 - Y p.2 = (x : ℚ)) ↔
      (Odd x ∧ Y p.1 - Y p.2 = (x : ℚ)) := by
    intro p hp
    have hc : p.1.card = p.2.card := (mem_filter.mp hp).2
    constructor
    · rintro ⟨hm, h⟩; exact ⟨(mixed_iff_odd hc h).mp hm, h⟩
    · rintro ⟨ho, h⟩; exact ⟨(mixed_iff_odd hc h).mpr ho, h⟩
  rw [filter_congr key]
  split_ifs with ho <;> simp [ho]

/-- `Π^{com}_T = Π_T · 1_{even}`. -/
theorem PiCom_eq (T : ℕ) (x : ℤ) : PiCom T x = if Odd x then 0 else Pi T x := by
  classical
  unfold PiCom Pi
  have key : ∀ p ∈ pairs T, (¬ Mixed p ∧ Y p.1 - Y p.2 = (x : ℚ)) ↔
      (¬ Odd x ∧ Y p.1 - Y p.2 = (x : ℚ)) := by
    intro p hp
    have hc : p.1.card = p.2.card := (mem_filter.mp hp).2
    constructor
    · rintro ⟨hm, h⟩; exact ⟨fun ho => hm ((mixed_iff_odd hc h).mpr ho), h⟩
    · rintro ⟨ho, h⟩; exact ⟨fun hm => ho ((mixed_iff_odd hc h).mp hm), h⟩
  rw [filter_congr key]
  split_ifs with ho <;> simp [ho]

/-- `Π = Π^{com} + Π^{mix}` and `χ_½ Π = Π^{com} − Π^{mix}` (pointwise). -/
theorem Pi_split (T : ℕ) (x : ℤ) :
    (Pi T x : ℂ) = PiCom T x + PiMix T x ∧
    chiHalf x * Pi T x = (PiCom T x : ℂ) - PiMix T x := by
  rw [PiMix_eq, PiCom_eq, chiHalf]
  by_cases ho : Odd x
  · have : ¬ Even x := Int.not_even_iff_odd.mpr ho
    simp [ho, this]
  · have : Even x := Int.not_odd_iff_even.mp ho
    simp [ho, this]

end PairDiffPositive

#print axioms PairDiffPositive.autocorr_posDef
#print axioms PairDiffPositive.Pi_posDef
#print axioms PairDiffPositive.Pi_twist_posDef
#print axioms PairDiffPositive.mixed_iff_odd
#print axioms PairDiffPositive.PiMix_eq
#print axioms PairDiffPositive.PiCom_eq
#print axioms PairDiffPositive.Pi_split
