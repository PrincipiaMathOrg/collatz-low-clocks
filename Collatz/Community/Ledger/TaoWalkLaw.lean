import Mathlib
import Collatz.Community.Ledger.TaoWalk
import Collatz.Community.Ledger.TaoLocalLimit

/-! # The law of the paired walk

`b_1 + ⋯ + b_t - 2t ~ NB(2t, 1/2)` exactly, and hence (`TaoLocalLimit.nb_le`) every point mass
of the walk after `t` steps is at most `2/√(2t)`: the local estimate behind Tao's (7.48)
and Lemma 7.10, here with an explicit constant. -/
namespace CollatzConjecture.TaoLocal
open Real

/-! ### Convolution: the law of the paired walk -/

/-- Generating series of `NB(k+1, 1/2)`. -/
noncomputable def nbS (k : ℕ) : PowerSeries ℝ := PowerSeries.mk (nb k)

/-- Adding one geometric step: `NB(k+1) ⋆ NB(1) = NB(k+2)` (the hockey-stick identity). -/
theorem nbS_mul_zero (k : ℕ) : nbS k * nbS 0 = nbS (k + 1) := by
  ext f
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [nbS, PowerSeries.coeff_mk]
  have : ∀ j ∈ Finset.range (f + 1), nb k j * nb 0 (f - j) =
      ((j + k).choose k : ℝ) * (1 / 2) ^ (f + k + 2) := by
    intro j hj
    rw [Finset.mem_range] at hj
    unfold nb
    simp only [add_zero, Nat.choose_zero_right, Nat.cast_one, one_mul]
    rw [mul_assoc, ← pow_add]; congr 2; omega
  rw [Finset.sum_congr rfl this, ← Finset.sum_mul, ← Nat.cast_sum, Nat.sum_range_add_choose]
  unfold nb; congr 1

theorem nbS_one : nbS 1 = nbS 0 * nbS 0 := (nbS_mul_zero 0).symm

/-- `t+1` paired gaps: `(NB(2))^{t+1} = NB(2t+2)`, i.e. `b_1+⋯+b_{t+1} - 2(t+1) ~ NB(2t+2, 1/2)`. -/
theorem nbS_one_pow (t : ℕ) : nbS 1 ^ (t + 1) = nbS (2 * t + 1) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [pow_succ, ih, nbS_one, ← mul_assoc, nbS_mul_zero, nbS_mul_zero]
    congr 1

/-- The paired-walk law at time `t+1`: coefficient form. -/
theorem walk_law_le (t f : ℕ) :
    PowerSeries.coeff f (nbS 1 ^ (t + 1)) ≤ 2 / sqrt (2 * t + 2) := by
  rw [nbS_one_pow, nbS, PowerSeries.coeff_mk]
  have := nb_le (2 * t + 1) f
  push_cast at this
  rwa [show (2 * (t : ℝ) + 1 + 1) = 2 * t + 2 by ring] at this


end CollatzConjecture.TaoLocal

namespace CollatzConjecture.TaoWalk
open Real CollatzConjecture.TaoLocal

lemma pas_eq_nb (c : ℕ) : pas (c + 2) = nb 1 c := by
  unfold pas nb
  rw [show c + 2 - 1 = c + 1 by omega, show c + 1 + 1 = c + 2 by ring]
  simp

lemma pas_zero : pas 0 = 0 := by simp [pas]
lemma pas_one : pas 1 = 0 := by simp [pas]

/-- Weightless walk with point payoff: `Qrec 1 [y = 0] t x y = P(y + S_t = 0)`. -/
noncomputable def lawQ : ℕ → ℤ → ℤ → ℝ :=
  Qrec (fun _ _ _ => 1) (fun _ y => if y = 0 then 1 else 0)

lemma lawQ_succ (t : ℕ) (x y : ℤ) :
    lawQ (t + 1) x y = Ex (fun b : ℕ => lawQ t (x + 1) (y + b)) := by
  simp only [lawQ, Qrec, one_mul]

lemma lawQ_vanish : ∀ (t : ℕ) (x y : ℤ), 0 < y + 2 * t → lawQ t x y = 0 := by
  intro t
  induction t with
  | zero => intro x y h; simp only [lawQ, Qrec]; rw [if_neg (by push_cast at h; omega)]
  | succ t ih =>
    intro x y h
    rw [lawQ_succ]
    unfold Ex
    rw [show (fun b : ℕ => pas b * lawQ t (x + 1) (y + b)) = fun _ => (0:ℝ) by
      funext b
      rcases lt_or_ge b 2 with hb | hb
      · interval_cases b <;> simp [pas_zero, pas_one]
      · rw [ih (x + 1) (y + b) (by push_cast at h ⊢; omega), mul_zero]]
    simp

/-- **The law of the paired walk.** `P(y + S_{t+1} = 0)` for `y = -(2(t+1) + f)` is the
`f`-th coefficient of `NB(2)^{t+1} = NB(2t+2)`. -/
theorem lawQ_eq : ∀ (t : ℕ) (x : ℤ) (f : ℕ),
    lawQ (t + 1) x (-(2 * (t + 1) + f : ℕ)) = PowerSeries.coeff f (nbS 1 ^ (t + 1)) := by
  intro t
  induction t with
  | zero =>
    intro x f
    rw [lawQ_succ]; unfold Ex
    have hz : ∀ b ∉ ({f + 2} : Finset ℕ), pas b * lawQ 0 (x + 1) (-(2 * (0 + 1) + f : ℕ) + b) = 0 := by
      intro b hb
      rw [Finset.mem_singleton] at hb
      simp only [lawQ, Qrec]; rw [if_neg (by push_cast; omega), mul_zero]
    rw [tsum_eq_sum hz, Finset.sum_singleton]
    simp only [lawQ, Qrec]
    rw [if_pos (by push_cast; omega), mul_one, pow_one, nbS, PowerSeries.coeff_mk, pas_eq_nb]
  | succ t ih =>
    intro x F
    rw [lawQ_succ]; unfold Ex
    set y : ℤ := -(2 * (t + 1 + 1) + F : ℕ) with hy
    have hz : ∀ b ∉ Finset.range (F + 3), pas b * lawQ (t + 1) (x + 1) (y + b) = 0 := by
      intro b hb
      rw [Finset.mem_range] at hb
      rw [lawQ_vanish _ _ _ (by rw [hy]; push_cast; omega), mul_zero]
    rw [tsum_eq_sum hz, Finset.sum_range_succ', Finset.sum_range_succ']
    simp only [zero_add, pas_zero, pas_one, zero_mul, add_zero]
    have hterm : ∀ c ∈ Finset.range (F + 1), pas (c + 1 + 1) * lawQ (t + 1) (x + 1) (y + ((c + 1 + 1 : ℕ) : ℤ)) =
        PowerSeries.coeff c (nbS 1) * PowerSeries.coeff (F - c) (nbS 1 ^ (t + 1)) := by
      intro c hc
      rw [Finset.mem_range] at hc
      have e : y + ((c + 1 + 1 : ℕ) : ℤ) = -(2 * (t + 1) + (F - c) : ℕ) := by
        rw [hy]; push_cast [Nat.cast_sub (by omega : c ≤ F)]; ring
      rw [e, ih, show c + 1 + 1 = c + 2 by ring, pas_eq_nb, nbS, PowerSeries.coeff_mk]
    rw [Finset.sum_congr rfl hterm, show nbS 1 ^ (t + 1 + 1) = nbS 1 * nbS 1 ^ (t + 1) from
      pow_succ' _ _, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]

/-- **Local bound for the walk.** For every target row, `P(y + S_{t+1} = 0) ≤ 2/√(2t+2)`. -/
theorem lawQ_le (t : ℕ) (x y : ℤ) : lawQ (t + 1) x y ≤ 2 / sqrt (2 * t + 2) := by
  have hpos : 0 ≤ 2 / sqrt (2 * (t : ℝ) + 2) := by positivity
  rcases lt_or_ge 0 (y + 2 * ((t + 1 : ℕ) : ℤ)) with h | h
  · rw [lawQ_vanish _ _ _ h]; exact hpos
  · obtain ⟨f, hf⟩ : ∃ f : ℕ, y = -(2 * (t + 1) + f : ℕ) :=
      ⟨(-y - 2 * (t + 1)).toNat, by push_cast at h ⊢; omega⟩
    rw [hf, lawQ_eq]; exact walk_law_le t f

end CollatzConjecture.TaoWalk
