import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Data.Nat.Size

/- Exact residual source ratio criterion for earlier arrivals
   (lean-418a1b84299a).

   Formalization of kelvinleung's cutoff arithmetic in n-634aa2d732,
   not a new mechanism.  For a buyer/helper pair whose physical source
   prefixes are safe to a common state `W`, write `H i = Nat.size (n i)`
   for the bit horizon, `P i` for the arrival time at `W`, and
   `R i = max 0 (H i - P i)` for the remaining horizon.  If the helper
   arrives `d` steps earlier (`P B = P c + d`), then the helper's
   residual excess over the buyer is at most `max 0 (d - (H B - H c))`.
   Since `n B ≥ 2^j * n c` forces `H B - H c ≥ j`, the condition
   `d ≤ 2j` bounds the excess by `j`, and worst-case halves
   (`T x ≥ x / 2`) protect the helper through those extra steps from a
   common state at least `n B`.

   Physical prefix safety, identification of an actual live buyer /
   original live helper, the affine depth-zero ratio limit, the `d = 1`
   dyadic boundary count, and the StepOnS composition are explicit
   external links.  No callback is discharged. -/

namespace ResidualSourceRatio

/-- Remaining horizon, truncated at zero. -/
def residual (H P : ℕ) : ℕ := H - P

/-- Integer form of the cutoff: with `P B = P c + d`,
`max 0 (R c - R B) ≤ max 0 (d - (H B - H c))`, all residuals
truncated at zero. -/
theorem excess_le_int {HB Hc Pc d : ℤ} :
    max 0 (max 0 (Hc - Pc) - max 0 (HB - (Pc + d))) ≤
      max 0 (d - (HB - Hc)) := by
  simp only [max_def]
  split_ifs <;> omega

/-- Natural form: the truncated residual excess
`residual Hc Pc - residual HB (Pc + d)` is at most the truncated
`(d + Hc) - HB`, the natural form of `max 0 (d - (HB - Hc))`. -/
theorem excess_le {HB Hc Pc d : ℕ} :
    residual Hc Pc - residual HB (Pc + d) ≤ (d + Hc) - HB := by
  unfold residual
  omega

/-- If the size gap already covers the earlier arrival, there is no
residual excess at all. -/
theorem excess_eq_zero_of_gap {HB Hc Pc d : ℕ} (hgap : d + Hc ≤ HB) :
    residual Hc Pc ≤ residual HB (Pc + d) := by
  unfold residual
  omega

/-- `n B ≥ 2^j * n c` with `n c > 0` forces the bit-size gap
`Nat.size n c + j ≤ Nat.size n B`. -/
theorem size_gap {nB nc j : ℕ} (hc : 0 < nc) (h : 2 ^ j * nc ≤ nB) :
    Nat.size nc + j ≤ Nat.size nB := by
  have h1 : 2 ^ (Nat.size nc - 1) ≤ nc := by
    rw [← Nat.lt_size]
    have : 0 < Nat.size nc := Nat.size_pos.mpr hc
    omega
  have h2 : 2 ^ (Nat.size nc - 1 + j) ≤ nB := by
    calc 2 ^ (Nat.size nc - 1 + j)
        = 2 ^ j * 2 ^ (Nat.size nc - 1) := by ring
      _ ≤ 2 ^ j * nc := Nat.mul_le_mul_left _ h1
      _ ≤ nB := h
  have h3 : Nat.size nc - 1 + j < Nat.size nB := Nat.lt_size.mpr h2
  have hpos : 0 < Nat.size nc := Nat.size_pos.mpr hc
  omega

/-- With size gap at least `j` and earlier arrival `d ≤ 2j`, the
residual excess is at most `j`: at most `j` extra steps ever need
checking beyond the buyer's remaining horizon. -/
theorem excess_le_of_d_le_two_j {HB Hc Pc d j : ℕ}
    (hgap : Hc + j ≤ HB) (hd : d ≤ 2 * j) :
    residual Hc Pc - residual HB (Pc + d) ≤ j := by
  have h := excess_le (HB := HB) (Hc := Hc) (Pc := Pc) (d := d)
  omega

/-- Worst-case halves, abstract form: a sequence with
`x k ≤ 2 * x (k+1)` (i.e. `x (k+1) ≥ x k / 2`) satisfies
`x 0 ≤ 2^e * x e`. -/
theorem halves_bound {x : ℕ → ℕ} (hx : ∀ k, x k ≤ 2 * x (k + 1)) :
    ∀ e, x 0 ≤ 2 ^ e * x e := by
  intro e
  induction e with
  | zero => simp
  | succ e ih =>
      calc x 0 ≤ 2 ^ e * x e := ih
        _ ≤ 2 ^ e * (2 * x (e + 1)) :=
            Nat.mul_le_mul_left _ (hx e)
        _ = 2 ^ (e + 1) * x (e + 1) := by ring

/-- Protection through the extra steps: from a common state
`x 0 ≥ 2^j * n c`, after `e ≤ j` worst-case-half steps the state is
still at least `n c`.  Applied with `x 0 ≥ n B ≥ 2^j * n c` and
`e ≤ j` from `excess_le_of_d_le_two_j`, an actual live buyer (safe
through its remaining horizon) proves the original helper safe
through the shared part plus the excess. -/
theorem protected_of_halves {x : ℕ → ℕ} {nc j e : ℕ}
    (hx : ∀ k, x k ≤ 2 * x (k + 1))
    (h0 : 2 ^ j * nc ≤ x 0) (he : e ≤ j) :
    nc ≤ x e := by
  have h := halves_bound hx e
  have hpow : 2 ^ e ≤ 2 ^ j := Nat.pow_le_pow_right (by norm_num) he
  by_contra hlt
  push Not at hlt
  have h1 : 2 ^ e * x e < 2 ^ e * nc :=
    Nat.mul_lt_mul_of_pos_left hlt (pow_pos (by norm_num) e)
  have h2 : 2 ^ e * nc ≤ 2 ^ j * nc := Nat.mul_le_mul_right nc hpow
  omega

/-- Depth-zero, `d ≥ 2`, eventual form: once the source ratio
satisfies `2^(d-1) * n c ≤ n B` (the eventual affine depth-zero
ratio `2^d` input, kept as an explicit hypothesis), the size gap is
at least `d - 1` and `d ≤ 2 * (d - 1)`, so the excess is at most
`d - 1` and worst-case halves protect the helper.  No residual
check beyond the protected excess remains. -/
theorem depth_zero_d_ge_two {nB nc Pc d : ℕ}
    (hc : 0 < nc) (hd : 2 ≤ d) (hratio : 2 ^ (d - 1) * nc ≤ nB) :
    residual (Nat.size nc) Pc -
        residual (Nat.size nB) (Pc + d) ≤ d - 1 := by
  have hgap := size_gap hc hratio
  exact excess_le_of_d_le_two_j hgap (by omega)

/-- Depth-zero boundary `d = 1`, kept separate: if the buyer's bit
horizon is strictly larger, there is no residual excess; the only
possible excess is the single step when `H B ≤ H c`, i.e. an actual
source within the dyadic boundary case.  Counting those exceptions
on an affine progression is not claimed here. -/
theorem d_eq_one_boundary {HB Hc Pc : ℕ} :
    (HB > Hc → residual Hc Pc ≤ residual HB (Pc + 1)) ∧
      residual Hc Pc - residual HB (Pc + 1) ≤ (1 + Hc) - HB ∧
      (Hc ≤ HB → residual Hc Pc - residual HB (Pc + 1) ≤ 1) := by
  refine ⟨fun h => ?_, excess_le, fun h => ?_⟩ <;> unfold residual at * <;> omega

/-- Consumer packaging: size gap `j`, earlier arrival `d ≤ 2j`, and a
worst-case-half tail from a state at least `n B` together bound the
extra checking to `e ≤ j` steps ending at a state at least `n c`. -/
theorem earlier_arrival_consumer {nB nc Pc d j e : ℕ} {x : ℕ → ℕ}
    (hc : 0 < nc) (hratio : 2 ^ j * nc ≤ nB) (hd : d ≤ 2 * j)
    (hx : ∀ k, x k ≤ 2 * x (k + 1)) (h0 : nB ≤ x 0)
    (he : e ≤ residual (Nat.size nc) Pc -
      residual (Nat.size nB) (Pc + d)) :
    nc ≤ x e := by
  have hgap := size_gap hc hratio
  have hexcess := excess_le_of_d_le_two_j (Pc := Pc) hgap hd
  exact protected_of_halves hx (le_trans hratio h0) (le_trans he hexcess)

#print axioms excess_le_int
#print axioms excess_le
#print axioms excess_eq_zero_of_gap
#print axioms size_gap
#print axioms excess_le_of_d_le_two_j
#print axioms halves_bound
#print axioms protected_of_halves
#print axioms depth_zero_d_ge_two
#print axioms d_eq_one_boundary
#print axioms earlier_arrival_consumer

end ResidualSourceRatio
