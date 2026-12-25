import Collatz.Ledger.ATGSeriesBudget

/-!
# Divisible corrections on the two ATG tables

The finite statements apply at each cap. The original series is written
using cleared bits and a sum over all its dates, with no precedence rule
for overlapping projected exits. Its unchanged error and a free signed
replacement for general copied coefficients have separate bounds.
-/

namespace CollatzConjecture.ATGSeries
noncomputable section

open Finset ATGSeriesBudget ATGFirstExitTrim ATGCopiedParity
open scoped Classical

inductive Query
| stay
| cycle

def exitBit : Query → ℤ
  | .stay => 0
  | .cycle => 1

def label (q : Query) (L x : ℕ) : ℤ := match q with
  | .stay => if ∀ r : ℕ, shortcutStep^[r] x ≤ L then 1 else 0
  | .cycle => if ∃ r : ℕ, shortcutStep^[r] x = 1 ∨ L < shortcutStep^[r] x then 1 else 0

theorem exit_bit (q : Query) : Bit (exitBit q) := by cases q <;> simp [exitBit, Bit]

theorem label_bit (q : Query) (L x : ℕ) : Bit (label q L x) := by
  cases q <;> simp only [label] <;> split <;> simp [Bit]

theorem at_exit (q : Query) {L x t : ℕ} (h : First L t x) :
    label q L x = exitBit q := by
  cases q with
  | stay =>
    exact ite_eq_right fun a => (not_le_of_gt h.1) (a t)
  | cycle =>
    exact ite_eq_left ⟨t, Or.inr h.1⟩

abbrev Row (k : ℕ) := Fin (2^k)
abbrev Col (k : ℕ) := Fin (columns k)
abbrev Table (k : ℕ) := Row k → Col k → ℤ

def H (q : Query) (k L : ℕ) : Table k := fun i j => label q L (addr i j)
def delayed (q : Query) (k L x : ℕ) : ℤ := label q L (shortcutStep^[k] x)

def series (q : Query) (k L : ℕ) : Table k := fun i j =>
  delayed q k L (2^k+i.val+clear 0 32 j.val) +
  ∑ d : Fin (k-13),
    let t := d.val+1
    let y := 2^k+i.val+clear t (w k t) j.val
    if First L t y then exitBit q - delayed q k L y else 0

variable {k L : ℕ}

def baseValue (q : Query) (k L : ℕ) (i : Row k) (u : Base k) : ℤ :=
  delayed q k L (2^k+i.val+32*u.val)

def auxValue (q : Query) (hk : 14 ≤ k) (L : ℕ) (i : Row k) (c : Corrections k) : ℤ :=
  delayed q k L (addr i ((groups hk).col c))

theorem series_eq (q : Query) (hk : 14 ≤ k) (L : ℕ) :
    series q k L = ATGFixedCopy.Z (groups hk) L (exitBit q)
      (baseValue q k L) (auxValue q hk L) := by
  funext i j
  unfold series ATGFixedCopy.Z Layout.copied
  rw [Fintype.sum_sigma]
  congr 1
  · change _ = delayed q k L (2^k+i.val+32*(base hk j).val)
    rw [base_clear]
  apply sum_congr rfl
  intro d _
  rw [sum_eq_single (index hk d j)]
  · have h : ((groups hk).layout L).member ⟨d, index hk d j⟩ j := rfl
    have hcol : ((groups hk).col ⟨d, index hk d j⟩).val =
        clear (d.val+1) (w k (d.val+1)) j.val :=
      col_project (w_pos _ _) (period_dvd hk d.isLt) j
    simp only [h, true_and, auxValue]
    change _ = if First L (d.val+1) (addr i ((groups hk).col ⟨d, index hk d j⟩))
        then exitBit q - delayed q k L (addr i ((groups hk).col ⟨d, index hk d j⟩)) else 0
    rw [addr, hcol]
  · intro u _ hne
    exact ite_eq_right (fun h => hne h.1)
  · simp

theorem series_rank (q : Query) (hk : 14 ≤ k) (L : ℕ) :
    16 * (rational (series q k L)).rank ≤ columns k := by
  rw [series_eq q hk, ATGFixedCopy.Z]
  exact (Nat.mul_le_mul_left 16 (((groups hk).layout L).rank_copied _ _ _)).trans (budget k)

/-- The approximation in this conclusion is exactly the prescribed matrix.
No change is made to any coefficient or mask. -/
theorem unchanged (q : Query) (hk : 14 ≤ k) (hl : 3*2^k ≤ L)
    (G E : Table k) (hG : ∀ i j, 2 ∣ G i j)
    (fit : ∀ i j, H q k L i j = series q k L i j + G i j + E i j) :
    16 * (rational (series q k L)).rank ≤ columns k ∧
    (Layout.energy (H q k L - series q k L) : ℝ) ≤ (Layout.energy E : ℝ) +
      1280*((k:ℝ)+2)^2*(2^k:ℝ)*columns k*(29/30:ℝ)^k := by
  refine ⟨series_rank q hk L, ?_⟩
  rw [series_eq q hk] at fit ⊢
  exact (ATGFixedCopy.unchanged (groups hk) hk (column_eq hk).le hl
    (label q L) (exitBit q) (exit_bit q) (label_bit q L)
    (fun _ _ _ h => at_exit q h) (baseValue q k L) (auxValue q hk L)
    (fun _ _ => label_bit q L _) (fun _ _ => label_bit q L _) G E hG fit).2

/-- All row-dependent integral coefficients on the original projected groups. -/
def copied (hk : 14 ≤ k) (L : ℕ) (b : Row k → Base k → ℤ)
    (p : Row k → Corrections k → ℤ) : Table k :=
  ((groups hk).layout L).copied ((groups hk).layout L).marked b p

/-- At the same cap and rank budget one can replace any integral coefficients
with signed bits. Even after zeroing discarded corrections, the resulting
matrix uses the original projected mask family. -/
theorem remove_even (q : Query) (hk : 14 ≤ k) (hl : 3*2^k ≤ L)
    (b : Row k → Base k → ℤ) (p : Row k → Corrections k → ℤ)
    (G E : Table k) (hG : ∀ i j, 2 ∣ G i j)
    (fit : ∀ i j, H q k L i j = copied hk L b p i j + G i j + E i j) :
    ∃ b' p', let Z := copied hk L b' p'
             16 * (rational Z).rank ≤ columns k ∧
             (∀ i j, -1 ≤ H q k L i j - Z i j ∧ H q k L i j - Z i j ≤ 1) ∧
             (Layout.energy (H q k L - Z) : ℝ) ≤ (Layout.energy E : ℝ) +
                1280*(2^k:ℝ)*columns k*(29/30:ℝ)^k := by
  obtain ⟨r, s, bound⟩ := (groups hk).remove_even hk (column_eq hk).le hl
      (label q L) (exitBit q) (exit_bit q) (label_bit q L) (fun _ _ _ h => at_exit q h)
      b p G E hG fit
  have hr := (Nat.mul_le_mul_left 16 r).trans (budget k)
  rw [Layout.lift_on_original] at hr s bound
  exact ⟨_, _, hr, s, bound⟩

theorem even_of_precision {p : ℕ} (hp : 1 ≤ p) {z : ℤ} (h : (2:ℤ)^p ∣ z) : 2 ∣ z :=
  (by simpa using (pow_dvd_pow (2:ℤ) hp) : (2:ℤ) ∣ 2^p).trans h

end
end CollatzConjecture.ATGSeries

#print axioms CollatzConjecture.ATGSeries.exit_bit
#print axioms CollatzConjecture.ATGSeries.label_bit
#print axioms CollatzConjecture.ATGSeries.at_exit
#print axioms CollatzConjecture.ATGSeries.series_eq
#print axioms CollatzConjecture.ATGSeries.series_rank
#print axioms CollatzConjecture.ATGSeries.unchanged
#print axioms CollatzConjecture.ATGSeries.remove_even
#print axioms CollatzConjecture.ATGSeries.even_of_precision
