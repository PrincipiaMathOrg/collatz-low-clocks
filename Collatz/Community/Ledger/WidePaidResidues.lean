import Collatz.Ledger.ShortcutOddCountMoment
import Collatz.Community.Ledger.WidePaidProgression

/-! Dyadic residues available to the last affordable source on a long clock. -/
namespace CollatzConjecture.WidePaidResidues
open Finset Function

def eligible (k : ℕ) : Finset ℕ :=
  (range (2^k)).filter (fun n => 2^k < 2 * 3^(shortcutOddCount k n))

/-- At most one in 2^(6ℓ) of the dyadic residues qualifies after 192ℓ steps. -/
theorem card_bound (ℓ : ℕ) :
    (eligible (192*ℓ)).card * 2^(6*ℓ) ≤ 2^(192*ℓ) := by
  have scale : 3^(120*ℓ) ≤ 2^(192*ℓ) := by
    rw [pow_mul, pow_mul]
    exact Nat.pow_le_pow_left (by decide +kernel) _
  have count {u : ℕ} (h : 2^(192*ℓ) < 2*3^u) : 120*ℓ ≤ u := by
    by_contra! small
    have step := Nat.pow_le_pow_right (by decide : 0 < 3) (show u+1 ≤ 120*ℓ by omega)
    rw [pow_succ] at step
    omega
  have sum := sum_shortcutOddCount_pow_dyadic (2 : ℕ) (192*ℓ) 1
  simp only [Nat.mul_one, one_smul, Nat.reduceAdd] at sum
  have term (n : ℕ) (hn : n ∈ eligible (192*ℓ)) : 2^(120*ℓ) ≤ 2^(shortcutOddCount (192*ℓ) n) :=
    Nat.pow_le_pow_right (by decide) (count (mem_filter.mp hn).2)
  have weight := sum_le_sum term
  simp only [sum_const, nsmul_eq_mul] at weight
  have sub : eligible (192*ℓ) ⊆ range (2^(192*ℓ)) := filter_subset _ _
  have extend := sum_le_sum_of_subset_of_nonneg
    (f := fun n => (2:ℕ)^(shortcutOddCount (192*ℓ) n)) sub (fun _ _ _ => Nat.zero_le _)
  have cap := weight.trans (extend.trans sum.le)
  have gain : 3^(192*ℓ)*2^(6*ℓ) ≤ 2^(192*ℓ)*2^(120*ℓ) := by
    simp only [pow_mul, ← mul_pow]
    exact Nat.pow_le_pow_left (by decide +kernel) ℓ
  apply Nat.le_of_mul_le_mul_right _ (by positivity : 0 < (2:ℕ)^(120*ℓ))
  simpa [Nat.mul_right_comm] using (Nat.mul_le_mul_right (2^(6*ℓ)) cap).trans gain

/-- A source at least 3^k that survives to step k lies in an eligible dyadic residue. -/
theorem mem_of_survival {k y : ℕ} (large : 3^k ≤ y)
    (survives : y ≤ shortcutStep^[k] y) : y % 2^k ∈ eligible k := by
  have upper := (shortcutIterate_add_one_bounds k y).2
  rw [shortcutSlope_eq_three_pow] at upper
  have lower := Nat.mul_le_mul_left (2^k) (Nat.succ_le_succ survives)
  have combined := lower.trans upper
  rw [Nat.mul_succ] at combined
  have slope : 2^k ≤ 3^(shortcutOddCount k y) := by
    by_contra! h
    have small := Nat.mul_le_mul_right y (Nat.succ_le_of_lt h)
    rw [Nat.succ_mul] at small
    have pos : 0 < (2:ℕ)^k := by positivity
    omega
  apply mem_filter.mpr
  exact ⟨mem_range.mpr (Nat.mod_lt _ (by positivity)), by
    rw [shortcutOddCount_mod_pow]
    have pos : 0 < (3:ℕ)^(shortcutOddCount k y) := by positivity
    omega⟩

def prefixLength (H : ℕ) : ℕ := 192*(H.log2+1)

/-- This estimate can be summed over polynomially many late-clock candidates. -/
theorem card_bound_at_height (H : ℕ) :
    (eligible (prefixLength H)).card * H^6 ≤ 2^(prefixLength H) := by
  have p := Nat.pow_le_pow_left (Nat.le_of_lt (Nat.lt_log2_self (n := H))) 6
  rw [← pow_mul, Nat.mul_comm (H.log2+1) 6] at p
  exact (Nat.mul_le_mul_left _ p).trans (card_bound _)

/-- The prefix fits inside every clock in the late range. -/
theorem prefix_fits {H : ℕ} (h : 32768 ≤ H) : 10 * prefixLength H ≤ H := by
  have linear (n : ℕ) (hn : 15 ≤ n) : 1920*(n+1) ≤ 2^n := by
    induction n, hn using Nat.le_induction with
    | base => decide
    | succ n hn ih => rw [pow_succ]; omega
  have shell : 15 ≤ H.log2 := (Nat.le_log2 (by omega)).mpr (by norm_num; omega)
  have le := (linear _ shell).trans (Nat.log2_self_le (by omega))
  simpa only [prefixLength, ← Nat.mul_assoc] using le

/-- The last affordable source has the size required by the late-clock residue bound. -/
theorem last_source_large {m w y : ℕ} (hm : 1 ≤ m) (wp : 0 < w)
    (phase : WidePaidProgression.Phase m w)
    (band : 2*(WidePaidProgression.parent m w / 196609)+1 ≤ 3*y) :
    2^(200*m) ≤ y := by
  have address := (WidePaidProgression.address hm phase).1
  have spread := (Nat.pow_le_pow_right (by decide : 0 < 2)
    (show 200*m+24 ≤ 1000*m by omega)).trans (Nat.le_mul_of_pos_right _ wp)
  rw [pow_add, show (2:ℕ)^24=16777216 by decide, address] at spread
  unfold WidePaidProgression.parent at band
  omega

/-- Actual sources in the last-affordable band that survive a late clock hit an eligible bin. -/
theorem late_source_mem {m w y j : ℕ} (hm : 33 ≤ m) (wp : 0 < w)
    (phase : WidePaidProgression.Phase m w)
    (band : 2*(WidePaidProgression.parent m w / 196609)+1 ≤ 3*y)
    (late : 100*m < j) (high : ∀ i ≤ j, y ≤ shortcutStep^[i] y) :
    let k := prefixLength (1000*m)
    y % 2^k ∈ eligible k := by
  intro k
  have fits : 10*k ≤ 1000*m := prefix_fits (by omega)
  have source := last_source_large (by omega : 1 ≤ m) wp phase band
  have power : 3^k ≤ 2^(2*k) := by rw [pow_mul]; exact Nat.pow_le_pow_left (by decide) k
  have limit := Nat.pow_le_pow_right (by decide : 0 < 2) (show 2*k ≤ 200*m by omega)
  exact mem_of_survival (power.trans (limit.trans source)) (high k (by omega))

#print axioms last_source_large
#print axioms late_source_mem
#print axioms prefix_fits
#print axioms card_bound_at_height
#print axioms card_bound
#print axioms mem_of_survival

end CollatzConjecture.WidePaidResidues
