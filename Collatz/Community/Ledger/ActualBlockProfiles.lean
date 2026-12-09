import Collatz.Community.Ledger.BinaryAlphabetCycles

/-!
# Canonical normalized blocks of actual cycle phases
The prefix costs and minima are computed from the word.  No recurrence or
calibration certificate is supplied as an additional hypothesis.
-/
namespace CollatzConjecture.ActualBlockProfiles

open BinaryAlphabet
open scoped BigOperators

def phase (w : List ℕ) (i : Fin w.length) (r : ℕ) : Fin w.length :=
  ((finRotate w.length) ^ r) i

def prefixCost (w : List ℕ) (i : Fin w.length) (r : ℕ) : ℕ :=
  ∑ t ∈ Finset.range r, phaseExponent w (phase w i t)

theorem phase_zero (w : List ℕ) (i : Fin w.length) : phase w i 0 = i := by
  simp [phase]

theorem phase_succ (w : List ℕ) (i : Fin w.length) (r : ℕ) :
    phase w i (r + 1) = (finRotate w.length) (phase w i r) := by
  unfold phase
  rw [pow_succ']
  rfl

theorem phase_add (w : List ℕ) (i : Fin w.length) (n r : ℕ) :
    phase w i (n + r) = phase w (phase w i n) r := by
  unfold phase
  rw [Nat.add_comm n r, pow_add]
  rfl

theorem prefixCost_succ (w : List ℕ) (i : Fin w.length) (r : ℕ) :
    prefixCost w i (r + 1) =
      prefixCost w i r + phaseExponent w (phase w i r) := by
  simp [prefixCost, Finset.sum_range_succ]

theorem prefixCost_add (w : List ℕ) (i : Fin w.length) (n r : ℕ) :
    prefixCost w i (n + r) = prefixCost w i n + prefixCost w (phase w i n) r := by
  induction r with
  | zero => simp [prefixCost]
  | succ r ih =>
      rw [Nat.add_succ, prefixCost_succ, ih, prefixCost_succ, phase_add]
      omega

private theorem actual_exponent_pos (w : List ℕ) (hpos : ∀ a ∈ w, 0 < a)
    (i : Fin w.length) : 0 < phaseExponent w i := by
  have hi := i.isLt
  have hne : w.rotate i.val ≠ [] := by
    intro he
    have hl := congrArg List.length he
    simp only [List.length_rotate, List.length_nil] at hl
    omega
  cases he : w.rotate i.val with
  | nil => exact (hne he).elim
  | cons a u =>
      have hm : a ∈ w := List.mem_rotate.mp (by rw [he]; simp)
      simpa only [phaseExponent, he, List.headD_cons] using hpos a hm

section Family

variable {J : Type*} [Fintype J] [Nonempty J]

def cost (w : List ℕ) (start : J → Fin w.length) (offset : J → ℤ)
    (j : J) (r : ℕ) : ℤ :=
  offset j + prefixCost w (start j) r

def baseline (w : List ℕ) (start : J → Fin w.length)
    (offset : J → ℤ) (r : ℕ) : ℤ :=
  Finset.univ.inf' Finset.univ_nonempty (fun j => cost w start offset j r)

def height (w : List ℕ) (start : J → Fin w.length)
    (offset : J → ℤ) (j : J) (r : ℕ) : ℕ :=
  (cost w start offset j r - baseline w start offset r).toNat

def increment (w : List ℕ) (start : J → Fin w.length)
    (offset : J → ℤ) (r : ℕ) : ℕ :=
  (baseline w start offset (r + 1) - baseline w start offset r).toNat

theorem baseline_le_cost (w : List ℕ) (start : J → Fin w.length)
    (offset : J → ℤ) (j : J) (r : ℕ) :
    baseline w start offset r ≤ cost w start offset j r := by
  exact Finset.inf'_le _ (Finset.mem_univ j)

theorem height_cast (w : List ℕ) (start : J → Fin w.length)
    (offset : J → ℤ) (j : J) (r : ℕ) :
    (height w start offset j r : ℤ) =
      cost w start offset j r - baseline w start offset r := by
  exact Int.natCast_toNat_eq_self.mpr (sub_nonneg.mpr (baseline_le_cost w start offset j r))

omit [Fintype J] [Nonempty J] in
theorem cost_succ (w : List ℕ) (start : J → Fin w.length)
    (offset : J → ℤ) (j : J) (r : ℕ) :
    cost w start offset j (r + 1) =
      cost w start offset j r + phaseExponent w (phase w (start j) r) := by
  simp only [cost, prefixCost_succ, Nat.cast_add]
  ring

theorem baseline_succ_ge (w : List ℕ) (start : J → Fin w.length)
    (offset : J → ℤ) (hpos : ∀ a ∈ w, 0 < a) (r : ℕ) :
    baseline w start offset r + 1 ≤ baseline w start offset (r + 1) := by
  apply Finset.le_inf'
  intro j _
  have hbase := baseline_le_cost w start offset j r
  have hp := actual_exponent_pos w hpos (phase w (start j) r)
  rw [cost_succ]
  omega

theorem increment_cast (w : List ℕ) (start : J → Fin w.length)
    (offset : J → ℤ) (hpos : ∀ a ∈ w, 0 < a) (r : ℕ) :
    (increment w start offset r : ℤ) =
      baseline w start offset (r + 1) - baseline w start offset r := by
  apply Int.natCast_toNat_eq_self.mpr
  have h := baseline_succ_ge w start offset hpos r
  omega

theorem increment_pos (w : List ℕ) (start : J → Fin w.length)
    (offset : J → ℤ) (hpos : ∀ a ∈ w, 0 < a) (r : ℕ) :
    0 < increment w start offset r := by
  have he := increment_cast w start offset hpos r
  have hb := baseline_succ_ge w start offset hpos r
  omega

/-- Exact calibration of the actual exponent and the canonical height changes. -/
theorem calibration (w : List ℕ) (start : J → Fin w.length)
    (offset : J → ℤ) (hpos : ∀ a ∈ w, 0 < a) (j : J) (r : ℕ) :
    increment w start offset r + height w start offset j (r + 1) =
      phaseExponent w (phase w (start j) r) + height w start offset j r := by
  have he := increment_cast w start offset hpos r
  have h0 := height_cast w start offset j r
  have h1 := height_cast w start offset j (r + 1)
  have hc := cost_succ w start offset j r
  omega

theorem sum_increment (w : List ℕ) (start : J → Fin w.length)
    (offset : J → ℤ) (hpos : ∀ a ∈ w, 0 < a) (L : ℕ) :
    ((∑ r ∈ Finset.range L, increment w start offset r : ℕ) : ℤ) =
      baseline w start offset L - baseline w start offset 0 := by
  induction L with
  | zero => simp
  | succ L ih =>
      rw [Finset.sum_range_succ, Nat.cast_add, ih, increment_cast w start offset hpos L]
      ring


/-- Every actual column is normalized: at least one height equals zero. -/
theorem exists_height_zero (w : List ℕ) (start : J → Fin w.length)
    (offset : J → ℤ) (r : ℕ) :
    ∃ j, height w start offset j r = 0 := by
  obtain ⟨j, _, hj⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
    (fun j => cost w start offset j r)
  have hb : baseline w start offset r = cost w start offset j r := hj
  refine ⟨j, ?_⟩
  unfold height
  rw [hb]
  simp

theorem length_le_sum_increment (w : List ℕ) (start : J → Fin w.length)
    (offset : J → ℤ) (hpos : ∀ a ∈ w, 0 < a) (L : ℕ) :
    L ≤ ∑ r ∈ Finset.range L, increment w start offset r := by
  calc
    L = ∑ _r ∈ Finset.range L, (1 : ℕ) := by simp
    _ ≤ _ := Finset.sum_le_sum (fun r _ => by
      have hp := increment_pos w start offset hpos r
      omega)

end Family

/-- Canonical starts of the g chronological q-blocks; zero is the usual initial phase. -/
def blockStarts (w : List ℕ) (i : Fin w.length) (q g : ℕ) (j : Fin g) : Fin w.length :=
  phase w i (j.val * q)

/-- The normalization offsets used for length=g*q and total exponent=g*p. -/
def blockOffsets (w : List ℕ) (i : Fin w.length) (q p g : ℕ) (j : Fin g) : ℤ :=
  (prefixCost w i (j.val * q) : ℤ) - (j.val * p : ℕ)

/-- These are exactly S_(jq+r)-jp, with no separately supplied block calibration. -/
theorem block_cost (w : List ℕ) (i : Fin w.length) (q p g : ℕ)
    [Nonempty (Fin g)] (j : Fin g) (r : ℕ) :
    cost w (blockStarts w i q g) (blockOffsets w i q p g) j r =
      (prefixCost w i (j.val * q + r) : ℤ) - (j.val * p : ℕ) := by
  simp only [cost, blockStarts, blockOffsets, prefixCost_add, Nat.cast_add]
  ring

#print axioms calibration
#print axioms sum_increment
#print axioms block_cost

end CollatzConjecture.ActualBlockProfiles
