import Collatz.Ledger.CycleRealization

/-!
# Restricted cycle words and their prefix bounds

A block test uses the signed denominator even if the block expands.
For the prefix bounds, divide both sides by the common positive denominator
to read the inequalities on the two rational roots. No integrality is
required there. The final count includes the edge across the word boundary.
-/
namespace CollatzConjecture.CycleBlockFrontier

set_option maxHeartbeats 900000

/-- The extra bit enforces an odd endpoint. For positive letters the
intermediate states before each letter are odd as well. -/
theorem block_iff (w : List ℕ) (x : ℕ) (hx : x % 2 = 1) :
    (2 : ℤ) ^ (w.sum + 1) ∣ cycleDenominator w * x - wordNumerator w ↔
    ∃ y : ℕ, y % 2 = 1 ∧ AffineWord w x y := by
  constructor
  · rintro ⟨z, hz⟩
    rw [cycleDenominator, pow_succ] at hz
    have eq : (2 : ℤ)^w.sum * ((x : ℤ) - 2*z) =
        (3 : ℤ)^w.length * x + wordNumerator w := by
      linear_combination hz
    have nonneg : 0 ≤ (x : ℤ) - 2*z := by
      by_contra! hn
      have neg := mul_neg_of_pos_of_neg (show 0 < (2 : ℤ)^w.sum by positivity) hn
      rw [eq] at neg
      exact (not_lt_of_ge (by positivity)) neg
    let y := ((x : ℤ) - 2*z).toNat
    have ey : (y : ℤ) = (x : ℤ) - 2*z := Int.toNat_of_nonneg nonneg
    refine ⟨y, by omega, affineWord_of_formula ?_⟩
    rw [← ey] at eq
    exact_mod_cast eq
  · rintro ⟨y, hy, hw⟩
    have eq : (2 : ℤ)^w.sum * y = (3 : ℤ)^w.length * x + wordNumerator w := by
      exact_mod_cast affineWord_formula hw
    have h : 2 * (((x : ℤ) - y) / 2) = (x : ℤ) - y := by omega
    refine ⟨((x : ℤ) - y) / 2, ?_⟩
    rw [cycleDenominator, pow_succ, mul_assoc, h]
    linear_combination eq

/-- A prefix of an integral word satisfies the signed block test. -/
theorem prefix_dvd (u v : List ℕ) (ha : ∀ a ∈ u ++ v, 0 < a)
    (hd : 0 < cycleDenominator (u ++ v)) (hi : (cycleRoot (u ++ v)).den = 1) :
    (2 : ℤ) ^ (u.sum + 1) ∣
      cycleDenominator u * cycleValue (u ++ v) - wordNumerator u := by
  have hr : 0 < cycleDenominator (v ++ u) := by
    simpa only [cycleDenominator, List.sum_append, List.length_append,
      add_comm v.sum u.sum, add_comm v.length u.length] using hd
  have ir := (cycleRoot_den_append_comm u v hd).symm.trans hi
  have ar : ∀ a ∈ v ++ u, 0 < a := by
    intro a h
    exact ha a (List.mem_append.mpr (List.mem_append.mp h).symm)
  have hx := cycleValue_not_even hd hi ha
  have hy := cycleValue_not_even hr ir ar
  rw [Nat.even_iff] at hx hy
  exact (block_iff u _ (by omega : cycleValue (u ++ v) % 2 = 1)).mpr
    ⟨cycleValue (v ++ u), by omega, affineWord_prefix_of_integral_root u v hd hi⟩

theorem double_two_residue (v : List ℕ) (ha : ∀ a ∈ [2,2] ++ v, 0 < a)
    (hd : 0 < cycleDenominator ([2,2] ++ v)) (hi : (cycleRoot ([2,2] ++ v)).den = 1) :
    cycleValue ([2,2] ++ v) % 32 = 1 := by
  have h := prefix_dvd [2,2] v ha hd hi
  change (32 : ℤ) ∣ 7 * (cycleValue ([2,2] ++ v) : ℤ) - 7 at h
  omega

/-- The signed discrepancy in a prefix comparison is the full denominator
times the prefix numerator, including for nonintegral rational candidates. -/
theorem prefix_gap (u v : List ℕ) (hd : 0 < cycleDenominator (u ++ v)) :
    2^u.sum * wordNumerator (v ++ u) =
      3^u.length * wordNumerator (u ++ v) + cycleDenominatorNat (u ++ v) * wordNumerator u := by
  rw [wordNumerator_append, wordNumerator_append]
  calc
    _ = 2^(u ++ v).sum * wordNumerator u +
        2^u.sum * 3^u.length * wordNumerator v := by rw [List.sum_append, pow_add]; ring
    _ = _ := by
      rw [← cycleDenominatorNat_add _ hd, List.length_append, pow_add]
      ring

/-- The ratio of the rotated numerator to the initial one is between
3^|u| / 2^sum(u) and 2^sum(v) / 3^|v|. Both bounds are sharp at empty blocks. -/
theorem sandwich (u v : List ℕ) (hd : 0 < cycleDenominator (u ++ v)) :
    3^u.length * wordNumerator (u ++ v) ≤ 2^u.sum * wordNumerator (v ++ u) ∧
    3^v.length * wordNumerator (v ++ u) ≤ 2^v.sum * wordNumerator (u ++ v) := by
  have hr : 0 < cycleDenominator (v ++ u) := by
    simpa only [cycleDenominator, List.sum_append, List.length_append,
      add_comm v.sum u.sum, add_comm v.length u.length] using hd
  constructor
  · rw [prefix_gap u v hd]; exact Nat.le_add_right _ _
  · rw [prefix_gap v u hr]; exact Nat.le_add_right _ _

theorem strict_prefix (u v : List ℕ) (hd : 0 < cycleDenominator (u ++ v)) (hu : u ≠ []) :
    3^u.length * wordNumerator (u ++ v) < 2^u.sum * wordNumerator (v ++ u) := by
  rw [prefix_gap u v hd]
  have hcast := cycleDenominatorNat_cast _ hd
  have hD : 0 < cycleDenominatorNat (u ++ v) := by omega
  exact Nat.lt_add_of_pos_right (Nat.mul_pos hD (wordNumerator_pos hu))

/-- A rational lower bound for the average letter, before any integrality test. -/
theorem density {w : List ℕ} (hd : 0 < cycleDenominator w) :
    19 * w.length < 12 * w.sum := by
  have h : (3 : ℕ)^w.length < 2^w.sum := by exact_mod_cast (sub_pos.mp hd)
  have e : (2 : ℕ)^(19*w.length) < 2^(12*w.sum) := by
    calc
      _ = (2^19 : ℕ)^w.length := pow_mul _ _ _
      _ ≤ (3^12 : ℕ)^w.length := Nat.pow_le_pow_left (by decide) _
      _ = (3^w.length : ℕ)^12 := by rw [← pow_mul, ← pow_mul, mul_comm 12]
      _ < (2^w.sum : ℕ)^12 := Nat.pow_lt_pow_left h (by decide)
      _ = _ := by rw [← pow_mul, mul_comm 12]
  by_contra! hle
  exact (not_lt_of_ge (Nat.pow_le_pow_right (by decide : 0 < 2) hle)) e

theorem all_one_impossible {w : List ℕ} (ha : ∀ a ∈ w, a = 1) :
    ¬ 0 < cycleDenominator w := by
  intro hd
  have h : w.sum = w.length := by
    clear hd
    induction w with
    | nil => rfl
    | cons a w ih =>
      have e := ih (fun b hb => ha b (List.mem_cons_of_mem _ hb))
      have h1 := ha a (by simp)
      rw [List.sum_cons, List.length_cons, e, h1, add_comm]
  have := density hd
  omega

private theorem floor_sum (w : List ℕ) (ha : ∀ a ∈ w, 2 ≤ a) :
    2*w.length ≤ w.sum ∧ (w.sum ≤ 2*w.length → ∀ a ∈ w, a = 2) := by
  induction w with
  | nil => simp
  | cons a w ih =>
    obtain ⟨lo, eq⟩ := ih (fun b hb => ha b (List.mem_cons_of_mem _ hb))
    have h := ha a (by simp)
    rw [List.sum_cons, List.length_cons]
    refine ⟨by omega, fun he b hb => ?_⟩
    rcases List.mem_cons.mp hb with rfl | hb
    · omega
    · exact eq (by omega) b hb

theorem no_one {w : List ℕ} (ha : ∀ a ∈ w, 2 ≤ a)
    (hd : 0 < cycleDenominator w) (hi : (cycleRoot w).den = 1) :
    cycleRoot w = 1 ∧ ∀ a ∈ w, a = 2 := by
  have r : cycleRoot w = 1 := by
    by_contra h
    have lo := (floor_sum w ha).1
    have lt := (cycleWord_sum_range_of_nontrivial_integral_root hd hi h).2
    omega
  have h := affineWord_mul_bound (affineWord_of_integral_root hd hi) (cycleValue_pos hd hi)
  have hle : 2^w.sum ≤ (4 : ℕ)^w.length :=
    le_of_mul_le_mul_right h (cycleValue_pos hd hi)
  have hs : w.sum ≤ 2*w.length := by
    by_contra! hs
    have e := Nat.pow_lt_pow_right (by decide : 1 < 2) hs
    rw [pow_mul] at e
    exact (not_lt_of_ge hle) e
  exact ⟨r, (floor_sum w ha).2 hs⟩

theorem two_letter_sum {c : ℕ} (hc : 2 ≤ c) (w : List ℕ)
    (ha : ∀ a ∈ w, a = 1 ∨ a = c) :
    w.sum = w.length + (c-1) * w.count c := by
  induction w with
  | nil => simp
  | cons a w ih =>
    have h := ih (fun b hb => ha b (List.mem_cons_of_mem _ hb))
    rcases ha a (by simp) with rfl | rfl
    · have hne : (1 : ℕ) ≠ c := by omega
      simp only [List.sum_cons, List.length_cons, List.count_cons, beq_iff_eq,
        hne, ite_false, Nat.add_zero]
      omega
    · simp only [List.sum_cons, List.length_cons, List.count_cons, beq_self_eq_true,
        ite_true, Nat.mul_add, Nat.mul_one]
      omega

theorem proportions {c : ℕ} (hc : 2 ≤ c) {w : List ℕ}
    (ha : ∀ a ∈ w, a = 1 ∨ a = c) (hd : 0 < cycleDenominator w)
    (hi : (cycleRoot w).den = 1) (hne : cycleRoot w ≠ 1) :
    7*w.length < 12*((c-1)*w.count c) ∧ (c-1)*w.count c < w.length := by
  have := density hd
  have eq := two_letter_sum hc w ha
  have lt := (cycleWord_sum_range_of_nontrivial_integral_root hd hi hne).2
  omega

def mark (a : ℕ) : ℕ := if a = 2 then 1 else 0

/-- Count each edge starting at a letter of w, with b following the last letter. -/
def pairs (b : ℕ) : List ℕ → ℕ
  | [] => 0
  | a :: w => mark a * mark (w.headD b) + pairs b w

private theorem pair_bound (b : ℕ) (w : List ℕ) (ha : ∀ a ∈ w, a = 1 ∨ a = 2) :
    2*w.sum + mark b ≤ 3*w.length + pairs b w + mark (w.headD b) := by
  induction w with
  | nil => simp [pairs]
  | cons a w ih =>
    have h := ih (fun x hx => ha x (List.mem_cons_of_mem _ hx))
    have e : mark (w.headD b) ≤ 1 := by unfold mark; split <;> decide
    rcases ha a (by simp) with rfl | rfl <;>
      simp only [List.sum_cons, List.length_cons, pairs, List.headD_cons,
        show mark 1 = 0 by decide, show mark 2 = 1 by decide, zero_mul, one_mul] <;> omega

/-- More than one sixth of all cyclic edges are 22. This already holds
for rational candidates, so integrality is a separate constraint. -/
theorem forced_pairs {w : List ℕ} (ha : ∀ a ∈ w, a = 1 ∨ a = 2)
    (hd : 0 < cycleDenominator w) : w.length < 6 * pairs (w.headD 0) w := by
  have h := pair_bound (w.headD 0) w ha
  have e : w.headD (w.headD 0) = w.headD 0 := by cases w <;> rfl
  rw [e] at h
  have := density hd
  omega

/-- The exact remaining test applies in particular to every two-letter word.
A positive rational candidate alone does not give an integer cycle. -/
theorem obstruction {w : List ℕ} (ha : ∀ a ∈ w, 0 < a) (hd : 0 < cycleDenominator w) :
    (∃ x : ℕ, 1 < x ∧ x % 2 = 1 ∧ AffineWord w x x) ↔
    cycleDenominatorNat w ∣ wordNumerator w ∧ wordNumerator w ≠ cycleDenominatorNat w := by
  have hcast := cycleDenominatorNat_cast w hd
  have pos : 0 < cycleDenominatorNat w := by omega
  constructor
  · rintro ⟨x, hx, _, h⟩
    have he := affineWord_formula h
    rw [← cycleDenominatorNat_add _ hd, add_mul] at he
    have eq : cycleDenominatorNat w * x = wordNumerator w := by omega
    have gt := Nat.mul_lt_mul_of_pos_left hx pos
    rw [Nat.mul_one, eq] at gt
    exact ⟨⟨x, eq.symm⟩, gt.ne'⟩
  · rintro ⟨dv, ne⟩
    have hi := (cycleRoot_den_eq_one_iff_dvd w hd).mpr dv
    have hx := cycleValue_pos hd hi
    have ho := cycleValue_not_even hd hi ha
    rw [Nat.even_iff] at ho
    have h1 : cycleValue w ≠ 1 := by
      intro e
      have he : cycleValue w * cycleDenominatorNat w = wordNumerator w :=
        Nat.div_mul_cancel dv
      rw [e, one_mul] at he
      exact ne he.symm
    exact ⟨cycleValue w, by omega, by omega, affineWord_of_integral_root hd hi⟩

end CollatzConjecture.CycleBlockFrontier
