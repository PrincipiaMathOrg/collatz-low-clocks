import Mathlib

/-!
# Four normalized periodic cuts

Each cut can select any of three pivots and either argument of the pivot maximum.
After multiplication by 24 this gives six integral linear rows per cut. Thirteen
nonnegative weight vectors suffice to certify both bounds below. The finite
check tests the weighted columns on all 6^4 choices. The proof over the reals
then applies the two sum bounds and the inequalities 5 pᵢ ≤ 8 qᵢ.
-/

namespace CollatzConjecture.FourPeriodicCuts

open scoped BigOperators

/-- Offsets 0, 1, 2 designate the next, second and third stretches in cyclic order. -/
def pivot (i : Fin 4) (o : Fin 3) : Fin 4 := i + ⟨o.val + 1, by omega⟩

private def earlier (i j : Fin 4) (o : Fin 3) : Bool :=
  decide (0 < (j-i).val ∧ (j-i).val < o.val+1)

private def later (i j : Fin 4) (o : Fin 3) : Bool :=
  decide (o.val+1 < (j-i).val)

/-- The normalized contribution before charging the gaps, with three copies per stretch. -/
noncomputable def cutCost (p q : Fin 4 → ℝ) (i : Fin 4) (o : Fin 3) : ℝ :=
  let l := pivot i o
  (∑ j, if earlier i j o then q j else 0) +
  (∑ j, if later i j o then p j else 0) +
  max (p l) (q l) + (q i + 3*p i/8 + (q l + 3*p l/8) - max (p l) (q l))/3

-- Label 2o chooses p at the pivot, and 2o+1 chooses q.
private def offset (s : Fin 6) : Fin 3 := ⟨s.val/2, by omega⟩
private def evenLabel (s : Fin 6) : Bool := s.val % 2 == 0
private def pEntry (i : Fin 4) (s : Fin 6) (j : Fin 4) : Nat :=
  let o := offset s
  let l := pivot i o
  (if later i j o then 24 else 0) + (if i=j then 3 else 0) +
  (if l=j then (if evenLabel s then 19 else 3) else 0)
private def qEntry (i : Fin 4) (s : Fin 6) (j : Fin 4) : Nat :=
  let o := offset s
  let l := pivot i o
  (if earlier i j o then 24 else 0) + (if i=j then 8 else 0) +
  (if l=j then (if evenLabel s then 8 else 24) else 0)

private abbrev Labels := Fin 4 → Fin 6
private def total (v : Fin 4 → Nat) := v 0 + v 1 + v 2 + v 3
private def biggest (v : Fin 4 → Nat) := max (max (v 0) (v 1)) (max (v 2) (v 3))
/-- The three offsets charge the adjacent powers according to their position
before or after the selected template. This form has no finite sums. -/
theorem cutCost_eq (p q : Fin 4 → ℝ) (i : Fin 4) (o : Fin 3) :
    cutCost p q i o =
      (match o.val with
       | 0 => p (i+2) + p (i+3)
       | 1 => q (i+1) + p (i+3)
       | _ => q (i+1) + q (i+2)) +
      max (p (pivot i o)) (q (pivot i o)) +
      (q i + 3*p i/8 + (q (pivot i o) + 3*p (pivot i o)/8) -
          max (p (pivot i o)) (q (pivot i o)))/3 := by
  unfold cutCost
  fin_cases i <;> fin_cases o <;>
    norm_num [Fin.sum_univ_four, earlier, later, Fin.val_sub] <;> ring

/-- A pool of simultaneous dual weights; each row covers multiple choices of cut maxima. -/
private def candidates : Array (Fin 4 → Nat) := #[
  ![1, 1, 1, 1],
  ![973, 1594, 3034, 2224],
  ![3034, 2224, 973, 1594],
  ![1888, 2656, 2224, 973],
  ![2224, 973, 1888, 2656],
  ![797, 2048, 896, 392],
  ![896, 392, 797, 2048],
  ![392, 797, 2048, 896],
  ![2048, 896, 392, 797],
  ![1, 3, 4, 2],
  ![4, 2, 1, 3],
  ![2, 1, 3, 4],
  ![3, 4, 2, 1]]

/-- Each hexadecimal digit selects a weight vector. The first two labels select
the word; the remaining two select the digit, starting at the units place. -/
private def selectors : Array Nat := #[
  0x177930033330033330000000000000000000, 0x011000000330000330000000000000400000, 0x000000000220000220000000000000400000,
  0x000000000222000222000222000222000000, 0x000330003cc2003cc2000222000222000000, 0x0335535555555555550035cc0005c2000330,
  0x177991199330033330011000011000111000, 0x177900019000000000000000000000b11000, 0x111000000000000000000000000000611000,
  0x011000000000000000000002000002000000, 0x011000000330000330000002000002000000, 0x033330033553033553000330000000000000,
  0x177771199330033330011000011000b11000, 0x177100019000000000000000400000b11000, 0x111000000000000000000000400000611000,
  0x011000000000000000000002000002400000, 0x011000000000000000000002000002000000, 0x033330033330033330000000000000000000,
  0x177100019000000000000000400000611000, 0x1110001000001000004000046400046b1144, 0x1110001000001000004000046400046b1144,
  0x000000000000000000400004400004640004, 0x000000000000000000400004400004600004, 0x000000000220000220000000000000600000,
  0x177000000000000000000000400000611000, 0x1110001000001000004000046400046b1144, 0x1110001000001000004000046400046b1144,
  0x00000000000000000a4000aa4000aa640004, 0x00000000000000000240002a40002a600004, 0x000000000220000220000002000002600000,
  0x077000000000000000000002000002400000, 0x00000000000000000040000840000a640004, 0x0000000000000000024000284000aa64000a,
  0x000008000228000228422288422288400028, 0x000008000228000228422288422288400028, 0x000000000222000222000222000222000002]

private def key (s : Labels) : Nat :=
  ((s 0).val * 6 + (s 1).val) * 36 + (s 2).val * 6 + (s 3).val
private def weight (s : Labels) (i : Fin 4) : Nat :=
  let k := key s
  let id := selectors[k / 36]! / 16^(k % 36) % 16
  candidates[id]! i

private def columnP (s : Labels) (j : Fin 4) :=
  total fun i => weight s i * pEntry i (s i) j
private def columnQ (s : Labels) (j : Fin 4) :=
  total fun i => weight s i * qEntry i (s i) j
private def mass (s : Labels) := total (weight s)
private def qCap (s : Labels) := biggest (columnQ s)
private def pCap (s : Labels) :=
  (biggest fun j => 8*columnP s j + 5*columnQ s j) - 5*qCap s

-- Write w for the total weight, b for the largest weighted q-column and k
-- for the extra p coefficient after using 8q ≥ 5p. If f and g are zero the
-- cost is at most (k+8b)/(192w). Otherwise the two gap terms cost at most
-- (192w−8b)₊ f and (72w−k)₊ g in the same units. Here g ≤ 8f/5, f ≤ 1/150.
private def valid (s : Labels) : Bool :=
  let w := mass s
  let k := pCap s
  let b := qCap s
  decide (0 < w ∧ (k+8*b)*99192 ≤ 192*w*98839 ∧
    (750*(k+8*b) + 5*(192*w-8*b) + 8*(72*w-k)) * 37197000 ≤
    750*192*w*37195697)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
private theorem allDigits (a b : Fin 6) : ∀ c d : Fin 6, valid ![a,b,c,d] = true := by
  fin_cases a <;> fin_cases b <;> decide +kernel

private theorem total_cast (v : Fin 4 → Nat) : (total v : ℝ) = ∑ j, (v j : ℝ) := by
  simp [total, Fin.sum_univ_four]

private theorem le_biggest (v : Fin 4 → Nat) (j : Fin 4) : v j ≤ biggest v := by
  fin_cases j <;> simp [biggest, le_max_iff]

private theorem mask_sum (v : Fin 4 → ℝ) (mask : Fin 4 → Bool) (n : Nat) :
    ∑ j, ((if mask j then n else 0 : Nat) : ℝ) * v j =
    (n : ℝ) * ∑ j, if mask j then v j else 0 := by
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  by_cases h : mask j <;> simp [h]

private theorem point_sum (v : Fin 4 → ℝ) (k : Fin 4) (n : Nat) :
    ∑ j, ((if k=j then n else 0 : Nat) : ℝ) * v j = (n : ℝ)*v k := by
  simp [apply_ite, ite_mul]

private noncomputable def rowValue (p q : Fin 4 → ℝ) (i : Fin 4) (s : Fin 6) : ℝ :=
  ∑ j, ((pEntry i s j : ℝ)*p j + (qEntry i s j : ℝ)*q j)

private theorem eval_row (p q : Fin 4 → ℝ) (i : Fin 4) (s : Fin 6) :
    rowValue p q i s =
      24*(∑ j, if earlier i j (offset s) then q j else 0) +
      24*(∑ j, if later i j (offset s) then p j else 0) +
      3*p i + 8*q i +
      ((if evenLabel s then 19 else 3 : Nat) : ℝ)*p (pivot i (offset s)) +
      ((if evenLabel s then 8 else 24 : Nat) : ℝ)*q (pivot i (offset s)) := by
  simp only [rowValue, pEntry, qEntry, Nat.cast_add, add_mul, Finset.sum_add_distrib,
    point_sum, mask_sum]
  push_cast
  ring

private theorem choose_row (p q : Fin 4 → ℝ) (i : Fin 4) (o : Fin 3) :
    ∃ s : Fin 6, rowValue p q i s = 24 * cutCost p q i o := by
  by_cases h : q (pivot i o) ≤ p (pivot i o)
  · let s : Fin 6 := ⟨2*o.val, by omega⟩
    refine ⟨s, ?_⟩
    have ho : offset s = o := Fin.ext (by dsimp [offset, s]; omega)
    have he : evenLabel s = true := by simp [evenLabel, s]
    rw [eval_row, ho, he]
    simp only [cutCost, max_eq_left h, ↓reduceIte]
    push_cast
    ring
  · let s : Fin 6 := ⟨2*o.val+1, by omega⟩
    refine ⟨s, ?_⟩
    have ho : offset s = o := Fin.ext (by dsimp [offset, s]; omega)
    have he : evenLabel s = false := by simp [evenLabel, s]
    rw [eval_row, ho, he]
    have hh : p (pivot i o) ≤ q (pivot i o) := le_of_not_ge h
    simp only [cutCost, ↓reduceIte, Bool.false_eq_true]
    push_cast
    simp only [max_eq_right hh]
    ring

private theorem sum_rows (p q : Fin 4 → ℝ) (s : Labels) :
    ∑ i, (weight s i : ℝ)*rowValue p q i (s i) =
    ∑ j, ((columnP s j : ℝ)*p j + (columnQ s j : ℝ)*q j) := by
  simp only [rowValue, columnP, columnQ, total_cast, Nat.cast_mul,
    Finset.mul_sum, Finset.sum_mul, mul_add, mul_assoc]
  rw [Finset.sum_comm]
  simp only [Finset.sum_add_distrib]

private theorem weighted_bound (p q : Fin 4 → ℝ) (f g : ℝ)
    (hp : ∀ j, 0 ≤ p j) (hf : 0 ≤ f) (hg : 0 ≤ g)
    (hr : ∀ j, 5*p j/8 ≤ q j) (hs : (∑ j, p j)+g ≤ 1)
    (ht : (∑ j, q j)+f ≤ 1) (hl : f ≤ 1/150) (hu : g ≤ 8*f/5)
    (s : Labels) (hc : valid s = true) :
    0 < mass s ∧
    (∑ i, (weight s i : ℝ)*rowValue p q i (s i)) +
        (mass s : ℝ)*(24*f+9*g) ≤ (mass s : ℝ)*24*(37195697/37197000) ∧
    (∑ i, (weight s i : ℝ)*rowValue p q i (s i)) ≤ (mass s : ℝ)*24*(98839/99192) := by
  simp only [valid, decide_eq_true_eq] at hc
  refine ⟨hc.1, ?_⟩
  let k := pCap s
  let b := qCap s
  let w := mass s
  let a := 192*w-8*b
  let d := 72*w-k
  have col (j : Fin 4) :
      8*((columnP s j : ℝ)*p j + (columnQ s j : ℝ)*q j) ≤
      (k : ℝ)*p j + 8*(b : ℝ)*q j := by
    have hqN : columnQ s j ≤ b := le_biggest _ _
    have hqR : (columnQ s j : ℝ) ≤ (b : ℝ) := by exact_mod_cast hqN
    have hN := le_biggest (fun l => 8*columnP s l + 5*columnQ s l) j
    have hN' : 8*columnP s j + 5*columnQ s j ≤ k+5*b := by
      dsimp only [k, pCap, b]
      omega
    have hR : 8*(columnP s j : ℝ) + 5*(columnQ s j : ℝ) ≤ (k : ℝ)+5*(b : ℝ) := by
      exact_mod_cast hN'
    nlinarith only [mul_nonneg (sub_nonneg.mpr hR) (hp j),
      mul_nonneg (sub_nonneg.mpr hqR) (show 0 ≤ 8*q j - 5*p j by linarith [hr j])]
  have sumCol := Finset.sum_le_sum (s := Finset.univ) (fun j _ => col j)
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at sumCol
  have hk : 0 ≤ (k : ℝ) := by positivity
  have hb : 0 ≤ 8*(b : ℝ) := by positivity
  have hfN : 192*w ≤ a+8*b := by dsimp [a]; omega
  have hgN : 72*w ≤ d+k := by dsimp [d]; omega
  have hfR : 192*(w : ℝ) ≤ (a : ℝ)+8*(b : ℝ) := by exact_mod_cast hfN
  have hgR : 72*(w : ℝ) ≤ (d : ℝ)+(k : ℝ) := by exact_mod_cast hgN
  have hh := hc.2.2
  have hn : (750*((k : ℝ)+8*(b : ℝ)) + 5*(a : ℝ) + 8*(d : ℝ))*37197000 ≤
      750*192*(w : ℝ)*37195697 := by exact_mod_cast hh
  have ha : 0 ≤ (a : ℝ) := by positivity
  have hd : 0 ≤ (d : ℝ) := by positivity
  rw [sum_rows]
  simp only [Finset.sum_add_distrib]
  constructor
  swap
  · have hn0 : ((k : ℝ)+8*(b : ℝ))*99192 ≤ 192*(w : ℝ)*98839 := by
      exact_mod_cast hc.2.1
    change _ ≤ (w : ℝ)*24*(98839/99192)
    have hsp : (∑ j, p j) ≤ 1 := by linarith
    have htq : (∑ j, q j) ≤ 1 := by linarith
    linarith only [sumCol, hn0, mul_le_mul_of_nonneg_left hsp hk,
      mul_le_mul_of_nonneg_left htq hb]
  change _ + (w : ℝ)*(24*f + 9*g) ≤ (w : ℝ)*24*(37195697/37197000)
  linarith only [sumCol, hn, mul_le_mul_of_nonneg_left hs hk,
    mul_le_mul_of_nonneg_left ht hb, mul_le_mul_of_nonneg_right hfR hf,
    mul_le_mul_of_nonneg_right hgR hg, mul_le_mul_of_nonneg_left hu hd,
    mul_le_mul_of_nonneg_left hl (add_nonneg ha (mul_nonneg (by norm_num : (0:ℝ) ≤ 8/5) hd))]


private theorem all_valid (s : Labels) : valid s = true := by
  have he : ![s 0,s 1,s 2,s 3] = s := by ext i; fin_cases i <;> rfl
  rw [← he]
  exact allDigits _ _ _ _

private theorem one_cut (p q : Fin 4 → ℝ) (f g t : ℝ)
    (hw : ∀ s : Labels, 0 < mass s ∧
       (∑ i, (weight s i : ℝ)*rowValue p q i (s i)) +
         (mass s : ℝ)*(24*f+9*g) ≤ (mass s : ℝ)*24*t) :
    ∃ i, ∀ o, f + 3*g/8 + cutCost p q i o ≤ t := by
  classical
  by_contra! h
  choose o ho using h
  choose s hrow using fun i => choose_row p q i (o i)
  obtain ⟨hpos, upper⟩ := hw s
  obtain ⟨j, hj⟩ : ∃ j, 0 < weight s j := by
    by_contra! hz
    simp [mass, total, show ∀ i, weight s i = 0 from fun i => Nat.eq_zero_of_le_zero (hz i)] at hpos
  have hstrict i : 24*t < 24*f+9*g+rowValue p q i (s i) := by
    rw [hrow i]
    linarith [ho i]
  have lower := Finset.sum_lt_sum (s := Finset.univ)
    (fun i _ => mul_le_mul_of_nonneg_left (hstrict i).le (Nat.cast_nonneg (weight s i)))
    ⟨j, Finset.mem_univ j, mul_lt_mul_of_pos_left (hstrict j) (by exact_mod_cast hj)⟩
  simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, ← total_cast] at lower
  dsimp [mass] at upper
  linarith

/-- If the gaps use at most one halving in 150, one cyclic cut bounds
all three possible locations of the largest template contribution. -/
theorem normalized_four_cut_bound (p q : Fin 4 → ℝ) (f g : ℝ)
    (hp : ∀ j, 0 ≤ p j) (_hq : ∀ j, 0 ≤ q j) (hf : 0 ≤ f) (hg : 0 ≤ g)
    (hr : ∀ j, 5*p j/8 ≤ q j) (hs : (∑ j, p j)+g ≤ 1)
    (ht : (∑ j, q j)+f ≤ 1) (hl : f ≤ 1/150) (hu : g ≤ 8*f/5) :
    ∃ i, ∀ o, f + 3*g/8 + cutCost p q i o ≤ 37195697/37197000 := by
  apply one_cut
  intro s
  obtain ⟨hw, hc, _⟩ := weighted_bound p q f g hp hf hg hr hs ht hl hu s (all_valid s)
  exact ⟨hw, hc⟩

/-- With no gap charge the same integer duals certify the sharper cut bound. -/
theorem normalized_four_cut_bound_no_gaps (p q : Fin 4 → ℝ)
    (hp : ∀ j, 0 ≤ p j) (hr : ∀ j, 5*p j/8 ≤ q j)
    (hs : (∑ j, p j) ≤ 1) (ht : (∑ j, q j) ≤ 1) :
    ∃ i, ∀ o, cutCost p q i o ≤ 98839/99192 := by
  simpa using one_cut p q 0 0 (98839/99192) (by
    intro s
    obtain ⟨hw, _, hc⟩ := weighted_bound p q 0 0 hp (by norm_num) (by norm_num) hr
      (by simpa using hs) (by simpa using ht) (by norm_num) (by norm_num) s (all_valid s)
    exact ⟨hw, by simpa using hc⟩)

end CollatzConjecture.FourPeriodicCuts

#print axioms CollatzConjecture.FourPeriodicCuts.normalized_four_cut_bound
#print axioms CollatzConjecture.FourPeriodicCuts.normalized_four_cut_bound_no_gaps
