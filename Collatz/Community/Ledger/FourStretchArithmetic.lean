import Collatz.Community.Ledger.FourStretchFinal

/-!
# A sharper normalized four-cut estimate

Using `63/100 ≤ log₃ 2` gives an upper bound of `37/100` for the
extra template cost per unit of normalized odd mass. There are three pivots
and two possible maxima at each of four cuts. For each choice, a stored vector
of four nonnegative integer weights gives a simultaneous linear certificate.
The kernel checks every column at every choice.
-/

namespace CollatzConjecture.FourPeriodicCuts

open scoped BigOperators

private def earlier (i j : Fin 4) (o : Fin 3) : Bool :=
  decide (0 < (j-i).val ∧ (j-i).val < o.val+1)

private def later (i j : Fin 4) (o : Fin 3) : Bool :=
  decide (o.val+1 < (j-i).val)

/-- The normalized contribution before charging the gaps, with three copies per stretch. -/
noncomputable def cutCost63 (p q : Fin 4 → ℝ) (i : Fin 4) (o : Fin 3) : ℝ :=
  let l := pivot i o
  (∑ j, if earlier i j o then q j else 0) +
  (∑ j, if later i j o then p j else 0) +
  max (p l) (q l) + (q i + 37*p i/100 + (q l + 37*p l/100) - max (p l) (q l))/3

-- Label 2o chooses p at the pivot, and 2o+1 chooses q.
private def offset (s : Fin 6) : Fin 3 := ⟨s.val/2, by omega⟩
private def evenLabel (s : Fin 6) : Bool := s.val % 2 == 0
private def pEntry (i : Fin 4) (s : Fin 6) (j : Fin 4) : Nat :=
  let o := offset s
  let l := pivot i o
  (if later i j o then 300 else 0) + (if i=j then 37 else 0) +
  (if l=j then (if evenLabel s then 237 else 37) else 0)
private def qEntry (i : Fin 4) (s : Fin 6) (j : Fin 4) : Nat :=
  let o := offset s
  let l := pivot i o
  (if earlier i j o then 300 else 0) + (if i=j then 100 else 0) +
  (if l=j then (if evenLabel s then 100 else 300) else 0)

private abbrev Labels := Fin 4 → Fin 6
private def total (v : Fin 4 → Nat) := v 0 + v 1 + v 2 + v 3
private def biggest (v : Fin 4 → Nat) := max (max (v 0) (v 1)) (max (v 2) (v 3))
/-- The three offsets charge the adjacent powers according to their position
before or after the selected template. This form has no finite sums. -/
theorem cutCost63_eq (p q : Fin 4 → ℝ) (i : Fin 4) (o : Fin 3) :
    cutCost63 p q i o =
      (match o.val with
       | 0 => p (i+2) + p (i+3)
       | 1 => q (i+1) + p (i+3)
       | _ => q (i+1) + q (i+2)) +
      max (p (pivot i o)) (q (pivot i o)) +
      (q i + 37*p i/100 + (q (pivot i o) + 37*p (pivot i o)/100) -
          max (p (pivot i o)) (q (pivot i o)))/3 := by
  unfold cutCost63
  fin_cases i <;> fin_cases o <;>
    norm_num [Fin.sum_univ_four, earlier, later, Fin.val_sub] <;>
    (try simp (config := {decide := true})) <;> first | rfl | exact add_comm _ _ | ring

/-- A pool of simultaneous dual weights; each row covers multiple choices of cut maxima. -/
private def candidates : Array (Fin 4 → Nat) := #[
  ![1, 1, 1, 1],
  ![13, 20, 39, 28],
  ![39, 28, 13, 20],
  ![2357, 3885, 2601, 1157],
  ![2601, 1157, 2357, 3885],
  ![1, 4, 4, 2],
  ![4, 2, 1, 4],
  ![973, 1927, 4914, 2187],
  ![4914, 2187, 973, 1927],
  ![1927, 4914, 2187, 973],
  ![2187, 973, 1927, 4914],
  ![1, 1, 2, 2],
  ![2, 2, 1, 1]]

/-- Each hexadecimal digit selects a weight vector. The first two labels select
the word; the remaining two select the digit, starting at the units place. -/
private def selectors : Array Nat := #[
  0x177550033330033330000000000000000000, 0x0110000005500005c0000000000000400000, 0x000000000220000220000000000000400000,
  0x000000000222000222000222000222000000, 0x0003300033320033c2000222000222000000, 0x03333399999999999900333c000332000330,
  0x177551155530055330011000011000111000, 0x177500015000000000000000000000411000, 0x111000000000000000000000000000411000,
  0x011000000000000000000002000002000000, 0x0110000003300003c0000002000002000000, 0x033330033333033333000330000000000000,
  0x177551155530055330011000011000b11000, 0x177100015000000000000000400000411000, 0x111000000000000000000000400000411000,
  0x011000000000000000000002000002400000, 0x011000000000000000000002000002000000, 0x033330033330033330000000000000000000,
  0x177100015000000000000000400000a11000, 0x1110001000001000004000044b0004ab11b4, 0x111000100000100000400004440004a41164,
  0x000000000000000000400006400006a40004, 0x000000000000000000400006400006a00004, 0x000000000220000220000000000000a00000,
  0x177000000000000000000000400000a11000, 0x111000100000100000400004440004a41164, 0x111000100000100000400006440006a41164,
  0x000000000000000006400066400066a40004, 0x000000000000000002400026400026a00004, 0x000000000220000220000002000002a00000,
  0x077000000000000000000002000002400000, 0x000000000000000000400006400006440006, 0x000000000000000002400026400066440006,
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
  (biggest fun j => 100*columnP s j + 63*columnQ s j) - 63*qCap s

-- In units of 30000 times the total weight, the base cost is k+100b.
-- The positive remainders multiply f and g, where 63g ≤ 100f and 150f ≤ 1.
private def valid (s : Labels) : Bool :=
  let w := mass s
  let k := pCap s
  let b := qCap s
  decide (0 < w ∧
    (9450*(k+100*b) + 63*(30000*w-100*b) + 100*(11100*w-k)) * 625 ≤
    9450*30000*w*624)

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
      300*(∑ j, if earlier i j (offset s) then q j else 0) +
      300*(∑ j, if later i j (offset s) then p j else 0) +
      37*p i + 100*q i +
      ((if evenLabel s then 237 else 37 : Nat) : ℝ)*p (pivot i (offset s)) +
      ((if evenLabel s then 100 else 300 : Nat) : ℝ)*q (pivot i (offset s)) := by
  simp only [rowValue, pEntry, qEntry, Nat.cast_add, add_mul, Finset.sum_add_distrib,
    point_sum, mask_sum]
  push_cast
  ring

private theorem choose_row (p q : Fin 4 → ℝ) (i : Fin 4) (o : Fin 3) :
    ∃ s : Fin 6, rowValue p q i s = 300 * cutCost63 p q i o := by
  by_cases h : q (pivot i o) ≤ p (pivot i o)
  · let s : Fin 6 := ⟨2*o.val, by omega⟩
    refine ⟨s, ?_⟩
    have ho : offset s = o := Fin.ext (by dsimp [offset, s]; omega)
    have he : evenLabel s = true := by simp [evenLabel, s]
    rw [eval_row, ho, he]
    simp only [cutCost63, max_eq_left h, ↓reduceIte]
    push_cast
    ring
  · let s : Fin 6 := ⟨2*o.val+1, by omega⟩
    refine ⟨s, ?_⟩
    have ho : offset s = o := Fin.ext (by dsimp [offset, s]; omega)
    have he : evenLabel s = false := by simp [evenLabel, s]
    rw [eval_row, ho, he]
    have hh : p (pivot i o) ≤ q (pivot i o) := le_of_not_ge h
    simp only [cutCost63, ↓reduceIte, Bool.false_eq_true]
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

set_option maxHeartbeats 1500000 in
private theorem weighted_bound (p q : Fin 4 → ℝ) (f g : ℝ)
    (hp : ∀ j, 0 ≤ p j) (hf : 0 ≤ f) (hg : 0 ≤ g)
    (hr : ∀ j, 63*p j/100 ≤ q j) (hs : (∑ j, p j)+g ≤ 1)
    (ht : (∑ j, q j)+f ≤ 1) (hl : f ≤ 1/150) (hu : g ≤ 100*f/63)
    (s : Labels) (hc : valid s = true) :
    0 < mass s ∧
    (∑ i, (weight s i : ℝ)*rowValue p q i (s i)) +
        (mass s : ℝ)*(300*f+111*g) ≤ (mass s : ℝ)*300*(624/625) := by
  simp only [valid, decide_eq_true_eq] at hc
  refine ⟨hc.1, ?_⟩
  let k := pCap s
  let b := qCap s
  let w := mass s
  let a := 30000*w-100*b
  let d := 11100*w-k
  have col (j : Fin 4) :
      100*((columnP s j : ℝ)*p j + (columnQ s j : ℝ)*q j) ≤
      (k : ℝ)*p j + 100*(b : ℝ)*q j := by
    have hqN : columnQ s j ≤ b := le_biggest _ _
    have hqR : (columnQ s j : ℝ) ≤ (b : ℝ) := by exact_mod_cast hqN
    have hN := le_biggest (fun l => 100*columnP s l + 63*columnQ s l) j
    have hN' : 100*columnP s j + 63*columnQ s j ≤ k+63*b := by
      dsimp only [k, pCap, b]
      omega
    have hR : 100*(columnP s j : ℝ) + 63*(columnQ s j : ℝ) ≤ (k : ℝ)+63*(b : ℝ) := by
      exact_mod_cast hN'
    nlinarith only [mul_nonneg (sub_nonneg.mpr hR) (hp j),
      mul_nonneg (sub_nonneg.mpr hqR) (show 0 ≤ 100*q j - 63*p j by linarith [hr j])]
  have sumCol := Finset.sum_le_sum (s := Finset.univ) (fun j _ => col j)
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at sumCol
  have hk : 0 ≤ (k : ℝ) := by positivity
  have hb : 0 ≤ 100*(b : ℝ) := by positivity
  have hfN : 30000*w ≤ a+100*b := by dsimp [a]; omega
  have hgN : 11100*w ≤ d+k := by dsimp [d]; omega
  have hfR : 30000*(w : ℝ) ≤ (a : ℝ)+100*(b : ℝ) := by exact_mod_cast hfN
  have hgR : 11100*(w : ℝ) ≤ (d : ℝ)+(k : ℝ) := by exact_mod_cast hgN
  have hh := hc.2
  have hn : (9450*((k : ℝ)+100*(b : ℝ)) + 63*(a : ℝ) + 100*(d : ℝ))*625 ≤
      9450*30000*(w : ℝ)*624 := by exact_mod_cast hh
  have ha : 0 ≤ (a : ℝ) := by positivity
  have hd : 0 ≤ (d : ℝ) := by positivity
  rw [sum_rows]
  simp only [Finset.sum_add_distrib]
  change _ + (w : ℝ)*(300*f + 111*g) ≤ (w : ℝ)*300*(624/625)
  linarith only [sumCol, hn, mul_le_mul_of_nonneg_left hs hk,
    mul_le_mul_of_nonneg_left ht hb, mul_le_mul_of_nonneg_right hfR hf,
    mul_le_mul_of_nonneg_right hgR hg, mul_le_mul_of_nonneg_left hu hd,
    mul_le_mul_of_nonneg_left hl (add_nonneg ha (mul_nonneg (by norm_num : (0:ℝ) ≤ 100/63) hd))]


private theorem all_valid (s : Labels) : valid s = true := by
  have he : ![s 0,s 1,s 2,s 3] = s := by ext i; fin_cases i <;> rfl
  rw [← he]
  exact allDigits _ _ _ _

private theorem one_cut (p q : Fin 4 → ℝ) (f g t : ℝ)
    (hw : ∀ s : Labels, 0 < mass s ∧
       (∑ i, (weight s i : ℝ)*rowValue p q i (s i)) +
         (mass s : ℝ)*(300*f+111*g) ≤ (mass s : ℝ)*300*t) :
    ∃ i, ∀ o, f + 37*g/100 + cutCost63 p q i o ≤ t := by
  classical
  by_contra! h
  choose o ho using h
  choose s hrow using fun i => choose_row p q i (o i)
  obtain ⟨hpos, upper⟩ := hw s
  obtain ⟨j, hj⟩ : ∃ j, 0 < weight s j := by
    by_contra! hz
    simp [mass, total, show ∀ i, weight s i = 0 from fun i => Nat.eq_zero_of_le_zero (hz i)] at hpos
  have hstrict i : 300*t < 300*f+111*g+rowValue p q i (s i) := by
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
theorem normalized_four_cut_bound_63 (p q : Fin 4 → ℝ) (f g : ℝ)
    (hp : ∀ j, 0 ≤ p j) (_hq : ∀ j, 0 ≤ q j) (hf : 0 ≤ f) (hg : 0 ≤ g)
    (hr : ∀ j, 63*p j/100 ≤ q j) (hs : (∑ j, p j)+g ≤ 1)
    (ht : (∑ j, q j)+f ≤ 1) (hl : f ≤ 1/150) (hu : g ≤ 100*f/63) :
    ∃ i, ∀ o, f + 37*g/100 + cutCost63 p q i o ≤ 624/625 := by
  apply one_cut
  intro s
  obtain ⟨hw, hc⟩ := weighted_bound p q f g hp hf hg hr hs ht hl hu s (all_valid s)
  exact ⟨hw, hc⟩

end CollatzConjecture.FourPeriodicCuts

#print axioms CollatzConjecture.FourPeriodicCuts.normalized_four_cut_bound_63

/-! The sharper bound 63 log₂3 ≤ 100 in the four-stretch physical estimates. -/
namespace CollatzConjecture.FourStretchRefinedCosts
open ThreeStretchWords FourStretchPhysical FourStretchBudgets
open FourStretchCosts (bits p q w)
private theorem bits_mul {x y : ℕ} (hx : 0 < x) (hy : 0 < y) :
    bits (x*y) = bits x + bits y := by
  simp only [bits, Nat.cast_mul]
  exact Real.logb_mul (by exact_mod_cast hx.ne') (by exact_mod_cast hy.ne')

private theorem bits_pow (x m : ℕ) : bits (x^m) = m*bits x := by
  simp [bits, Real.logb_pow]

private theorem bits_mono {x y : ℕ} (hx : 0 < x) (h : x ≤ y) : bits x ≤ bits y :=
  Real.logb_le_logb_of_le (by norm_num) (by exact_mod_cast hx) (by exact_mod_cast h)

private theorem bits_nonneg (n : ℕ) (h : 0 < n) : 0 ≤ bits n :=
  Real.logb_nonneg (by norm_num) (by exact_mod_cast (show 1 ≤ n by omega))

private theorem p_pos (u : List ℕ) : 0 < P u := by unfold P; positivity
private theorem q_pos (u : List ℕ) : 0 < Q u := by unfold Q; positivity
private theorem m_pos (u : List ℕ) : 0 < M u := lt_of_lt_of_le (p_pos u) (le_max_left _ _)
private theorem l_pos (u : List ℕ) : 0 < L u := lt_of_lt_of_le (p_pos u) (P_le_L u)

private theorem bits_P (u : List ℕ) : bits (P u) = u.length * Real.logb 2 3 := by
  simp [P, bits, Real.logb_pow]
private theorem bits_Q (u : List ℕ) : bits (Q u) = u.sum := by
  simp [Q, bits, Real.logb_pow]

theorem log_ratio : 63 * Real.logb 2 3 ≤ 100 := by
  have h := Real.logb_le_logb_of_le (b:=2) (by norm_num) (x:=(3:ℝ)^63)
    (y:=(2:ℝ)^100) (by positivity) (by norm_num)
  simpa only [Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1:ℝ)<2), Nat.cast_ofNat,
    mul_one] using h

theorem bits_L_le (u : List ℕ) (hu : u.length ≤ u.sum) :
    bits (L u) ≤ u.sum + (37 / 100 : ℝ) * (u.length * Real.logb 2 3) := by
  have h := log_ratio
  rw [L, bits_mul (by positivity) (p_pos u), bits_pow, bits_P]
  simp only [bits, Nat.cast_ofNat, Real.logb_self_eq_one (by norm_num : (1:ℝ)<2),
    mul_one, Nat.cast_sub hu]
  nlinarith only [mul_le_mul_of_nonneg_left h (Nat.cast_nonneg u.length)]

noncomputable def s (u : List ℕ) (m : ℕ) : ℝ := q u m + (37/100:ℝ)*p u m

private theorem bits_M_weight (u : List ℕ) (m : ℕ) : m*bits (M u) = w u m := by
  unfold w p q
  rw [← bits_P, ← bits_Q]
  rcases le_total (P u) (Q u) with h|h
  · have h' := mul_le_mul_of_nonneg_left (bits_mono (p_pos u) h) (Nat.cast_nonneg m)
    rw [M, max_eq_right h, max_eq_right h']
  · have h' := mul_le_mul_of_nonneg_left (bits_mono (q_pos u) h) (Nat.cast_nonneg m)
    rw [M, max_eq_left h, max_eq_left h']

private theorem bits_L_weight (u : List ℕ) (m : ℕ) (hu : u.length ≤ u.sum) :
    m*bits (L u) ≤ s u m := by
  unfold s p q
  linarith only [mul_le_mul_of_nonneg_left (bits_L_le u hu) (Nat.cast_nonneg m)]

noncomputable def central (i j : List ℕ) (a b : ℕ) : ℝ :=
  w j b + (s i a + s j b - w j b)/3

theorem core_bits (i j : List ℕ) (a b : ℕ) (ha : 3 ≤ a) (hb : 3 ≤ b)
    (hi : ∀ e ∈ i, 0 < e) (hj : ∀ e ∈ j, 0 < e) :
    bits (M j^(b-1)*L i*L j) ≤ central i j a b := by
  have hji : M j ≤ L j := max_le (P_le_L j) (Q_le_L j hj)
  have hlj := bits_mono (m_pos j) hji
  have hli := bits_nonneg _ (l_pos i)
  have haa : (3:ℝ) ≤ a := by exact_mod_cast ha
  have hbb : (3:ℝ) ≤ b := by exact_mod_cast hb
  have h1 := mul_le_mul_of_nonneg_right haa hli
  have h2 := mul_le_mul_of_nonneg_right hbb (sub_nonneg.mpr hlj)
  have h3 := bits_L_weight i a (positive_word_length_le_sum i hi)
  have h4 := bits_L_weight j b (positive_word_length_le_sum j hj)
  have hp : 0 < M j^(b-1) := pow_pos (m_pos _) _
  rw [bits_mul (Nat.mul_pos hp (l_pos _)) (l_pos _), bits_mul hp (l_pos _),
      bits_pow, Nat.cast_sub (by omega : 1 ≤ b), Nat.cast_one]
  unfold central
  rw [← bits_M_weight]
  linarith only [h1, h2, h3, h4]

private theorem bits_PP (u : List ℕ) (m : ℕ) : bits (P u^m) = p u m := by
  rw [bits_pow, bits_P]; rfl
private theorem bits_QQ (u : List ℕ) (m : ℕ) : bits (Q u^m) = q u m := by
  rw [bits_pow, bits_Q]; rfl

theorem all_three_costs (i j t v : List ℕ) (a b c d : ℕ)
    (ha : 3 ≤ a) (hb : 3 ≤ b) (hc : 3 ≤ c) (hd : 3 ≤ d)
    (hi : ∀ e ∈ i, 0 < e) (hj : ∀ e ∈ j, 0 < e)
    (ht : ∀ e ∈ t, 0 < e) (hv : ∀ e ∈ v, 0 < e) :
    bits (factorFirst i j t v b c d) ≤ p t c + p v d + central i j a b ∧
    bits (factorMiddle i j t v b c d) ≤ q j b + p v d + central i t a c ∧
    bits (factorLast i j t v b c d) ≤ q j b + q t c + central i v a d := by
  have sep (X Y M' L' L'' : ℕ) (hX : 0 < X) (hY : 0 < Y)
      (hM : 0 < M') (hL : 0 < L') (hLL : 0 < L'') :
      bits (X*Y*(M'*L'*L'')) = bits X + bits Y + bits (M'*L'*L'') := by
    rw [bits_mul (Nat.mul_pos hX hY) (Nat.mul_pos (Nat.mul_pos hM hL) hLL),
        bits_mul hX hY]
  constructor
  · rw [factorFirst, show M j^(b-1)*P t^c*P v^d*L i*L j =
        P t^c * P v^d * (M j^(b-1)*L i*L j) by ring,
      sep _ _ _ _ _ (pow_pos (p_pos _) _) (pow_pos (p_pos _) _)
        (pow_pos (m_pos _) _) (l_pos _) (l_pos _), bits_PP, bits_PP]
    linarith only [core_bits i j a b ha hb hi hj]
  constructor
  · rw [factorMiddle, show Q j^b*M t^(c-1)*P v^d*L i*L t =
        Q j^b * P v^d * (M t^(c-1)*L i*L t) by ring,
      sep _ _ _ _ _ (pow_pos (q_pos _) _) (pow_pos (p_pos _) _)
        (pow_pos (m_pos _) _) (l_pos _) (l_pos _), bits_QQ, bits_PP]
    linarith only [core_bits i t a c ha hc hi ht]
  · rw [factorLast, show Q j^b*Q t^c*M v^(d-1)*L i*L v =
        Q j^b * Q t^c * (M v^(d-1)*L i*L v) by ring,
      sep _ _ _ _ _ (pow_pos (q_pos _) _) (pow_pos (q_pos _) _)
        (pow_pos (m_pos _) _) (l_pos _) (l_pos _), bits_QQ, bits_QQ]
    linarith only [core_bits i v a d ha hd hi hv]

theorem four_gap_bits (a b c d : List ℕ)
    (ha : a.length ≤ a.sum) (hb : b.length ≤ b.sum)
    (hc : c.length ≤ c.sum) (hd : d.length ≤ d.sum) :
    bits (L a*L b*L c*L d) ≤ (a.sum+b.sum+c.sum+d.sum : ℕ) +
      (37/100:ℝ)*((a.length+b.length+c.length+d.length : ℕ)*Real.logb 2 3) := by
  rw [bits_mul (Nat.mul_pos (Nat.mul_pos (l_pos _) (l_pos _)) (l_pos _)) (l_pos _),
      bits_mul (Nat.mul_pos (l_pos _) (l_pos _)) (l_pos _), bits_mul (l_pos _) (l_pos _)]
  simp only [Nat.cast_add]
  linarith only [bits_L_le a ha, bits_L_le b hb, bits_L_le c hc, bits_L_le d hd]

theorem charge_bits_to_bound {D : ℤ} {A co G F₁ F₂ F₃ : ℕ}
    (hD : D ≤ (co*G*max F₁ (max F₂ F₃) : ℕ)) (hco : co ≤ 2*A)
    (hg : 0 < G) (h1 : 0 < F₁) (h2 : 0 < F₂) (h3 : 0 < F₃)
    (hc1 : bits G + bits F₁ ≤ (624/625:ℝ)*A)
    (hc2 : bits G + bits F₂ ≤ (624/625:ℝ)*A)
    (hc3 : bits G + bits F₃ ≤ (624/625:ℝ)*A) :
    (D:ℝ)/(2:ℝ)^A ≤ 2*(A:ℝ)*(2:ℝ)^(-(1/625:ℝ)*A) := by
  let U := (2:ℝ)^((624/625:ℝ)*A)
  have lift (F : ℕ) (h : 0 < F) (hc : bits G + bits F ≤ (624/625:ℝ)*A) :
      ((G*F:ℕ):ℝ) ≤ U := by
    apply (Real.logb_le_iff_le_rpow (by norm_num : (1:ℝ)<2)
      (by exact_mod_cast Nat.mul_pos hg h : (0:ℝ)<(G*F:ℕ))).mp
    change bits (G*F) ≤ _
    rwa [bits_mul hg h]
  have hm : ((G*max F₁ (max F₂ F₃):ℕ):ℝ) ≤ U := by
    rcases le_total F₂ F₃ with h|h
    · rw [max_eq_right h]
      rcases le_total F₁ F₃ with hh|hh
      · rw [max_eq_right hh]; exact lift _ h3 hc3
      · rw [max_eq_left hh]; exact lift _ h1 hc1
    · rw [max_eq_left h]
      rcases le_total F₁ F₂ with hh|hh
      · rw [max_eq_right hh]; exact lift _ h2 hc2
      · rw [max_eq_left hh]; exact lift _ h1 hc1
  have hn : (0:ℝ) ≤ U := Real.rpow_nonneg (by norm_num) _
  have hc : (co:ℝ) ≤ 2*(A:ℝ) := by exact_mod_cast hco
  have hr : (D:ℝ) ≤ (co:ℝ)*((G*max F₁ (max F₂ F₃):ℕ):ℝ) := by
    norm_cast
    simpa only [mul_assoc] using hD
  have hd := hr.trans ((mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg co)).trans
    (mul_le_mul_of_nonneg_right hc hn))
  calc (D:ℝ)/(2:ℝ)^A ≤ (2*(A:ℝ)*U)/(2:ℝ)^A :=
         div_le_div_of_nonneg_right hd (by positivity)
       _ = 2*(A:ℝ)*(2:ℝ)^(-(1/625:ℝ)*A) := by
         rw [mul_div_assoc, ← Real.rpow_natCast (2:ℝ) A]
         dsimp [U]
         rw [← Real.rpow_sub (by norm_num : (0:ℝ) < 2)]
         congr 2
         ring


theorem word_ratio63 (A m : ℕ) (u : List ℕ) (hu : u.length ≤ u.sum) :
    63*pWord A m u/100 ≤ qWord A m u := by
  have hu' : (u.length:ℝ) ≤ u.sum := by exact_mod_cast hu
  have hc := mul_le_mul_of_nonneg_left log_ratio
    (show 0 ≤ (m:ℝ)*(u.length:ℝ) by positivity)
  have hh := mul_le_mul_of_nonneg_left hu' (show 0 ≤ (m:ℝ) by positivity)
  unfold pWord qWord
  calc
    _ = (63*((m:ℝ)*u.length)*Real.logb 2 3/100)/A := by ring
    _ ≤ _ := div_le_div_of_nonneg_right (by nlinarith only [hc,hh]) (by positivity)

theorem gap_ratio63 (A r e : ℕ) (hr : r ≤ e) : gapG A r ≤ 100*gapF A e/63 := by
  have hr' : (r:ℝ) ≤ e := by exact_mod_cast hr
  have hc := mul_le_mul_of_nonneg_left log_ratio (show 0 ≤ (r:ℝ) by positivity)
  unfold gapG gapF
  calc
    _ ≤ (100*(e:ℝ)/63)/A := div_le_div_of_nonneg_right (by linarith) (by positivity)
    _ = _ := by ring


#print axioms all_three_costs
#print axioms charge_bits_to_bound
end CollatzConjecture.FourStretchRefinedCosts

namespace CollatzConjecture.FourStretchRefined
open Function TwoBlockWords ThreeStretchPhysical ThreeStretchWords
open FourStretchPhysical FourStretchBudgets FourStretchRefinedCosts FourPeriodicCuts
open FourStretchCosts (bits)
open scoped BigOperators

private noncomputable def center (pi qi pj qj : ℝ) : ℝ :=
  max pj qj + (qi+37*pi/100 + (qj+37*pj/100) - max pj qj)/3

private theorem p_div (A m : ℕ) (u : List ℕ) : FourStretchCosts.p u m / A = pWord A m u := by
  unfold FourStretchCosts.p pWord; ring
private theorem q_div (A m : ℕ) (u : List ℕ) : FourStretchCosts.q u m / A = qWord A m u := rfl
private theorem center_div (A m n : ℕ) (i j : List ℕ) :
    central i j m n / A = center (pWord A m i) (qWord A m i) (pWord A n j) (qWord A n j) := by
  rw [← p_div,← p_div,← q_div,← q_div]
  have hmax : max (FourStretchCosts.p j n) (FourStretchCosts.q j n) / A =
      max (FourStretchCosts.p j n / A) (FourStretchCosts.q j n / A) := by
    rcases le_total (FourStretchCosts.p j n) (FourStretchCosts.q j n) with h|h
    · rw [max_eq_right h,max_eq_right (div_le_div_of_nonneg_right h (Nat.cast_nonneg A))]
    · rw [max_eq_left h,max_eq_left (div_le_div_of_nonneg_right h (Nat.cast_nonneg A))]
  simp only [central,FourStretchRefinedCosts.s,FourStretchCosts.w,center,← hmax]
  ring
private theorem cut_first (p q : Fin 4 → ℝ) (i : Fin 4) : cutCost63 p q i 0 =
    p (i+2)+p (i+3)+center (p i) (q i) (p (i+1)) (q (i+1)) := by
  rw [cutCost63_eq]; unfold center; rw [add_assoc]; fin_cases i <;> rfl
private theorem cut_mid (p q : Fin 4 → ℝ) (i : Fin 4) : cutCost63 p q i 1 =
    q (i+1)+p (i+3)+center (p i) (q i) (p (i+2)) (q (i+2)) := by
  rw [cutCost63_eq]; unfold center; rw [add_assoc]; fin_cases i <;> rfl
private theorem cut_last (p q : Fin 4 → ℝ) (i : Fin 4) : cutCost63 p q i 2 =
    q (i+1)+q (i+2)+center (p i) (q i) (p (i+3)) (q (i+3)) := by
  rw [cutCost63_eq]; unfold center; rw [add_assoc]; fin_cases i <;> rfl

private theorem selected_costs (A e r G : ℕ) (U : Fin 4 → List ℕ) (m : Fin 4 → ℕ) (i : Fin 4)
    (hA : 0 < A) (hm : ∀ j, 3 ≤ m j) (hu : ∀ j x, x ∈ U j → 0 < x)
    (hG : bits G ≤ (e:ℝ) + (37/100:ℝ)*((r:ℝ)*Real.logb 2 3))
    (hLP : ∀ o, gapF A e + 37*gapG A r/100 +
      cutCost63 (fun j => pWord A (m j) (U j)) (fun j => qWord A (m j) (U j)) i o ≤ 624/625) :
    let F₁ := factorFirst (U i) (U (i+1)) (U (i+2)) (U (i+3)) (m (i+1)) (m (i+2)) (m (i+3))
    let F₂ := factorMiddle (U i) (U (i+1)) (U (i+2)) (U (i+3)) (m (i+1)) (m (i+2)) (m (i+3))
    let F₃ := factorLast (U i) (U (i+1)) (U (i+2)) (U (i+3)) (m (i+1)) (m (i+2)) (m (i+3))
    bits G + bits F₁ ≤ (624/625:ℝ)*A ∧
    bits G + bits F₂ ≤ (624/625:ℝ)*A ∧
    bits G + bits F₃ ≤ (624/625:ℝ)*A := by
  have hA' : 0 < (A:ℝ) := by exact_mod_cast hA
  obtain ⟨hf,hs,ht⟩ := all_three_costs (U i) (U (i+1)) (U (i+2)) (U (i+3))
    (m i) (m (i+1)) (m (i+2)) (m (i+3))
    (hm _) (hm _) (hm _) (hm _) (hu _) (hu _) (hu _) (hu _)
  have f0 := hLP 0
  have f1 := hLP 1
  have f2 := hLP 2
  rw [cut_first] at f0
  rw [cut_mid] at f1
  rw [cut_last] at f2
  rw [← center_div] at f0 f1 f2
  simp only [← p_div,← q_div,gapF,gapG] at f0 f1 f2
  have combine {F : ℕ} {a b c : ℝ} (hl : bits F ≤ a+b+c)
      (hz : (e:ℝ)/A+37*((r:ℝ)*Real.logb 2 3/A)/100+(a/A+b/A+c/A) ≤ 624/625) :
      bits G + bits F ≤ (624/625:ℝ)*A := by
    have h' : ((e:ℝ)+(37/100:ℝ)*((r:ℝ)*Real.logb 2 3)+a+b+c)/(A:ℝ) ≤ 624/625 := by
      convert hz using 1; ring
    linarith only [(div_le_iff₀ hA').mp h',hG,hl]
  exact ⟨combine hf f0,combine hs f1,combine ht f2⟩

/-- A physical word whose four gaps use at most 1/150 of the clock has this small
relative positive denominator, without any period or minimum-height input. -/
theorem physical_four_denominator (x k l m n h : ℕ) (u v w t a b c d : List ℕ)
    (hx : Odd x) (hp : minimalPeriod oddStep x = k)
    (hu : u ≠ []) (hv : v ≠ []) (hw : w ≠ []) (ht : t ≠ [])
    (hl : 3 ≤ l) (hm : 3 ≤ m) (hn : 3 ≤ n) (hh : 3 ≤ h)
    (hword : oddWord x k = fourWord u v w t a b c d l m n h)
    (hsmall : 150*(a.sum+b.sum+c.sum+d.sum) ≤ (oddWord x k).sum) :
    let A := (oddWord x k).sum
    ((2:ℝ)^A - 3^k)/2^A ≤ 2*(A:ℝ)*(2:ℝ)^(-(1/625:ℝ)*A) := by
  let W := fourWord u v w t a b c d l m n h
  let A := W.sum
  let D := cycleDenominator (oddWord x k)
  let G := L a*L b*L c*L d
  let e := a.sum+b.sum+c.sum+d.sum
  let r := a.length+b.length+c.length+d.length
  let U : Fin 4 → List ℕ := ![u,v,w,t]
  let m₀ : Fin 4 → ℕ := ![l,m,n,h]
  let P : Fin 4 → ℝ := fun j => pWord A (m₀ j) (U j)
  let Q : Fin 4 → ℝ := fun j => qWord A (m₀ j) (U j)
  obtain ⟨hd,h0,h1,h2,h3⟩ := physical_four_charge_bounds x k l m n h u v w t a b c d
    hx hp hu hv hw ht (by omega) (by omega) (by omega) (by omega) hword
  have hz : ∀ z ∈ W, 0 < z := by simpa only [W,← hword] using oddWord_positive x k hx
  have hdW : 0 < cycleDenominator W := by simpa only [W,← hword] using hd
  have strict := four_word_counts_strict _ _ _ _ _ _ _ _ _ _ _ _ hu hv hw ht hdW
  have hA : 0 < A := by change 0 < W.sum; change l+m+n+h < W.sum at strict; omega
  have hA' : 0 < (A:ℝ) := by exact_mod_cast hA
  have small : 150*e ≤ A := by simpa only [A,W,e,← hword] using hsmall
  have boundf : gapF A e ≤ 1/150 := by
    apply (div_le_iff₀ hA').mpr
    have hs : (150:ℝ)*e ≤ A := by exact_mod_cast small
    linarith
  obtain ⟨pu,pv,pw,pt,pa,pb,pc,pd⟩ := (fourWord_positive_iff u v w t a b c d l m n h
    (by omega) (by omega) (by omega) (by omega)).mp hz
  obtain ⟨hP,hQ,hRatio,hf,hg,hgf,hps,hqs⟩ := four_word_budgets u v w t a b c d l m n h
    hu hv hw ht (by omega) (by omega) (by omega) (by omega) hz hdW
  have hp0 : ∀ j, 0 ≤ P j := by intro j; fin_cases j <;> first | exact hP 0 | exact hP 1 | exact hP 2 | exact hP 3
  have hq0 : ∀ j, 0 ≤ Q j := by intro j; fin_cases j <;> first | exact hQ 0 | exact hQ 1 | exact hQ 2 | exact hQ 3
  have upos' (i : Fin 4) : ∀ z ∈ U i, 0 < z := by fin_cases i <;> first | exact pu | exact pv | exact pw | exact pt
  have hpr : ∀ j, 63*P j/100 ≤ Q j := fun j => word_ratio63 A (m₀ j) (U j)
    (positive_word_length_le_sum _ (upos' j))
  have hgaplen : r ≤ e := by
    dsimp [r,e]
    gcongr <;> apply positive_word_length_le_sum <;> assumption
  have hg63 := gap_ratio63 A r e hgaplen
  have ps : (∑ j, P j)+gapG A r ≤ 1 := by rw [Fin.sum_univ_four]; change pWord A l u + pWord A m v + pWord A n w + pWord A h t + gapG A r ≤ 1; exact hps
  have qs : (∑ j, Q j)+gapF A e ≤ 1 := by rw [Fin.sum_univ_four]; change qWord A l u + qWord A m v + qWord A n w + qWord A h t + gapF A e ≤ 1; exact hqs.le
  obtain ⟨i,hi⟩ := normalized_four_cut_bound_63 P Q (gapF A e) (gapG A r)
    hp0 hq0 hf hg hpr ps qs boundf hg63
  have muc (i : Fin 4) : 3 ≤ m₀ i := by fin_cases i <;> first | exact hl | exact hm | exact hn | exact hh
  have upos (i : Fin 4) : ∀ z ∈ U i, 0 < z := by fin_cases i <;> first | exact pu | exact pv | exact pw | exact pt
  have gb := four_gap_bits a b c d (positive_word_length_le_sum _ pa) (positive_word_length_le_sum _ pb)
    (positive_word_length_le_sum _ pc) (positive_word_length_le_sum _ pd)
  obtain ⟨b1,b2,b3⟩ := selected_costs A e r G U m₀ i hA muc upos gb hi
  obtain ⟨c0,c1,c2,c3⟩ := four_charge_coefficients_sharp strict hl hm hn hh
  let co := 2*(4+m₀ (i+1)+m₀ (i+2)+m₀ (i+3))
  let F₁ := factorFirst (U i) (U (i+1)) (U (i+2)) (U (i+3)) (m₀ (i+1)) (m₀ (i+2)) (m₀ (i+3))
  let F₂ := factorMiddle (U i) (U (i+1)) (U (i+2)) (U (i+3)) (m₀ (i+1)) (m₀ (i+2)) (m₀ (i+3))
  let F₃ := factorLast (U i) (U (i+1)) (U (i+2)) (U (i+3)) (m₀ (i+1)) (m₀ (i+2)) (m₀ (i+3))
  have coef : co ≤ 2*A := by dsimp only [co]; fin_cases i <;> first | exact c0 | exact c1 | exact c2 | exact c3
  have raw : D ≤ ((co*G*max F₁ (max F₂ F₃):ℕ):ℤ) := by
    dsimp only [co,F₁,F₂,F₃]
    fin_cases i
    · exact h0
    · convert h1 using 1; unfold cutCharge; congr 2; dsimp [U,m₀,G]; ring
    · convert h2 using 1; unfold cutCharge; congr 2; dsimp [U,m₀,G]; ring
    · convert h3 using 1; unfold cutCharge; congr 2; dsimp [U,m₀,G]; ring
  have posL (s : List ℕ) : 0 < L s := by unfold L ThreeStretchWords.P; positivity
  have posP (s : List ℕ) : 0 < ThreeStretchWords.P s := by unfold ThreeStretchWords.P; positivity
  have posQ (s : List ℕ) : 0 < ThreeStretchWords.Q s := by unfold ThreeStretchWords.Q; positivity
  have posM (s : List ℕ) : 0 < M s := (posP s).trans_le (le_max_left _ _)
  have gpos : 0 < G := by dsimp [G]; exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (posL a) (posL b)) (posL c)) (posL d)
  have v1 : 0 < F₁ := by
    dsimp [F₁,factorFirst]; exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (pow_pos (posM _) _) (pow_pos (posP _) _)) (pow_pos (posP _) _)) (posL _)) (posL _)
  have v2 : 0 < F₂ := by
    dsimp [F₂,factorMiddle]; exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (pow_pos (posQ _) _) (pow_pos (posM _) _)) (pow_pos (posP _) _)) (posL _)) (posL _)
  have v3 : 0 < F₃ := by
    dsimp [F₃,factorLast]; exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (pow_pos (posQ _) _) (pow_pos (posQ _) _)) (pow_pos (posM _) _)) (posL _)) (posL _)
  have res := charge_bits_to_bound raw coef gpos v1 v2 v3 b1 b2 b3
  simpa only [D,A,W,← hword, cycleDenominator,Int.cast_sub,Int.cast_pow,Int.cast_ofNat,oddWord_length] using res
end CollatzConjecture.FourStretchRefined
#print axioms CollatzConjecture.FourStretchRefined.physical_four_denominator
