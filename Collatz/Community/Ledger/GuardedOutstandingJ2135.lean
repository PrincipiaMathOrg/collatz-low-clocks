set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2135.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2135, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2135 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2135.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2135

/-- Shortcut Collatz step. -/
def T (n : Nat) : Nat := if n % 2 = 0 then n / 2 else (3 * n + 1) / 2

/-- `iter k n` is the k-fold shortcut iterate. -/
def iter : Nat → Nat → Nat
  | 0, n => n
  | k + 1, n => T (iter k n)

theorem iter_succ (k n : Nat) : iter (k + 1) n = T (iter k n) := rfl

theorem iter_add (m k n : Nat) : iter (m + k) n = iter m (iter k n) := by
  induction m with
  | zero => simp [iter]
  | succ m ih =>
      have e : m + 1 + k = (m + k) + 1 := by omega
      rw [e, iter_succ, ih, ← iter_succ]

theorem iter_one_even (t : Nat) : iter (2 * t) 1 = 1 := by
  induction t with
  | zero => rfl
  | succ t ih =>
      have h : 2 * (t + 1) = 2 + 2 * t := by omega
      rw [h, iter_add, ih]
      rfl

theorem iter_one_odd (t : Nat) : iter (2 * t + 1) 1 = 2 := by
  have h : 2 * t + 1 = 1 + 2 * t := by omega
  rw [h, iter_add, iter_one_even]
  rfl

theorem iter_one_eq (s : Nat) :
    iter s 1 = if s % 2 = 0 then 1 else 2 := by
  rcases Nat.mod_two_eq_zero_or_one s with h | h
  · have hs : s = 2 * (s / 2) := by omega
    rw [hs, iter_one_even]
    simp [h]
  · have hs : s = 2 * (s / 2) + 1 := by omega
    rw [hs, iter_one_odd]
    simp [h]

/-- Opposite-parity arrivals at 1 never meet at equal clocks. -/
theorem never_meet_of_arrivals {x y a b : Nat}
    (hx : iter a x = 1) (hy : iter b y = 1) (hpar : a % 2 ≠ b % 2) :
    ∀ k, iter k x ≠ iter k y := by
  intro k hk
  have hK : iter (a + b + k) x = iter (a + b + k) y := by
    calc iter (a + b + k) x = iter (a + b) (iter k x) := iter_add (a + b) k x
      _ = iter (a + b) (iter k y) := by rw [hk]
      _ = iter (a + b + k) y := (iter_add (a + b) k y).symm
  have ex : iter (a + b + k) x = iter (b + k) 1 := by
    have e : a + b + k = (b + k) + a := by omega
    rw [e, iter_add, hx]
  have ey : iter (a + b + k) y = iter (a + k) 1 := by
    have e : a + b + k = (a + k) + b := by omega
    rw [e, iter_add, hy]
  rw [ex, ey, iter_one_eq, iter_one_eq] at hK
  have hpar' : (b + k) % 2 ≠ (a + k) % 2 := by omega
  by_cases hb : (b + k) % 2 = 0 <;> by_cases ha : (a + k) % 2 = 0 <;>
    simp [hb, ha] at hK
  · exact hpar' (by rw [hb, ha])
  · exact hpar' (by omega)

/-- Explicit-hinv Q transfer from unequal-clock meeting at 1. -/
theorem q_of_arrivals {P : Nat → Prop} {x y a b : Nat}
    (hinv : ∀ n, P n ↔ P (T n))
    (hx : iter a x = 1) (hy : iter b y = 1) : P x ↔ P y := by
  have key : ∀ (k n : Nat), P n ↔ P (iter k n) := by
    intro k
    induction k with
    | zero => intro n; exact Iff.rfl
    | succ k ih =>
        intro n
        exact (ih n).trans (hinv (iter k n))
  exact (key a x).trans (by rw [hx, ← hy]; exact (key b y).symm)










/-- Cell 0 at j = 2135: u = 0 + 2135*2 = 4270, B = 2459602, arrivals 180/134. -/
theorem cell0_arrivals :
    iter 180 2459602 = 1 ∧ iter 134 22136417 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2459602 ↔ P 22136417 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 179, value 2. -/
theorem cell0_meet : iter 179 2459602 = iter 179 22136417 := by
  decide +kernel
/-- Cell 1 at j = 2135: u = 1 + 2135*4 = 8541, B = 4919698, arrivals 135/143. -/
theorem cell1_arrivals :
    iter 135 4919698 = 1 ∧ iter 143 44277281 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4919698 ↔ P 44277281 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 142, value 2. -/
theorem cell1_meet : iter 142 4919698 = iter 142 44277281 := by
  decide +kernel
/-- Cell 2 at j = 2135: u = 7 + 2135*8 = 17087, B = 9842194, arrivals 63/63. -/
theorem cell2_arrivals :
    iter 63 9842194 = 1 ∧ iter 63 88579745 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9842194 ↔ P 88579745 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 22, value 1247060. -/
theorem cell2_meet : iter 22 9842194 = iter 22 88579745 := by
  decide +kernel
/-- Cell 3 at j = 2135: u = 11 + 2135*16 = 34171, B = 19682578, arrivals 183/137. -/
theorem cell3_arrivals :
    iter 183 19682578 = 1 ∧ iter 137 177143201 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19682578 ↔ P 177143201 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 182, value 2. -/
theorem cell3_meet : iter 182 19682578 = iter 182 177143201 := by
  decide +kernel
/-- Cell 4 at j = 2135: u = 19 + 2135*32 = 68339, B = 39363346, arrivals 92/114. -/
theorem cell4_arrivals :
    iter 92 39363346 = 1 ∧ iter 114 354270113 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 39363346 ↔ P 354270113 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 113, value 2. -/
theorem cell4_meet : iter 113 39363346 = iter 113 354270113 := by
  decide +kernel
/-- Cell 5 at j = 2135: u = 3 + 2135*64 = 136643, B = 78706450, arrivals 166/166. -/
theorem cell5_arrivals :
    iter 166 78706450 = 1 ∧ iter 166 708358049 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 78706450 ↔ P 708358049 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 49, value 1066142. -/
theorem cell5_meet : iter 49 78706450 = iter 49 708358049 := by
  decide +kernel
/-- Cell 6 at j = 2135: u = 99 + 2135*128 = 273379, B = 157466386, arrivals 205/140. -/
theorem cell6_arrivals :
    iter 205 157466386 = 1 ∧ iter 140 1417197473 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 157466386 ↔ P 1417197473 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 157466386 ≠ iter k 1417197473 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 2135: u = 35 + 2135*256 = 546595, B = 314838802, arrivals 160/103. -/
theorem cell7_arrivals :
    iter 160 314838802 = 1 ∧ iter 103 2833549217 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 314838802 ↔ P 2833549217 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 314838802 ≠ iter k 2833549217 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 2135: u = 419 + 2135*512 = 1093539, B = 629878546, arrivals 69/161. -/
theorem cell8_arrivals :
    iter 69 629878546 = 1 ∧ iter 161 5668906913 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 629878546 ↔ P 5668906913 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 160, value 2. -/
theorem cell8_meet : iter 160 629878546 = iter 160 5668906913 := by
  decide +kernel
/-- Cell 9 at j = 2135: u = 675 + 2135*1024 = 2186915, B = 1259663122, arrivals 143/143. -/
theorem cell9_arrivals :
    iter 143 1259663122 = 1 ∧ iter 143 11336968097 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1259663122 ↔ P 11336968097 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 31, value 75750572. -/
theorem cell9_meet : iter 31 1259663122 = iter 31 11336968097 := by
  decide +kernel
/-- Cell 10 at j = 2135: u = 163 + 2135*2048 = 4372643, B = 2518642450, arrivals 136/136. -/
theorem cell10_arrivals :
    iter 136 2518642450 = 1 ∧ iter 136 22667782049 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2518642450 ↔ P 22667782049 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 79, value 151976. -/
theorem cell10_meet : iter 79 2518642450 = iter 79 22667782049 := by
  decide +kernel
/-- Cell 11 at j = 2135: u = 1187 + 2135*4096 = 8746147, B = 5037780754, arrivals 172/183. -/
theorem cell11_arrivals :
    iter 172 5037780754 = 1 ∧ iter 183 45340026785 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5037780754 ↔ P 45340026785 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 5037780754 ≠ iter k 45340026785 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 2135: u = 7331 + 2135*8192 = 17497251, B = 10078416658, arrivals 206/206. -/
theorem cell12_arrivals :
    iter 206 10078416658 = 1 ∧ iter 206 90705749921 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10078416658 ↔ P 90705749921 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 93, value 730577. -/
theorem cell12_meet : iter 93 10078416658 = iter 93 90705749921 := by
  decide +kernel
/-- Cell 13 at j = 2135: u = 3235 + 2135*16384 = 34983075, B = 20150251282, arrivals 147/166. -/
theorem cell13_arrivals :
    iter 147 20150251282 = 1 ∧ iter 166 181352261537 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 20150251282 ↔ P 181352261537 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 20150251282 ≠ iter k 181352261537 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 2135: u = 11427 + 2135*32768 = 69971107, B = 40303357714, arrivals 175/156. -/
theorem cell14_arrivals :
    iter 175 40303357714 = 1 ∧ iter 156 362730219425 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 40303357714 ↔ P 362730219425 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 40303357714 ≠ iter k 362730219425 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 2135: u = 27811 + 2135*131072 = 279866531, B = 161203121938, arrivals 150/112. -/
theorem cell16_arrivals :
    iter 150 161203121938 = 1 ∧ iter 112 1450828097441 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 161203121938 ↔ P 1450828097441 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 149, value 2. -/
theorem cell16_meet : iter 149 161203121938 = iter 149 1450828097441 := by
  decide +kernel
/-- Cell 17 at j = 2135: u = 224419 + 2135*262144 = 559901859, B = 322503470866, arrivals 127/227. -/
theorem cell17_arrivals :
    iter 127 322503470866 = 1 ∧ iter 227 2902531237793 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 322503470866 ↔ P 2902531237793 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 226, value 2. -/
theorem cell17_meet : iter 226 322503470866 = iter 226 2902531237793 := by
  decide +kernel
/-- Cell 18 at j = 2135: u = 93347 + 2135*524288 = 1119448227, B = 644802178834, arrivals 133/160. -/
theorem cell18_arrivals :
    iter 133 644802178834 = 1 ∧ iter 160 5803219609505 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 644802178834 ↔ P 5803219609505 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 644802178834 ≠ iter k 5803219609505 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 2135: u = 409824419 + 2135*452984832 = 967532440739, B = 557298685865746, arrivals 203/333. -/
theorem cell28_arrivals :
    iter 203 557298685865746 = 1 ∧ iter 333 5015688172791713 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 557298685865746 ↔ P 5015688172791713 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 332, value 2. -/
theorem cell28_meet : iter 332 557298685865746 = iter 332 5015688172791713 := by
  decide +kernel
/-- The 6 opposite-parity cells at j = 2135: [6, 7, 11, 13, 14, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 157466386 ≠ iter k 1417197473 ∧
    iter k 314838802 ≠ iter k 2833549217 ∧
    iter k 5037780754 ≠ iter k 45340026785 ∧
    iter k 20150251282 ≠ iter k 181352261537 ∧
    iter k 40303357714 ≠ iter k 362730219425 ∧
    iter k 644802178834 ≠ iter k 5803219609505 :=
  ⟨cell6_never_meet k, cell7_never_meet k, cell11_never_meet k, cell13_never_meet k, cell14_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ2135
