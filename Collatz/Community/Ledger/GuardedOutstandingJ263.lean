set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 263.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 263, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 263 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 263.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ263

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










/-- Cell 0 at j = 263: u = 0 + 263*2 = 526, B = 303058, arrivals 47/104. -/
theorem cell0_arrivals :
    iter 47 303058 = 1 ∧ iter 104 2727521 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 303058 ↔ P 2727521 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 303058 ≠ iter k 2727521 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 263: u = 1 + 263*4 = 1053, B = 606610, arrivals 48/105. -/
theorem cell1_arrivals :
    iter 48 606610 = 1 ∧ iter 105 5459489 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 606610 ↔ P 5459489 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 606610 ≠ iter k 5459489 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 263: u = 7 + 263*8 = 2111, B = 1216018, arrivals 79/79. -/
theorem cell2_arrivals :
    iter 79 1216018 = 1 ∧ iter 79 10944161 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1216018 ↔ P 10944161 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 24, value 346673. -/
theorem cell2_meet : iter 24 1216018 = iter 24 10944161 := by
  decide +kernel
/-- Cell 3 at j = 263: u = 11 + 263*16 = 4219, B = 2430226, arrivals 61/77. -/
theorem cell3_arrivals :
    iter 61 2430226 = 1 ∧ iter 77 21872033 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2430226 ↔ P 21872033 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 76, value 2. -/
theorem cell3_meet : iter 76 2430226 = iter 76 21872033 := by
  decide +kernel
/-- Cell 4 at j = 263: u = 19 + 263*32 = 8435, B = 4858642, arrivals 154/146. -/
theorem cell4_arrivals :
    iter 154 4858642 = 1 ∧ iter 146 43727777 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4858642 ↔ P 43727777 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 153, value 2. -/
theorem cell4_meet : iter 153 4858642 = iter 153 43727777 := by
  decide +kernel
/-- Cell 5 at j = 263: u = 3 + 263*64 = 16835, B = 9697042, arrivals 79/82. -/
theorem cell5_arrivals :
    iter 79 9697042 = 1 ∧ iter 82 87273377 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9697042 ↔ P 87273377 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 9697042 ≠ iter k 87273377 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 263: u = 99 + 263*128 = 33763, B = 19447570, arrivals 137/137. -/
theorem cell6_arrivals :
    iter 137 19447570 = 1 ∧ iter 137 175028129 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19447570 ↔ P 175028129 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 23, value 1232057. -/
theorem cell6_meet : iter 23 19447570 = iter 23 175028129 := by
  decide +kernel
/-- Cell 7 at j = 263: u = 35 + 263*256 = 67363, B = 38801170, arrivals 138/133. -/
theorem cell7_arrivals :
    iter 138 38801170 = 1 ∧ iter 133 349210529 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 38801170 ↔ P 349210529 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 38801170 ≠ iter k 349210529 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 263: u = 419 + 263*512 = 135075, B = 77803282, arrivals 82/139. -/
theorem cell8_arrivals :
    iter 82 77803282 = 1 ∧ iter 139 700229537 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 77803282 ↔ P 700229537 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 77803282 ≠ iter k 700229537 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 263: u = 675 + 263*1024 = 269987, B = 155512594, arrivals 132/75. -/
theorem cell9_arrivals :
    iter 132 155512594 = 1 ∧ iter 75 1399613345 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 155512594 ↔ P 1399613345 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 155512594 ≠ iter k 1399613345 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 263: u = 163 + 263*2048 = 538787, B = 310341394, arrivals 114/136. -/
theorem cell10_arrivals :
    iter 114 310341394 = 1 ∧ iter 136 2793072545 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 310341394 ↔ P 2793072545 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 135, value 2. -/
theorem cell10_meet : iter 135 310341394 = iter 135 2793072545 := by
  decide +kernel
/-- Cell 11 at j = 263: u = 1187 + 263*4096 = 1078435, B = 621178642, arrivals 161/199. -/
theorem cell11_arrivals :
    iter 161 621178642 = 1 ∧ iter 199 5590607777 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 621178642 ↔ P 5590607777 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 198, value 2. -/
theorem cell11_meet : iter 198 621178642 = iter 198 5590607777 := by
  decide +kernel
/-- Cell 12 at j = 263: u = 7331 + 263*8192 = 2161827, B = 1245212434, arrivals 86/154. -/
theorem cell12_arrivals :
    iter 86 1245212434 = 1 ∧ iter 154 11206911905 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1245212434 ↔ P 11206911905 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 153, value 2. -/
theorem cell12_meet : iter 153 1245212434 = iter 153 11206911905 := by
  decide +kernel
/-- Cell 13 at j = 263: u = 3235 + 263*16384 = 4312227, B = 2483842834, arrivals 163/201. -/
theorem cell13_arrivals :
    iter 163 2483842834 = 1 ∧ iter 201 22354585505 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2483842834 ↔ P 22354585505 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 200, value 2. -/
theorem cell13_meet : iter 200 2483842834 = iter 200 22354585505 := by
  decide +kernel
/-- Cell 14 at j = 263: u = 11427 + 263*32768 = 8629411, B = 4970540818, arrivals 164/164. -/
theorem cell14_arrivals :
    iter 164 4970540818 = 1 ∧ iter 164 44734867361 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4970540818 ↔ P 44734867361 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 51, value 16832468. -/
theorem cell14_meet : iter 51 4970540818 = iter 51 44734867361 := by
  decide +kernel
/-- Cell 16 at j = 263: u = 27811 + 263*131072 = 34499747, B = 19871854354, arrivals 128/166. -/
theorem cell16_arrivals :
    iter 128 19871854354 = 1 ∧ iter 166 178846689185 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19871854354 ↔ P 178846689185 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 165, value 2. -/
theorem cell16_meet : iter 165 19871854354 = iter 165 178846689185 := by
  decide +kernel
/-- Cell 17 at j = 263: u = 224419 + 263*262144 = 69168291, B = 39840935698, arrivals 132/259. -/
theorem cell17_arrivals :
    iter 132 39840935698 = 1 ∧ iter 259 358568421281 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 39840935698 ↔ P 358568421281 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 39840935698 ≠ iter k 358568421281 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 263: u = 93347 + 263*524288 = 137981091, B = 79477108498, arrivals 130/160. -/
theorem cell18_arrivals :
    iter 130 79477108498 = 1 ∧ iter 160 715293976481 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 79477108498 ↔ P 715293976481 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 159, value 2. -/
theorem cell18_meet : iter 159 79477108498 = iter 159 715293976481 := by
  decide +kernel
/-- Cell 28 at j = 263: u = 409824419 + 263*452984832 = 119544835235, B = 68857825095442, arrivals 138/333. -/
theorem cell28_arrivals :
    iter 138 68857825095442 = 1 ∧ iter 333 619720425858977 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 68857825095442 ↔ P 619720425858977 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 68857825095442 ≠ iter k 619720425858977 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 8 opposite-parity cells at j = 263: [0, 1, 5, 7, 8, 9, 17, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 303058 ≠ iter k 2727521 ∧
    iter k 606610 ≠ iter k 5459489 ∧
    iter k 9697042 ≠ iter k 87273377 ∧
    iter k 38801170 ≠ iter k 349210529 ∧
    iter k 77803282 ≠ iter k 700229537 ∧
    iter k 155512594 ≠ iter k 1399613345 ∧
    iter k 39840935698 ≠ iter k 358568421281 ∧
    iter k 68857825095442 ≠ iter k 619720425858977 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell5_never_meet k, cell7_never_meet k, cell8_never_meet k, cell9_never_meet k, cell17_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ263
