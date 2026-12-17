set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 299.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 299, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 299 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 299.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ299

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










/-- Cell 0 at j = 299: u = 0 + 299*2 = 598, B = 344530, arrivals 128/74. -/
theorem cell0_arrivals :
    iter 128 344530 = 1 ∧ iter 74 3100769 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 344530 ↔ P 3100769 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 127, value 2. -/
theorem cell0_meet : iter 127 344530 = iter 127 3100769 := by
  decide +kernel
/-- Cell 1 at j = 299: u = 1 + 299*4 = 1197, B = 689554, arrivals 102/129. -/
theorem cell1_arrivals :
    iter 102 689554 = 1 ∧ iter 129 6205985 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 689554 ↔ P 6205985 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 689554 ≠ iter k 6205985 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 299: u = 7 + 299*8 = 2399, B = 1381906, arrivals 84/46. -/
theorem cell2_arrivals :
    iter 84 1381906 = 1 ∧ iter 46 12437153 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1381906 ↔ P 12437153 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 83, value 2. -/
theorem cell2_meet : iter 83 1381906 = iter 83 12437153 := by
  decide +kernel
/-- Cell 3 at j = 299: u = 11 + 299*16 = 4795, B = 2762002, arrivals 169/104. -/
theorem cell3_arrivals :
    iter 169 2762002 = 1 ∧ iter 104 24858017 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2762002 ↔ P 24858017 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 2762002 ≠ iter k 24858017 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 299: u = 19 + 299*32 = 9587, B = 5522194, arrivals 105/197. -/
theorem cell4_arrivals :
    iter 105 5522194 = 1 ∧ iter 197 49699745 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5522194 ↔ P 49699745 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 196, value 2. -/
theorem cell4_meet : iter 196 5522194 = iter 196 49699745 := by
  decide +kernel
/-- Cell 5 at j = 299: u = 3 + 299*64 = 19139, B = 11024146, arrivals 114/114. -/
theorem cell5_arrivals :
    iter 114 11024146 = 1 ∧ iter 114 99217313 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11024146 ↔ P 99217313 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 51, value 1007984. -/
theorem cell5_meet : iter 51 11024146 = iter 51 99217313 := by
  decide +kernel
/-- Cell 6 at j = 299: u = 99 + 299*128 = 38371, B = 22101778, arrivals 237/96. -/
theorem cell6_arrivals :
    iter 237 22101778 = 1 ∧ iter 96 198916001 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 22101778 ↔ P 198916001 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 22101778 ≠ iter k 198916001 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 299: u = 35 + 299*256 = 76579, B = 44109586, arrivals 200/200. -/
theorem cell7_arrivals :
    iter 200 44109586 = 1 ∧ iter 200 396986273 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 44109586 ↔ P 396986273 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 20, value 22355696. -/
theorem cell7_meet : iter 20 44109586 = iter 20 396986273 := by
  decide +kernel
/-- Cell 8 at j = 299: u = 419 + 299*512 = 153507, B = 88420114, arrivals 182/98. -/
theorem cell8_arrivals :
    iter 182 88420114 = 1 ∧ iter 98 795781025 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 88420114 ↔ P 795781025 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 181, value 2. -/
theorem cell8_meet : iter 181 88420114 = iter 181 795781025 := by
  decide +kernel
/-- Cell 9 at j = 299: u = 675 + 299*1024 = 306851, B = 176746258, arrivals 175/99. -/
theorem cell9_arrivals :
    iter 175 176746258 = 1 ∧ iter 99 1590716321 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 176746258 ↔ P 1590716321 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 174, value 2. -/
theorem cell9_meet : iter 174 176746258 = iter 174 1590716321 := by
  decide +kernel
/-- Cell 10 at j = 299: u = 163 + 299*2048 = 612515, B = 352808722, arrivals 73/146. -/
theorem cell10_arrivals :
    iter 73 352808722 = 1 ∧ iter 146 3175278497 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 352808722 ↔ P 3175278497 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 352808722 ≠ iter k 3175278497 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 299: u = 1187 + 299*4096 = 1225891, B = 706113298, arrivals 158/177. -/
theorem cell11_arrivals :
    iter 158 706113298 = 1 ∧ iter 177 6355019681 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 706113298 ↔ P 6355019681 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 706113298 ≠ iter k 6355019681 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 299: u = 7331 + 299*8192 = 2456739, B = 1415081746, arrivals 121/121. -/
theorem cell12_arrivals :
    iter 121 1415081746 = 1 ∧ iter 121 12735735713 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1415081746 ↔ P 12735735713 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 56, value 1347779. -/
theorem cell12_meet : iter 56 1415081746 = iter 56 12735735713 := by
  decide +kernel
/-- Cell 13 at j = 299: u = 3235 + 299*16384 = 4902051, B = 2823581458, arrivals 122/206. -/
theorem cell13_arrivals :
    iter 122 2823581458 = 1 ∧ iter 206 25412233121 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2823581458 ↔ P 25412233121 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 205, value 2. -/
theorem cell13_meet : iter 205 2823581458 = iter 205 25412233121 := by
  decide +kernel
/-- Cell 14 at j = 299: u = 11427 + 299*32768 = 9809059, B = 5650018066, arrivals 161/161. -/
theorem cell14_arrivals :
    iter 161 5650018066 = 1 ∧ iter 161 50850162593 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5650018066 ↔ P 50850162593 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 59, value 672662. -/
theorem cell14_meet : iter 59 5650018066 = iter 59 50850162593 := by
  decide +kernel
/-- Cell 16 at j = 299: u = 27811 + 299*131072 = 39218339, B = 22589763346, arrivals 152/152. -/
theorem cell16_arrivals :
    iter 152 22589763346 = 1 ∧ iter 152 203307870113 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 22589763346 ↔ P 203307870113 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 115, value 7688. -/
theorem cell16_meet : iter 115 22589763346 = iter 115 203307870113 := by
  decide +kernel
/-- Cell 17 at j = 299: u = 224419 + 299*262144 = 78605475, B = 45276753682, arrivals 145/229. -/
theorem cell17_arrivals :
    iter 145 45276753682 = 1 ∧ iter 229 407490783137 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 45276753682 ↔ P 407490783137 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 228, value 2. -/
theorem cell17_meet : iter 228 45276753682 = iter 228 407490783137 := by
  decide +kernel
/-- Cell 18 at j = 299: u = 93347 + 299*524288 = 156855459, B = 90348744466, arrivals 127/154. -/
theorem cell18_arrivals :
    iter 127 90348744466 = 1 ∧ iter 154 813138700193 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 90348744466 ↔ P 813138700193 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 90348744466 ≠ iter k 813138700193 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 299: u = 409824419 + 299*452984832 = 135852289187, B = 78250918571794, arrivals 127/143. -/
theorem cell28_arrivals :
    iter 127 78250918571794 = 1 ∧ iter 143 704258267146145 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 78250918571794 ↔ P 704258267146145 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 142, value 2. -/
theorem cell28_meet : iter 142 78250918571794 = iter 142 704258267146145 := by
  decide +kernel
/-- The 6 opposite-parity cells at j = 299: [1, 3, 6, 10, 11, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 689554 ≠ iter k 6205985 ∧
    iter k 2762002 ≠ iter k 24858017 ∧
    iter k 22101778 ≠ iter k 198916001 ∧
    iter k 352808722 ≠ iter k 3175278497 ∧
    iter k 706113298 ≠ iter k 6355019681 ∧
    iter k 90348744466 ≠ iter k 813138700193 :=
  ⟨cell1_never_meet k, cell3_never_meet k, cell6_never_meet k, cell10_never_meet k, cell11_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ299
