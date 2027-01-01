set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3819.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3819, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3819 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3819.  For the 2 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3819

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










/-- Cell 0 at j = 3819: u = 0 + 3819*2 = 7638, B = 4399570, arrivals 65/157. -/
theorem cell0_arrivals :
    iter 65 4399570 = 1 ∧ iter 157 39596129 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4399570 ↔ P 39596129 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 156, value 2. -/
theorem cell0_meet : iter 156 4399570 = iter 156 39596129 := by
  decide +kernel
/-- Cell 1 at j = 3819: u = 1 + 3819*4 = 15277, B = 8799634, arrivals 93/158. -/
theorem cell1_arrivals :
    iter 93 8799634 = 1 ∧ iter 158 79196705 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8799634 ↔ P 79196705 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 8799634 ≠ iter k 79196705 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 3819: u = 7 + 3819*8 = 30559, B = 17602066, arrivals 129/129. -/
theorem cell2_arrivals :
    iter 129 17602066 = 1 ∧ iter 129 158418593 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17602066 ↔ P 158418593 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 41, value 27911. -/
theorem cell2_meet : iter 41 17602066 = iter 41 158418593 := by
  decide +kernel
/-- Cell 3 at j = 3819: u = 11 + 3819*16 = 61115, B = 35202322, arrivals 160/160. -/
theorem cell3_arrivals :
    iter 160 35202322 = 1 ∧ iter 160 316820897 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 35202322 ↔ P 316820897 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 31, value 705638. -/
theorem cell3_meet : iter 31 35202322 = iter 31 316820897 := by
  decide +kernel
/-- Cell 4 at j = 3819: u = 19 + 3819*32 = 122227, B = 70402834, arrivals 134/134. -/
theorem cell4_arrivals :
    iter 134 70402834 = 1 ∧ iter 134 633625505 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 70402834 ↔ P 633625505 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 105, value 911. -/
theorem cell4_meet : iter 105 70402834 = iter 105 633625505 := by
  decide +kernel
/-- Cell 5 at j = 3819: u = 3 + 3819*64 = 244419, B = 140785426, arrivals 219/189. -/
theorem cell5_arrivals :
    iter 219 140785426 = 1 ∧ iter 189 1267068833 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 140785426 ↔ P 1267068833 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 218, value 2. -/
theorem cell5_meet : iter 218 140785426 = iter 218 1267068833 := by
  decide +kernel
/-- Cell 6 at j = 3819: u = 99 + 3819*128 = 488931, B = 281624338, arrivals 163/71. -/
theorem cell6_arrivals :
    iter 163 281624338 = 1 ∧ iter 71 2534619041 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 281624338 ↔ P 2534619041 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 162, value 2. -/
theorem cell6_meet : iter 162 281624338 = iter 162 2534619041 := by
  decide +kernel
/-- Cell 7 at j = 3819: u = 35 + 3819*256 = 977699, B = 563154706, arrivals 107/107. -/
theorem cell7_arrivals :
    iter 107 563154706 = 1 ∧ iter 107 5068392353 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 563154706 ↔ P 5068392353 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 20, value 285418991. -/
theorem cell7_meet : iter 20 563154706 = iter 20 5068392353 := by
  decide +kernel
/-- Cell 8 at j = 3819: u = 419 + 3819*512 = 1955747, B = 1126510354, arrivals 92/138. -/
theorem cell8_arrivals :
    iter 92 1126510354 = 1 ∧ iter 138 10138593185 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1126510354 ↔ P 10138593185 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 137, value 2. -/
theorem cell8_meet : iter 137 1126510354 = iter 137 10138593185 := by
  decide +kernel
/-- Cell 9 at j = 3819: u = 675 + 3819*1024 = 3911331, B = 2252926738, arrivals 139/139. -/
theorem cell9_arrivals :
    iter 139 2252926738 = 1 ∧ iter 139 20276340641 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2252926738 ↔ P 20276340641 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 61, value 201167. -/
theorem cell9_meet : iter 61 2252926738 = iter 61 20276340641 := by
  decide +kernel
/-- Cell 10 at j = 3819: u = 163 + 3819*2048 = 7821475, B = 4505169682, arrivals 156/156. -/
theorem cell10_arrivals :
    iter 156 4505169682 = 1 ∧ iter 156 40546527137 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4505169682 ↔ P 40546527137 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 44, value 8036354. -/
theorem cell10_meet : iter 44 4505169682 = iter 44 40546527137 := by
  decide +kernel
/-- Cell 11 at j = 3819: u = 1187 + 3819*4096 = 15643811, B = 9010835218, arrivals 195/157. -/
theorem cell11_arrivals :
    iter 195 9010835218 = 1 ∧ iter 157 81097516961 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9010835218 ↔ P 81097516961 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 194, value 2. -/
theorem cell11_meet : iter 194 9010835218 = iter 194 81097516961 := by
  decide +kernel
/-- Cell 12 at j = 3819: u = 7331 + 3819*8192 = 31292579, B = 18024525586, arrivals 142/142. -/
theorem cell12_arrivals :
    iter 142 18024525586 = 1 ∧ iter 142 162220730273 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18024525586 ↔ P 162220730273 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 113, value 911. -/
theorem cell12_meet : iter 113 18024525586 = iter 113 162220730273 := by
  decide +kernel
/-- Cell 13 at j = 3819: u = 3235 + 3819*16384 = 62573731, B = 36042469138, arrivals 216/216. -/
theorem cell13_arrivals :
    iter 216 36042469138 = 1 ∧ iter 216 324382222241 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 36042469138 ↔ P 324382222241 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 45, value 32146400. -/
theorem cell13_meet : iter 45 36042469138 = iter 45 324382222241 := by
  decide +kernel
/-- Cell 14 at j = 3819: u = 11427 + 3819*32768 = 125152419, B = 72087793426, arrivals 179/160. -/
theorem cell14_arrivals :
    iter 179 72087793426 = 1 ∧ iter 160 648790140833 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 72087793426 ↔ P 648790140833 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 72087793426 ≠ iter k 648790140833 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 3819: u = 27811 + 3819*131072 = 500591779, B = 288340864786, arrivals 219/219. -/
theorem cell16_arrivals :
    iter 219 288340864786 = 1 ∧ iter 219 2595067783073 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 288340864786 ↔ P 2595067783073 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 76, value 5155067. -/
theorem cell16_meet : iter 76 288340864786 = iter 76 2595067783073 := by
  decide +kernel
/-- Cell 17 at j = 3819: u = 224419 + 3819*262144 = 1001352355, B = 576778956562, arrivals 174/204. -/
theorem cell17_arrivals :
    iter 174 576778956562 = 1 ∧ iter 204 5191010609057 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 576778956562 ↔ P 5191010609057 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 203, value 2. -/
theorem cell17_meet : iter 203 576778956562 = iter 203 5191010609057 := by
  decide +kernel
/-- Cell 18 at j = 3819: u = 93347 + 3819*524288 = 2002349219, B = 1153353150226, arrivals 148/164. -/
theorem cell18_arrivals :
    iter 148 1153353150226 = 1 ∧ iter 164 10380178352033 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1153353150226 ↔ P 10380178352033 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 163, value 2. -/
theorem cell18_meet : iter 163 1153353150226 = iter 163 10380178352033 := by
  decide +kernel
/-- Cell 28 at j = 3819: u = 409824419 + 3819*452984832 = 1730358897827, B = 996686725148434, arrivals 153/153. -/
theorem cell28_arrivals :
    iter 153 996686725148434 = 1 ∧ iter 153 8970180526335905 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 996686725148434 ↔ P 8970180526335905 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 55, value 70317194519. -/
theorem cell28_meet : iter 55 996686725148434 = iter 55 8970180526335905 := by
  decide +kernel
/-- The 2 opposite-parity cells at j = 3819: [1, 14]. -/
theorem never_meet_cells (k : Nat) :
    iter k 8799634 ≠ iter k 79196705 ∧
    iter k 72087793426 ≠ iter k 648790140833 :=
  ⟨cell1_never_meet k, cell14_never_meet k⟩

end GuardedOutstandingJ3819
