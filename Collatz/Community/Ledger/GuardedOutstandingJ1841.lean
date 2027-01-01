set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1841.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1841, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1841 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1841.  For the 2 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1841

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










/-- Cell 0 at j = 1841: u = 0 + 1841*2 = 3682, B = 2120914, arrivals 72/148. -/
theorem cell0_arrivals :
    iter 72 2120914 = 1 ∧ iter 148 19088225 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2120914 ↔ P 19088225 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 147, value 2. -/
theorem cell0_meet : iter 147 2120914 = iter 147 19088225 := by
  decide +kernel
/-- Cell 1 at j = 1841: u = 1 + 1841*4 = 7365, B = 4242322, arrivals 76/76. -/
theorem cell1_arrivals :
    iter 76 4242322 = 1 ∧ iter 76 38180897 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4242322 ↔ P 38180897 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 42, value 10091. -/
theorem cell1_meet : iter 42 4242322 = iter 42 38180897 := by
  decide +kernel
/-- Cell 2 at j = 1841: u = 7 + 1841*8 = 14735, B = 8487442, arrivals 104/196. -/
theorem cell2_arrivals :
    iter 104 8487442 = 1 ∧ iter 196 76386977 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8487442 ↔ P 76386977 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 195, value 2. -/
theorem cell2_meet : iter 195 8487442 = iter 195 76386977 := by
  decide +kernel
/-- Cell 3 at j = 1841: u = 11 + 1841*16 = 29467, B = 16973074, arrivals 132/178. -/
theorem cell3_arrivals :
    iter 132 16973074 = 1 ∧ iter 178 152757665 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16973074 ↔ P 152757665 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 177, value 2. -/
theorem cell3_meet : iter 177 16973074 = iter 177 152757665 := by
  decide +kernel
/-- Cell 4 at j = 1841: u = 19 + 1841*32 = 58931, B = 33944338, arrivals 79/79. -/
theorem cell4_arrivals :
    iter 79 33944338 = 1 ∧ iter 79 305499041 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 33944338 ↔ P 305499041 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 25, value 537617. -/
theorem cell4_meet : iter 25 33944338 = iter 25 305499041 := by
  decide +kernel
/-- Cell 5 at j = 1841: u = 3 + 1841*64 = 117827, B = 67868434, arrivals 153/153. -/
theorem cell5_arrivals :
    iter 153 67868434 = 1 ∧ iter 153 610815905 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 67868434 ↔ P 610815905 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 24, value 6449474. -/
theorem cell5_meet : iter 24 67868434 = iter 24 610815905 := by
  decide +kernel
/-- Cell 6 at j = 1841: u = 99 + 1841*128 = 235747, B = 135790354, arrivals 154/154. -/
theorem cell6_arrivals :
    iter 154 135790354 = 1 ∧ iter 154 1222113185 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 135790354 ↔ P 1222113185 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 31, value 24497498. -/
theorem cell6_meet : iter 31 135790354 = iter 31 1222113185 := by
  decide +kernel
/-- Cell 7 at j = 1841: u = 35 + 1841*256 = 471331, B = 271486738, arrivals 79/79. -/
theorem cell7_arrivals :
    iter 79 271486738 = 1 ∧ iter 79 2443380641 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 271486738 ↔ P 2443380641 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 17, value 40768994. -/
theorem cell7_meet : iter 17 271486738 = iter 17 2443380641 := by
  decide +kernel
/-- Cell 8 at j = 1841: u = 419 + 1841*512 = 943011, B = 543174418, arrivals 156/156. -/
theorem cell8_arrivals :
    iter 156 543174418 = 1 ∧ iter 156 4888569761 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 543174418 ↔ P 4888569761 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 21, value 45882092. -/
theorem cell8_meet : iter 21 543174418 = iter 21 4888569761 := by
  decide +kernel
/-- Cell 9 at j = 1841: u = 675 + 1841*1024 = 1885859, B = 1086254866, arrivals 157/157. -/
theorem cell9_arrivals :
    iter 157 1086254866 = 1 ∧ iter 157 9776293793 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1086254866 ↔ P 9776293793 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 22, value 45878123. -/
theorem cell9_meet : iter 22 1086254866 = iter 22 9776293793 := by
  decide +kernel
/-- Cell 10 at j = 1841: u = 163 + 1841*2048 = 3770531, B = 2171825938, arrivals 158/112. -/
theorem cell10_arrivals :
    iter 158 2171825938 = 1 ∧ iter 112 19546433441 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2171825938 ↔ P 19546433441 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 157, value 2. -/
theorem cell10_meet : iter 157 2171825938 = iter 157 19546433441 := by
  decide +kernel
/-- Cell 11 at j = 1841: u = 1187 + 1841*4096 = 7541923, B = 4344147730, arrivals 159/159. -/
theorem cell11_arrivals :
    iter 159 4344147730 = 1 ∧ iter 159 39097329569 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4344147730 ↔ P 39097329569 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 33, value 65309456. -/
theorem cell11_meet : iter 33 4344147730 = iter 33 39097329569 := by
  decide +kernel
/-- Cell 12 at j = 1841: u = 7331 + 1841*8192 = 15088803, B = 8691150610, arrivals 114/122. -/
theorem cell12_arrivals :
    iter 114 8691150610 = 1 ∧ iter 122 78220355489 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8691150610 ↔ P 78220355489 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 121, value 2. -/
theorem cell12_meet : iter 121 8691150610 = iter 121 78220355489 := by
  decide +kernel
/-- Cell 13 at j = 1841: u = 3235 + 1841*16384 = 30166179, B = 17375719186, arrivals 161/207. -/
theorem cell13_arrivals :
    iter 161 17375719186 = 1 ∧ iter 207 156381472673 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17375719186 ↔ P 156381472673 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 206, value 2. -/
theorem cell13_meet : iter 206 17375719186 = iter 206 156381472673 := by
  decide +kernel
/-- Cell 14 at j = 1841: u = 11427 + 1841*32768 = 60337315, B = 34754293522, arrivals 162/135. -/
theorem cell14_arrivals :
    iter 162 34754293522 = 1 ∧ iter 135 312788641697 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 34754293522 ↔ P 312788641697 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 34754293522 ≠ iter k 312788641697 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 1841: u = 27811 + 1841*131072 = 241331363, B = 139006865170, arrivals 210/210. -/
theorem cell16_arrivals :
    iter 210 139006865170 = 1 ∧ iter 210 1251061786529 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 139006865170 ↔ P 1251061786529 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 110, value 56045. -/
theorem cell16_meet : iter 110 139006865170 = iter 110 1251061786529 := by
  decide +kernel
/-- Cell 17 at j = 1841: u = 224419 + 1841*262144 = 482831523, B = 278110957330, arrivals 146/116. -/
theorem cell17_arrivals :
    iter 146 278110957330 = 1 ∧ iter 116 2502998615969 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 278110957330 ↔ P 2502998615969 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 145, value 2. -/
theorem cell17_meet : iter 145 278110957330 = iter 145 2502998615969 := by
  decide +kernel
/-- Cell 18 at j = 1841: u = 93347 + 1841*524288 = 965307555, B = 556017151762, arrivals 231/120. -/
theorem cell18_arrivals :
    iter 231 556017151762 = 1 ∧ iter 120 5004154365857 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 556017151762 ↔ P 5004154365857 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 556017151762 ≠ iter k 5004154365857 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 1841: u = 409824419 + 1841*452984832 = 834354900131, B = 480588422475538, arrivals 258/198. -/
theorem cell28_arrivals :
    iter 258 480588422475538 = 1 ∧ iter 198 4325295802279841 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 480588422475538 ↔ P 4325295802279841 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 257, value 2. -/
theorem cell28_meet : iter 257 480588422475538 = iter 257 4325295802279841 := by
  decide +kernel
/-- The 2 opposite-parity cells at j = 1841: [14, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 34754293522 ≠ iter k 312788641697 ∧
    iter k 556017151762 ≠ iter k 5004154365857 :=
  ⟨cell14_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ1841
