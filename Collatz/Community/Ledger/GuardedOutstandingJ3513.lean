set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3513.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3513, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3513 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3513.  For the 5 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3513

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










/-- Cell 0 at j = 3513: u = 0 + 3513*2 = 7026, B = 4047058, arrivals 92/149. -/
theorem cell0_arrivals :
    iter 92 4047058 = 1 ∧ iter 149 36423521 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4047058 ↔ P 36423521 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 4047058 ≠ iter k 36423521 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 3513: u = 1 + 3513*4 = 14053, B = 8094610, arrivals 93/145. -/
theorem cell1_arrivals :
    iter 93 8094610 = 1 ∧ iter 145 72851489 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8094610 ↔ P 72851489 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 144, value 2. -/
theorem cell1_meet : iter 144 8094610 = iter 144 72851489 := by
  decide +kernel
/-- Cell 2 at j = 3513: u = 7 + 3513*8 = 28111, B = 16192018, arrivals 113/132. -/
theorem cell2_arrivals :
    iter 113 16192018 = 1 ∧ iter 132 145728161 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16192018 ↔ P 145728161 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 16192018 ≠ iter k 145728161 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 3513: u = 11 + 3513*16 = 56219, B = 32382226, arrivals 152/79. -/
theorem cell3_arrivals :
    iter 152 32382226 = 1 ∧ iter 79 291440033 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 32382226 ↔ P 291440033 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 32382226 ≠ iter k 291440033 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 3513: u = 19 + 3513*32 = 112435, B = 64762642, arrivals 96/164. -/
theorem cell4_arrivals :
    iter 96 64762642 = 1 ∧ iter 164 582863777 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 64762642 ↔ P 582863777 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 163, value 2. -/
theorem cell4_meet : iter 163 64762642 = iter 163 582863777 := by
  decide +kernel
/-- Cell 5 at j = 3513: u = 3 + 3513*64 = 224835, B = 129505042, arrivals 65/165. -/
theorem cell5_arrivals :
    iter 65 129505042 = 1 ∧ iter 165 1165545377 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 129505042 ↔ P 1165545377 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 164, value 2. -/
theorem cell5_meet : iter 164 129505042 = iter 164 1165545377 := by
  decide +kernel
/-- Cell 6 at j = 3513: u = 99 + 3513*128 = 449763, B = 259063570, arrivals 82/82. -/
theorem cell6_arrivals :
    iter 82 259063570 = 1 ∧ iter 82 2331572129 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 259063570 ↔ P 2331572129 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 19, value 29177561. -/
theorem cell6_meet : iter 19 259063570 = iter 19 2331572129 := by
  decide +kernel
/-- Cell 7 at j = 3513: u = 35 + 3513*256 = 899363, B = 518033170, arrivals 148/148. -/
theorem cell7_arrivals :
    iter 148 518033170 = 1 ∧ iter 148 4662298529 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 518033170 ↔ P 4662298529 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 17, value 77792717. -/
theorem cell7_meet : iter 17 518033170 = iter 17 4662298529 := by
  decide +kernel
/-- Cell 8 at j = 3513: u = 419 + 3513*512 = 1799075, B = 1036267282, arrivals 176/168. -/
theorem cell8_arrivals :
    iter 176 1036267282 = 1 ∧ iter 168 9326405537 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1036267282 ↔ P 9326405537 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 175, value 2. -/
theorem cell8_meet : iter 175 1036267282 = iter 175 9326405537 := by
  decide +kernel
/-- Cell 9 at j = 3513: u = 675 + 3513*1024 = 3597987, B = 2072440594, arrivals 139/101. -/
theorem cell9_arrivals :
    iter 139 2072440594 = 1 ∧ iter 101 18651965345 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2072440594 ↔ P 18651965345 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 138, value 2. -/
theorem cell9_meet : iter 138 2072440594 = iter 138 18651965345 := by
  decide +kernel
/-- Cell 10 at j = 3513: u = 163 + 3513*2048 = 7194787, B = 4144197394, arrivals 159/243. -/
theorem cell10_arrivals :
    iter 159 4144197394 = 1 ∧ iter 243 37297776545 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4144197394 ↔ P 37297776545 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 242, value 2. -/
theorem cell10_meet : iter 242 4144197394 = iter 242 37297776545 := by
  decide +kernel
/-- Cell 11 at j = 3513: u = 1187 + 3513*4096 = 14390435, B = 8288890642, arrivals 217/103. -/
theorem cell11_arrivals :
    iter 217 8288890642 = 1 ∧ iter 103 74600015777 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8288890642 ↔ P 74600015777 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 216, value 2. -/
theorem cell11_meet : iter 216 8288890642 = iter 216 74600015777 := by
  decide +kernel
/-- Cell 12 at j = 3513: u = 7331 + 3513*8192 = 28785827, B = 16580636434, arrivals 153/172. -/
theorem cell12_arrivals :
    iter 153 16580636434 = 1 ∧ iter 172 149225727905 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16580636434 ↔ P 149225727905 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 16580636434 ≠ iter k 149225727905 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 3513: u = 3235 + 3513*16384 = 57560227, B = 33154690834, arrivals 162/192. -/
theorem cell13_arrivals :
    iter 162 33154690834 = 1 ∧ iter 192 298392217505 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 33154690834 ↔ P 298392217505 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 191, value 2. -/
theorem cell13_meet : iter 191 33154690834 = iter 191 298392217505 := by
  decide +kernel
/-- Cell 14 at j = 3513: u = 11427 + 3513*32768 = 115125411, B = 66312236818, arrivals 155/174. -/
theorem cell14_arrivals :
    iter 155 66312236818 = 1 ∧ iter 174 596810131361 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 66312236818 ↔ P 596810131361 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 66312236818 ≠ iter k 596810131361 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 3513: u = 27811 + 3513*131072 = 460483747, B = 265238638354, arrivals 176/176. -/
theorem cell16_arrivals :
    iter 176 265238638354 = 1 ∧ iter 176 2387147745185 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 265238638354 ↔ P 2387147745185 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 35, value 996892373. -/
theorem cell16_meet : iter 35 265238638354 = iter 35 2387147745185 := by
  decide +kernel
/-- Cell 17 at j = 3513: u = 224419 + 3513*262144 = 921136291, B = 530574503698, arrivals 185/315. -/
theorem cell17_arrivals :
    iter 185 530574503698 = 1 ∧ iter 315 4775170533281 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 530574503698 ↔ P 4775170533281 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 314, value 2. -/
theorem cell17_meet : iter 314 530574503698 = iter 314 4775170533281 := by
  decide +kernel
/-- Cell 18 at j = 3513: u = 93347 + 3513*524288 = 1841917091, B = 1060944244498, arrivals 178/148. -/
theorem cell18_arrivals :
    iter 178 1060944244498 = 1 ∧ iter 148 9548498200481 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1060944244498 ↔ P 9548498200481 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 177, value 2. -/
theorem cell18_meet : iter 177 1060944244498 = iter 177 9548498200481 := by
  decide +kernel
/-- Cell 28 at j = 3513: u = 409824419 + 3513*452984832 = 1591745539235, B = 916845430599442, arrivals 229/183. -/
theorem cell28_arrivals :
    iter 229 916845430599442 = 1 ∧ iter 183 8251608875394977 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 916845430599442 ↔ P 8251608875394977 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 228, value 2. -/
theorem cell28_meet : iter 228 916845430599442 = iter 228 8251608875394977 := by
  decide +kernel
/-- The 5 opposite-parity cells at j = 3513: [0, 2, 3, 12, 14]. -/
theorem never_meet_cells (k : Nat) :
    iter k 4047058 ≠ iter k 36423521 ∧
    iter k 16192018 ≠ iter k 145728161 ∧
    iter k 32382226 ≠ iter k 291440033 ∧
    iter k 16580636434 ≠ iter k 149225727905 ∧
    iter k 66312236818 ≠ iter k 596810131361 :=
  ⟨cell0_never_meet k, cell2_never_meet k, cell3_never_meet k, cell12_never_meet k, cell14_never_meet k⟩

end GuardedOutstandingJ3513
