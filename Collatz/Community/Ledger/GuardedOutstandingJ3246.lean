set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3246.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3246, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3246 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3246.  For the 3 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3246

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










/-- Cell 0 at j = 3246: u = 0 + 3246*2 = 6492, B = 3739474, arrivals 160/152. -/
theorem cell0_arrivals :
    iter 160 3739474 = 1 ∧ iter 152 33655265 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3739474 ↔ P 33655265 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 159, value 2. -/
theorem cell0_meet : iter 159 3739474 = iter 159 33655265 := by
  decide +kernel
/-- Cell 1 at j = 3246: u = 1 + 3246*4 = 12985, B = 7479442, arrivals 77/77. -/
theorem cell1_arrivals :
    iter 77 7479442 = 1 ∧ iter 77 67314977 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7479442 ↔ P 67314977 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 33, value 112448. -/
theorem cell1_meet : iter 33 7479442 = iter 33 67314977 := by
  decide +kernel
/-- Cell 2 at j = 3246: u = 7 + 3246*8 = 25975, B = 14961682, arrivals 78/154. -/
theorem cell2_arrivals :
    iter 78 14961682 = 1 ∧ iter 154 134655137 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14961682 ↔ P 134655137 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 153, value 2. -/
theorem cell2_meet : iter 153 14961682 = iter 153 134655137 := by
  decide +kernel
/-- Cell 3 at j = 3246: u = 11 + 3246*16 = 51947, B = 29921554, arrivals 125/163. -/
theorem cell3_arrivals :
    iter 125 29921554 = 1 ∧ iter 163 269293985 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 29921554 ↔ P 269293985 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 162, value 2. -/
theorem cell3_meet : iter 162 29921554 = iter 162 269293985 := by
  decide +kernel
/-- Cell 4 at j = 3246: u = 19 + 3246*32 = 103891, B = 59841298, arrivals 156/194. -/
theorem cell4_arrivals :
    iter 156 59841298 = 1 ∧ iter 194 538571681 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 59841298 ↔ P 538571681 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 193, value 2. -/
theorem cell4_meet : iter 193 59841298 = iter 193 538571681 := by
  decide +kernel
/-- Cell 5 at j = 3246: u = 3 + 3246*64 = 207747, B = 119662354, arrivals 127/127. -/
theorem cell5_arrivals :
    iter 127 119662354 = 1 ∧ iter 127 1076961185 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 119662354 ↔ P 1076961185 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 80, value 3611. -/
theorem cell5_meet : iter 80 119662354 = iter 80 1076961185 := by
  decide +kernel
/-- Cell 6 at j = 3246: u = 99 + 3246*128 = 415587, B = 239378194, arrivals 158/158. -/
theorem cell6_arrivals :
    iter 158 239378194 = 1 ∧ iter 158 2154403745 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 239378194 ↔ P 2154403745 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 29, value 2132615. -/
theorem cell6_meet : iter 29 239378194 = iter 29 2154403745 := by
  decide +kernel
/-- Cell 7 at j = 3246: u = 35 + 3246*256 = 831011, B = 478662418, arrivals 178/178. -/
theorem cell7_arrivals :
    iter 178 478662418 = 1 ∧ iter 178 4307961761 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 478662418 ↔ P 4307961761 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 27, value 17057567. -/
theorem cell7_meet : iter 27 478662418 = iter 27 4307961761 := by
  decide +kernel
/-- Cell 8 at j = 3246: u = 419 + 3246*512 = 1662371, B = 957525778, arrivals 149/149. -/
theorem cell8_arrivals :
    iter 149 957525778 = 1 ∧ iter 149 8617732001 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 957525778 ↔ P 8617732001 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 19, value 107843285. -/
theorem cell8_meet : iter 19 957525778 = iter 19 8617732001 := by
  decide +kernel
/-- Cell 9 at j = 3246: u = 675 + 3246*1024 = 3324579, B = 1914957586, arrivals 131/131. -/
theorem cell9_arrivals :
    iter 131 1914957586 = 1 ∧ iter 131 17234618273 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1914957586 ↔ P 17234618273 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 94, value 7715. -/
theorem cell9_meet : iter 94 1914957586 = iter 94 17234618273 := by
  decide +kernel
/-- Cell 10 at j = 3246: u = 163 + 3246*2048 = 6647971, B = 3829231378, arrivals 162/170. -/
theorem cell10_arrivals :
    iter 162 3829231378 = 1 ∧ iter 170 34463082401 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3829231378 ↔ P 34463082401 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 169, value 2. -/
theorem cell10_meet : iter 169 3829231378 = iter 169 34463082401 := by
  decide +kernel
/-- Cell 11 at j = 3246: u = 1187 + 3246*4096 = 13296803, B = 7658958610, arrivals 163/163. -/
theorem cell11_arrivals :
    iter 163 7658958610 = 1 ∧ iter 163 68930627489 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7658958610 ↔ P 68930627489 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 48, value 2561645. -/
theorem cell11_meet : iter 48 7658958610 = iter 48 68930627489 := by
  decide +kernel
/-- Cell 12 at j = 3246: u = 7331 + 3246*8192 = 26598563, B = 15320772370, arrivals 137/210. -/
theorem cell12_arrivals :
    iter 137 15320772370 = 1 ∧ iter 210 137886951329 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15320772370 ↔ P 137886951329 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 15320772370 ≠ iter k 137886951329 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 3246: u = 3235 + 3246*16384 = 53185699, B = 30634962706, arrivals 135/184. -/
theorem cell13_arrivals :
    iter 135 30634962706 = 1 ∧ iter 184 275714664353 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 30634962706 ↔ P 275714664353 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 30634962706 ≠ iter k 275714664353 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 3246: u = 11427 + 3246*32768 = 106376355, B = 61272780562, arrivals 174/174. -/
theorem cell14_arrivals :
    iter 174 61272780562 = 1 ∧ iter 174 551455025057 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 61272780562 ↔ P 551455025057 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 164, value 11. -/
theorem cell14_meet : iter 164 61272780562 = iter 164 551455025057 := by
  decide +kernel
/-- Cell 16 at j = 3246: u = 27811 + 3246*131072 = 425487523, B = 245080813330, arrivals 176/176. -/
theorem cell16_arrivals :
    iter 176 245080813330 = 1 ∧ iter 176 2205727319969 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 245080813330 ↔ P 2205727319969 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 34, value 614086481. -/
theorem cell16_meet : iter 34 245080813330 = iter 34 2205727319969 := by
  decide +kernel
/-- Cell 17 at j = 3246: u = 224419 + 3246*262144 = 851143843, B = 490258853650, arrivals 107/223. -/
theorem cell17_arrivals :
    iter 107 490258853650 = 1 ∧ iter 223 4412329682849 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 490258853650 ↔ P 4412329682849 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 222, value 2. -/
theorem cell17_meet : iter 222 490258853650 = iter 222 4412329682849 := by
  decide +kernel
/-- Cell 18 at j = 3246: u = 93347 + 3246*524288 = 1701932195, B = 980312944402, arrivals 140/178. -/
theorem cell18_arrivals :
    iter 140 980312944402 = 1 ∧ iter 178 8822816499617 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 980312944402 ↔ P 8822816499617 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 177, value 2. -/
theorem cell18_meet : iter 177 980312944402 = iter 177 8822816499617 := by
  decide +kernel
/-- Cell 28 at j = 3246: u = 409824419 + 3246*452984832 = 1470798589091, B = 847179987316498, arrivals 229/148. -/
theorem cell28_arrivals :
    iter 229 847179987316498 = 1 ∧ iter 148 7624619885848481 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 847179987316498 ↔ P 7624619885848481 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 847179987316498 ≠ iter k 7624619885848481 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 3 opposite-parity cells at j = 3246: [12, 13, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 15320772370 ≠ iter k 137886951329 ∧
    iter k 30634962706 ≠ iter k 275714664353 ∧
    iter k 847179987316498 ≠ iter k 7624619885848481 :=
  ⟨cell12_never_meet k, cell13_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ3246
