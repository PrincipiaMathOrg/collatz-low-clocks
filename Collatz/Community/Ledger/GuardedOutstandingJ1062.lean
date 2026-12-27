set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1062.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1062, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1062 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1062.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1062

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










/-- Cell 0 at j = 1062: u = 0 + 1062*2 = 2124, B = 1223506, arrivals 125/171. -/
theorem cell0_arrivals :
    iter 125 1223506 = 1 ∧ iter 171 11011553 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1223506 ↔ P 11011553 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 170, value 2. -/
theorem cell0_meet : iter 170 1223506 = iter 170 11011553 := by
  decide +kernel
/-- Cell 1 at j = 1062: u = 1 + 1062*4 = 4249, B = 2447506, arrivals 96/80. -/
theorem cell1_arrivals :
    iter 96 2447506 = 1 ∧ iter 80 22027553 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2447506 ↔ P 22027553 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 95, value 2. -/
theorem cell1_meet : iter 95 2447506 = iter 95 22027553 := by
  decide +kernel
/-- Cell 2 at j = 1062: u = 7 + 1062*8 = 8503, B = 4897810, arrivals 116/116. -/
theorem cell2_arrivals :
    iter 116 4897810 = 1 ∧ iter 116 44080289 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4897810 ↔ P 44080289 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 98, value 101. -/
theorem cell2_meet : iter 98 4897810 = iter 98 44080289 := by
  decide +kernel
/-- Cell 3 at j = 1062: u = 11 + 1062*16 = 17003, B = 9793810, arrivals 79/117. -/
theorem cell3_arrivals :
    iter 79 9793810 = 1 ∧ iter 117 88144289 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9793810 ↔ P 88144289 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 116, value 2. -/
theorem cell3_meet : iter 116 9793810 = iter 116 88144289 := by
  decide +kernel
/-- Cell 4 at j = 1062: u = 19 + 1062*32 = 34003, B = 19585810, arrivals 118/118. -/
theorem cell4_arrivals :
    iter 118 19585810 = 1 ∧ iter 118 176272289 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19585810 ↔ P 176272289 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 96, value 533. -/
theorem cell4_meet : iter 96 19585810 = iter 96 176272289 := by
  decide +kernel
/-- Cell 5 at j = 1062: u = 3 + 1062*64 = 67971, B = 39151378, arrivals 100/81. -/
theorem cell5_arrivals :
    iter 100 39151378 = 1 ∧ iter 81 352362401 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 39151378 ↔ P 352362401 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 39151378 ≠ iter k 352362401 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 1062: u = 99 + 1062*128 = 136035, B = 78356242, arrivals 131/158. -/
theorem cell6_arrivals :
    iter 131 78356242 = 1 ∧ iter 158 705206177 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 78356242 ↔ P 705206177 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 78356242 ≠ iter k 705206177 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 1062: u = 35 + 1062*256 = 271907, B = 156618514, arrivals 159/102. -/
theorem cell7_arrivals :
    iter 159 156618514 = 1 ∧ iter 102 1409566625 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 156618514 ↔ P 1409566625 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 156618514 ≠ iter k 1409566625 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 1062: u = 419 + 1062*512 = 544163, B = 313437970, arrivals 122/122. -/
theorem cell8_arrivals :
    iter 122 313437970 = 1 ∧ iter 122 2820941729 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 313437970 ↔ P 2820941729 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 107, value 38. -/
theorem cell8_meet : iter 107 313437970 = iter 107 2820941729 := by
  decide +kernel
/-- Cell 9 at j = 1062: u = 675 + 1062*1024 = 1088163, B = 626781970, arrivals 161/199. -/
theorem cell9_arrivals :
    iter 161 626781970 = 1 ∧ iter 199 5641037729 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 626781970 ↔ P 5641037729 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 198, value 2. -/
theorem cell9_meet : iter 198 626781970 = iter 198 5641037729 := by
  decide +kernel
/-- Cell 10 at j = 1062: u = 163 + 1062*2048 = 2175139, B = 1252880146, arrivals 162/135. -/
theorem cell10_arrivals :
    iter 162 1252880146 = 1 ∧ iter 135 11275921313 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1252880146 ↔ P 11275921313 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 1252880146 ≠ iter k 11275921313 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 1062: u = 1187 + 1062*4096 = 4351139, B = 2506256146, arrivals 152/125. -/
theorem cell11_arrivals :
    iter 152 2506256146 = 1 ∧ iter 125 22556305313 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2506256146 ↔ P 22556305313 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 2506256146 ≠ iter k 22556305313 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 1062: u = 7331 + 1062*8192 = 8707235, B = 5015367442, arrivals 145/202. -/
theorem cell12_arrivals :
    iter 145 5015367442 = 1 ∧ iter 202 45138306977 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5015367442 ↔ P 45138306977 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 5015367442 ≠ iter k 45138306977 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 1062: u = 3235 + 1062*16384 = 17403043, B = 10024152850, arrivals 157/157. -/
theorem cell13_arrivals :
    iter 157 10024152850 = 1 ∧ iter 157 90217375649 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10024152850 ↔ P 90217375649 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 108, value 145496. -/
theorem cell13_meet : iter 108 10024152850 = iter 108 90217375649 := by
  decide +kernel
/-- Cell 14 at j = 1062: u = 11427 + 1062*32768 = 34811043, B = 20051160850, arrivals 185/158. -/
theorem cell14_arrivals :
    iter 185 20051160850 = 1 ∧ iter 158 180460447649 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 20051160850 ↔ P 180460447649 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 20051160850 ≠ iter k 180460447649 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 1062: u = 27811 + 1062*131072 = 139226275, B = 80194334482, arrivals 141/187. -/
theorem cell16_arrivals :
    iter 141 80194334482 = 1 ∧ iter 187 721749010337 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 80194334482 ↔ P 721749010337 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 186, value 2. -/
theorem cell16_meet : iter 186 80194334482 = iter 186 721749010337 := by
  decide +kernel
/-- Cell 17 at j = 1062: u = 224419 + 1062*262144 = 278621347, B = 160485895954, arrivals 131/169. -/
theorem cell17_arrivals :
    iter 131 160485895954 = 1 ∧ iter 169 1444373063585 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 160485895954 ↔ P 1444373063585 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 168, value 2. -/
theorem cell17_meet : iter 168 160485895954 = iter 168 1444373063585 := by
  decide +kernel
/-- Cell 18 at j = 1062: u = 93347 + 1062*524288 = 556887203, B = 320767029010, arrivals 113/197. -/
theorem cell18_arrivals :
    iter 113 320767029010 = 1 ∧ iter 197 2886903261089 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 320767029010 ↔ P 2886903261089 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 196, value 2. -/
theorem cell18_meet : iter 196 320767029010 = iter 196 2886903261089 := by
  decide +kernel
/-- Cell 28 at j = 1062: u = 409824419 + 1062*452984832 = 481479716003, B = 277332316417810, arrivals 202/232. -/
theorem cell28_arrivals :
    iter 202 277332316417810 = 1 ∧ iter 232 2495990847760289 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 277332316417810 ↔ P 2495990847760289 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 231, value 2. -/
theorem cell28_meet : iter 231 277332316417810 = iter 231 2495990847760289 := by
  decide +kernel
/-- The 7 opposite-parity cells at j = 1062: [5, 6, 7, 10, 11, 12, 14]. -/
theorem never_meet_cells (k : Nat) :
    iter k 39151378 ≠ iter k 352362401 ∧
    iter k 78356242 ≠ iter k 705206177 ∧
    iter k 156618514 ≠ iter k 1409566625 ∧
    iter k 1252880146 ≠ iter k 11275921313 ∧
    iter k 2506256146 ≠ iter k 22556305313 ∧
    iter k 5015367442 ≠ iter k 45138306977 ∧
    iter k 20051160850 ≠ iter k 180460447649 :=
  ⟨cell5_never_meet k, cell6_never_meet k, cell7_never_meet k, cell10_never_meet k, cell11_never_meet k, cell12_never_meet k, cell14_never_meet k⟩

end GuardedOutstandingJ1062
