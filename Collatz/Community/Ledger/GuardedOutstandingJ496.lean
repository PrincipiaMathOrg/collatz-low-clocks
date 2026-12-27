set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 496.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 496, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 496 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 496.  For the 5 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ496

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










/-- Cell 0 at j = 496: u = 0 + 496*2 = 992, B = 571474, arrivals 86/124. -/
theorem cell0_arrivals :
    iter 86 571474 = 1 ∧ iter 124 5143265 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 571474 ↔ P 5143265 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 123, value 2. -/
theorem cell0_meet : iter 123 571474 = iter 123 5143265 := by
  decide +kernel
/-- Cell 1 at j = 496: u = 1 + 496*4 = 1985, B = 1143442, arrivals 71/55. -/
theorem cell1_arrivals :
    iter 71 1143442 = 1 ∧ iter 55 10290977 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1143442 ↔ P 10290977 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 70, value 2. -/
theorem cell1_meet : iter 70 1143442 = iter 70 10290977 := by
  decide +kernel
/-- Cell 2 at j = 496: u = 7 + 496*8 = 3975, B = 2289682, arrivals 107/88. -/
theorem cell2_arrivals :
    iter 107 2289682 = 1 ∧ iter 88 20607137 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2289682 ↔ P 20607137 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 2289682 ≠ iter k 20607137 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 496: u = 11 + 496*16 = 7947, B = 4577554, arrivals 119/127. -/
theorem cell3_arrivals :
    iter 119 4577554 = 1 ∧ iter 127 41197985 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4577554 ↔ P 41197985 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 126, value 2. -/
theorem cell3_meet : iter 126 4577554 = iter 126 41197985 := by
  decide +kernel
/-- Cell 4 at j = 496: u = 19 + 496*32 = 15891, B = 9153298, arrivals 74/90. -/
theorem cell4_arrivals :
    iter 74 9153298 = 1 ∧ iter 90 82379681 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9153298 ↔ P 82379681 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 89, value 2. -/
theorem cell4_meet : iter 89 9153298 = iter 89 82379681 := by
  decide +kernel
/-- Cell 5 at j = 496: u = 3 + 496*64 = 31747, B = 18286354, arrivals 148/148. -/
theorem cell5_arrivals :
    iter 148 18286354 = 1 ∧ iter 148 164577185 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18286354 ↔ P 164577185 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 21, value 1544654. -/
theorem cell5_meet : iter 21 18286354 = iter 21 164577185 := by
  decide +kernel
/-- Cell 6 at j = 496: u = 99 + 496*128 = 63587, B = 36626194, arrivals 92/141. -/
theorem cell6_arrivals :
    iter 92 36626194 = 1 ∧ iter 141 329635745 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 36626194 ↔ P 329635745 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 36626194 ≠ iter k 329635745 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 496: u = 35 + 496*256 = 127011, B = 73158418, arrivals 234/234. -/
theorem cell7_arrivals :
    iter 234 73158418 = 1 ∧ iter 234 658425761 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 73158418 ↔ P 658425761 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 7324103. -/
theorem cell7_meet : iter 16 73158418 = iter 16 658425761 := by
  decide +kernel
/-- Cell 8 at j = 496: u = 419 + 496*512 = 254371, B = 146517778, arrivals 113/113. -/
theorem cell8_arrivals :
    iter 113 146517778 = 1 ∧ iter 113 1318660001 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 146517778 ↔ P 1318660001 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 18, value 11001242. -/
theorem cell8_meet : iter 18 146517778 = iter 18 1318660001 := by
  decide +kernel
/-- Cell 9 at j = 496: u = 675 + 496*1024 = 508579, B = 292941586, arrivals 217/171. -/
theorem cell9_arrivals :
    iter 217 292941586 = 1 ∧ iter 171 2636474273 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 292941586 ↔ P 2636474273 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 216, value 2. -/
theorem cell9_meet : iter 216 292941586 = iter 216 2636474273 := by
  decide +kernel
/-- Cell 10 at j = 496: u = 163 + 496*2048 = 1015971, B = 585199378, arrivals 191/264. -/
theorem cell10_arrivals :
    iter 191 585199378 = 1 ∧ iter 264 5266794401 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 585199378 ↔ P 5266794401 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 585199378 ≠ iter k 5266794401 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 496: u = 1187 + 496*4096 = 2032803, B = 1170894610, arrivals 181/97. -/
theorem cell11_arrivals :
    iter 181 1170894610 = 1 ∧ iter 97 10538051489 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1170894610 ↔ P 10538051489 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 180, value 2. -/
theorem cell11_meet : iter 180 1170894610 = iter 180 10538051489 := by
  decide +kernel
/-- Cell 12 at j = 496: u = 7331 + 496*8192 = 4070563, B = 2344644370, arrivals 90/98. -/
theorem cell12_arrivals :
    iter 90 2344644370 = 1 ∧ iter 98 21101799329 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2344644370 ↔ P 21101799329 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 97, value 2. -/
theorem cell12_meet : iter 97 2344644370 = iter 97 21101799329 := by
  decide +kernel
/-- Cell 13 at j = 496: u = 3235 + 496*16384 = 8129699, B = 4682706706, arrivals 67/213. -/
theorem cell13_arrivals :
    iter 67 4682706706 = 1 ∧ iter 213 42144360353 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4682706706 ↔ P 42144360353 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 212, value 2. -/
theorem cell13_meet : iter 212 4682706706 = iter 212 42144360353 := by
  decide +kernel
/-- Cell 14 at j = 496: u = 11427 + 496*32768 = 16264355, B = 9368268562, arrivals 138/138. -/
theorem cell14_arrivals :
    iter 138 9368268562 = 1 ∧ iter 138 84314417057 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9368268562 ↔ P 84314417057 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 123, value 38. -/
theorem cell14_meet : iter 123 9368268562 = iter 123 84314417057 := by
  decide +kernel
/-- Cell 16 at j = 496: u = 27811 + 496*131072 = 65039523, B = 37462765330, arrivals 170/224. -/
theorem cell16_arrivals :
    iter 170 37462765330 = 1 ∧ iter 224 337164887969 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 37462765330 ↔ P 337164887969 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 223, value 2. -/
theorem cell16_meet : iter 223 37462765330 = iter 223 337164887969 := by
  decide +kernel
/-- Cell 17 at j = 496: u = 224419 + 496*262144 = 130247843, B = 75022757650, arrivals 190/179. -/
theorem cell17_arrivals :
    iter 190 75022757650 = 1 ∧ iter 179 675204818849 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 75022757650 ↔ P 675204818849 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 75022757650 ≠ iter k 675204818849 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 496: u = 93347 + 496*524288 = 260140195, B = 149840752402, arrivals 72/107. -/
theorem cell18_arrivals :
    iter 72 149840752402 = 1 ∧ iter 107 1348566771617 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 149840752402 ↔ P 1348566771617 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 149840752402 ≠ iter k 1348566771617 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 496: u = 409824419 + 496*452984832 = 225090301091, B = 129652013428498, arrivals 174/174. -/
theorem cell28_arrivals :
    iter 174 129652013428498 = 1 ∧ iter 174 1166868120856481 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 129652013428498 ↔ P 1166868120856481 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 50, value 10840974950. -/
theorem cell28_meet : iter 50 129652013428498 = iter 50 1166868120856481 := by
  decide +kernel
/-- The 5 opposite-parity cells at j = 496: [2, 6, 10, 17, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 2289682 ≠ iter k 20607137 ∧
    iter k 36626194 ≠ iter k 329635745 ∧
    iter k 585199378 ≠ iter k 5266794401 ∧
    iter k 75022757650 ≠ iter k 675204818849 ∧
    iter k 149840752402 ≠ iter k 1348566771617 :=
  ⟨cell2_never_meet k, cell6_never_meet k, cell10_never_meet k, cell17_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ496
