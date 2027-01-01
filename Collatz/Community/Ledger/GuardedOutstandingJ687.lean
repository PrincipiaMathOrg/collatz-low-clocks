set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 687.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 687, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 687 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 687.  For the 4 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ687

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










/-- Cell 0 at j = 687: u = 0 + 687*2 = 1374, B = 791506, arrivals 69/50. -/
theorem cell0_arrivals :
    iter 69 791506 = 1 ∧ iter 50 7123553 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 791506 ↔ P 7123553 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 791506 ≠ iter k 7123553 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 687: u = 1 + 687*4 = 2749, B = 1583506, arrivals 70/70. -/
theorem cell1_arrivals :
    iter 70 1583506 = 1 ∧ iter 70 14251553 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1583506 ↔ P 14251553 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 60, value 11. -/
theorem cell1_meet : iter 60 1583506 = iter 60 14251553 := by
  decide +kernel
/-- Cell 2 at j = 687: u = 7 + 687*8 = 5503, B = 3169810, arrivals 101/101. -/
theorem cell2_arrivals :
    iter 101 3169810 = 1 ∧ iter 101 28528289 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3169810 ↔ P 28528289 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 35, value 321671. -/
theorem cell2_meet : iter 35 3169810 = iter 35 28528289 := by
  decide +kernel
/-- Cell 3 at j = 687: u = 11 + 687*16 = 11003, B = 6337810, arrivals 56/102. -/
theorem cell3_arrivals :
    iter 56 6337810 = 1 ∧ iter 102 57040289 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6337810 ↔ P 57040289 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 101, value 2. -/
theorem cell3_meet : iter 101 6337810 = iter 101 57040289 := by
  decide +kernel
/-- Cell 4 at j = 687: u = 19 + 687*32 = 22003, B = 12673810, arrivals 195/195. -/
theorem cell4_arrivals :
    iter 195 12673810 = 1 ∧ iter 195 114064289 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12673810 ↔ P 114064289 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 126, value 125. -/
theorem cell4_meet : iter 126 12673810 = iter 126 114064289 := by
  decide +kernel
/-- Cell 5 at j = 687: u = 3 + 687*64 = 43971, B = 25327378, arrivals 196/196. -/
theorem cell5_arrivals :
    iter 196 25327378 = 1 ∧ iter 196 227946401 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 25327378 ↔ P 227946401 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 190, value 20. -/
theorem cell5_meet : iter 190 25327378 = iter 190 227946401 := by
  decide +kernel
/-- Cell 6 at j = 687: u = 99 + 687*128 = 88035, B = 50708242, arrivals 121/89. -/
theorem cell6_arrivals :
    iter 121 50708242 = 1 ∧ iter 89 456374177 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 50708242 ↔ P 456374177 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 120, value 2. -/
theorem cell6_meet : iter 120 50708242 = iter 120 456374177 := by
  decide +kernel
/-- Cell 7 at j = 687: u = 35 + 687*256 = 175907, B = 101322514, arrivals 106/106. -/
theorem cell7_arrivals :
    iter 106 101322514 = 1 ∧ iter 106 911902625 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 101322514 ↔ P 911902625 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 18, value 22823309. -/
theorem cell7_meet : iter 18 101322514 = iter 18 911902625 := by
  decide +kernel
/-- Cell 8 at j = 687: u = 419 + 687*512 = 352163, B = 202845970, arrivals 91/123. -/
theorem cell8_arrivals :
    iter 91 202845970 = 1 ∧ iter 123 1825613729 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 202845970 ↔ P 1825613729 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 122, value 2. -/
theorem cell8_meet : iter 122 202845970 = iter 122 1825613729 := by
  decide +kernel
/-- Cell 9 at j = 687: u = 675 + 687*1024 = 704163, B = 405597970, arrivals 181/219. -/
theorem cell9_arrivals :
    iter 181 405597970 = 1 ∧ iter 219 3650381729 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 405597970 ↔ P 3650381729 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 218, value 2. -/
theorem cell9_meet : iter 218 405597970 = iter 218 3650381729 := by
  decide +kernel
/-- Cell 10 at j = 687: u = 163 + 687*2048 = 1407139, B = 810512146, arrivals 136/201. -/
theorem cell10_arrivals :
    iter 136 810512146 = 1 ∧ iter 201 7294609313 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 810512146 ↔ P 7294609313 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 810512146 ≠ iter k 7294609313 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 687: u = 1187 + 687*4096 = 2815139, B = 1621520146, arrivals 94/156. -/
theorem cell11_arrivals :
    iter 94 1621520146 = 1 ∧ iter 156 14593681313 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1621520146 ↔ P 14593681313 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 155, value 2. -/
theorem cell11_meet : iter 155 1621520146 = iter 155 14593681313 := by
  decide +kernel
/-- Cell 12 at j = 687: u = 7331 + 687*8192 = 5635235, B = 3245895442, arrivals 111/95. -/
theorem cell12_arrivals :
    iter 111 3245895442 = 1 ∧ iter 95 29213058977 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3245895442 ↔ P 29213058977 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 110, value 2. -/
theorem cell12_meet : iter 110 3245895442 = iter 110 29213058977 := by
  decide +kernel
/-- Cell 13 at j = 687: u = 3235 + 687*16384 = 11259043, B = 6485208850, arrivals 158/112. -/
theorem cell13_arrivals :
    iter 158 6485208850 = 1 ∧ iter 112 58366879649 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6485208850 ↔ P 58366879649 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 157, value 2. -/
theorem cell13_meet : iter 157 6485208850 = iter 157 58366879649 := by
  decide +kernel
/-- Cell 14 at j = 687: u = 11427 + 687*32768 = 22523043, B = 12973272850, arrivals 97/186. -/
theorem cell14_arrivals :
    iter 97 12973272850 = 1 ∧ iter 186 116759455649 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12973272850 ↔ P 116759455649 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 12973272850 ≠ iter k 116759455649 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 687: u = 27811 + 687*131072 = 90074275, B = 51882782482, arrivals 99/99. -/
theorem cell16_arrivals :
    iter 99 51882782482 = 1 ∧ iter 99 466945042337 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 51882782482 ↔ P 466945042337 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 48, value 642701. -/
theorem cell16_meet : iter 48 51882782482 = iter 48 466945042337 := by
  decide +kernel
/-- Cell 17 at j = 687: u = 224419 + 687*262144 = 180317347, B = 103862791954, arrivals 132/170. -/
theorem cell17_arrivals :
    iter 132 103862791954 = 1 ∧ iter 170 934765127585 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 103862791954 ↔ P 934765127585 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 169, value 2. -/
theorem cell17_meet : iter 169 103862791954 = iter 169 934765127585 := by
  decide +kernel
/-- Cell 18 at j = 687: u = 93347 + 687*524288 = 360279203, B = 207520821010, arrivals 190/117. -/
theorem cell18_arrivals :
    iter 190 207520821010 = 1 ∧ iter 117 1867687389089 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 207520821010 ↔ P 1867687389089 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 207520821010 ≠ iter k 1867687389089 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 687: u = 409824419 + 687*452984832 = 311610404003, B = 179487592705810, arrivals 206/206. -/
theorem cell28_arrivals :
    iter 206 179487592705810 = 1 ∧ iter 206 1615388334352289 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 179487592705810 ↔ P 1615388334352289 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 47, value 120064189970. -/
theorem cell28_meet : iter 47 179487592705810 = iter 47 1615388334352289 := by
  decide +kernel
/-- The 4 opposite-parity cells at j = 687: [0, 10, 14, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 791506 ≠ iter k 7123553 ∧
    iter k 810512146 ≠ iter k 7294609313 ∧
    iter k 12973272850 ≠ iter k 116759455649 ∧
    iter k 207520821010 ≠ iter k 1867687389089 :=
  ⟨cell0_never_meet k, cell10_never_meet k, cell14_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ687
