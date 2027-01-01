set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3032.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3032, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3032 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3032.  For the 5 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3032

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










/-- Cell 0 at j = 3032: u = 0 + 3032*2 = 6064, B = 3492946, arrivals 125/163. -/
theorem cell0_arrivals :
    iter 125 3492946 = 1 ∧ iter 163 31436513 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3492946 ↔ P 31436513 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 162, value 2. -/
theorem cell0_meet : iter 162 3492946 = iter 162 31436513 := by
  decide +kernel
/-- Cell 1 at j = 3032: u = 1 + 3032*4 = 12129, B = 6986386, arrivals 164/191. -/
theorem cell1_arrivals :
    iter 164 6986386 = 1 ∧ iter 191 62877473 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6986386 ↔ P 62877473 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 6986386 ≠ iter k 62877473 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 3032: u = 7 + 3032*8 = 24263, B = 13975570, arrivals 89/127. -/
theorem cell2_arrivals :
    iter 89 13975570 = 1 ∧ iter 127 125780129 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13975570 ↔ P 125780129 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 126, value 2. -/
theorem cell2_meet : iter 126 13975570 = iter 126 125780129 := by
  decide +kernel
/-- Cell 3 at j = 3032: u = 11 + 3032*16 = 48523, B = 27949330, arrivals 109/109. -/
theorem cell3_arrivals :
    iter 109 27949330 = 1 ∧ iter 109 251543969 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 27949330 ↔ P 251543969 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 84, value 1424. -/
theorem cell3_meet : iter 84 27949330 = iter 84 251543969 := by
  decide +kernel
/-- Cell 4 at j = 3032: u = 19 + 3032*32 = 97043, B = 55896850, arrivals 129/259. -/
theorem cell4_arrivals :
    iter 129 55896850 = 1 ∧ iter 259 503071649 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 55896850 ↔ P 503071649 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 258, value 2. -/
theorem cell4_meet : iter 258 55896850 = iter 258 503071649 := by
  decide +kernel
/-- Cell 5 at j = 3032: u = 3 + 3032*64 = 194051, B = 111773458, arrivals 111/149. -/
theorem cell5_arrivals :
    iter 111 111773458 = 1 ∧ iter 149 1005961121 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 111773458 ↔ P 1005961121 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 148, value 2. -/
theorem cell5_meet : iter 148 111773458 = iter 148 1005961121 := by
  decide +kernel
/-- Cell 6 at j = 3032: u = 99 + 3032*128 = 388195, B = 223600402, arrivals 93/77. -/
theorem cell6_arrivals :
    iter 93 223600402 = 1 ∧ iter 77 2012403617 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 223600402 ↔ P 2012403617 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 92, value 2. -/
theorem cell6_meet : iter 92 223600402 = iter 92 2012403617 := by
  decide +kernel
/-- Cell 7 at j = 3032: u = 35 + 3032*256 = 776227, B = 447106834, arrivals 94/94. -/
theorem cell7_arrivals :
    iter 94 447106834 = 1 ∧ iter 94 4023961505 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 447106834 ↔ P 4023961505 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 44761169. -/
theorem cell7_meet : iter 16 447106834 = iter 16 4023961505 := by
  decide +kernel
/-- Cell 8 at j = 3032: u = 419 + 3032*512 = 1552803, B = 894414610, arrivals 141/141. -/
theorem cell8_arrivals :
    iter 141 894414610 = 1 ∧ iter 141 8049731489 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 894414610 ↔ P 8049731489 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 18, value 67156841. -/
theorem cell8_meet : iter 18 894414610 = iter 18 8049731489 := by
  decide +kernel
/-- Cell 9 at j = 3032: u = 675 + 3032*1024 = 3105443, B = 1788735250, arrivals 172/80. -/
theorem cell9_arrivals :
    iter 172 1788735250 = 1 ∧ iter 80 16098617249 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1788735250 ↔ P 16098617249 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 171, value 2. -/
theorem cell9_meet : iter 171 1788735250 = iter 171 16098617249 := by
  decide +kernel
/-- Cell 10 at j = 3032: u = 163 + 3032*2048 = 6209699, B = 3576786706, arrivals 116/265. -/
theorem cell10_arrivals :
    iter 116 3576786706 = 1 ∧ iter 265 32191080353 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3576786706 ↔ P 32191080353 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 3576786706 ≠ iter k 32191080353 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 3032: u = 1187 + 3032*4096 = 12420259, B = 7154069266, arrivals 117/220. -/
theorem cell11_arrivals :
    iter 117 7154069266 = 1 ∧ iter 220 64386623393 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7154069266 ↔ P 64386623393 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 7154069266 ≠ iter k 64386623393 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 3032: u = 7331 + 3032*8192 = 24845475, B = 14310993682, arrivals 99/118. -/
theorem cell12_arrivals :
    iter 99 14310993682 = 1 ∧ iter 118 128798943137 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14310993682 ↔ P 128798943137 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 14310993682 ≠ iter k 128798943137 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 3032: u = 3235 + 3032*16384 = 49679523, B = 28615405330, arrivals 119/203. -/
theorem cell13_arrivals :
    iter 119 28615405330 = 1 ∧ iter 203 257538647969 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 28615405330 ↔ P 257538647969 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 202, value 2. -/
theorem cell13_meet : iter 202 28615405330 = iter 202 257538647969 := by
  decide +kernel
/-- Cell 14 at j = 3032: u = 11427 + 3032*32768 = 99364003, B = 57233665810, arrivals 185/223. -/
theorem cell14_arrivals :
    iter 185 57233665810 = 1 ∧ iter 223 515102992289 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 57233665810 ↔ P 515102992289 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 222, value 2. -/
theorem cell14_meet : iter 222 57233665810 = iter 222 515102992289 := by
  decide +kernel
/-- Cell 16 at j = 3032: u = 27811 + 3032*131072 = 397438115, B = 228924354322, arrivals 141/141. -/
theorem cell16_arrivals :
    iter 141 228924354322 = 1 ∧ iter 141 2060319188897 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 228924354322 ↔ P 2060319188897 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 38, value 322652288. -/
theorem cell16_meet : iter 38 228924354322 = iter 38 2060319188897 := by
  decide +kernel
/-- Cell 17 at j = 3032: u = 224419 + 3032*262144 = 795045027, B = 457945935634, arrivals 150/142. -/
theorem cell17_arrivals :
    iter 150 457945935634 = 1 ∧ iter 142 4121513420705 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 457945935634 ↔ P 4121513420705 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 149, value 2. -/
theorem cell17_meet : iter 149 457945935634 = iter 149 4121513420705 := by
  decide +kernel
/-- Cell 18 at j = 3032: u = 93347 + 3032*524288 = 1589734563, B = 915687108370, arrivals 235/208. -/
theorem cell18_arrivals :
    iter 235 915687108370 = 1 ∧ iter 208 8241183975329 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 915687108370 ↔ P 8241183975329 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 915687108370 ≠ iter k 8241183975329 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 3032: u = 409824419 + 3032*452984832 = 1373859835043, B = 791343264984850, arrivals 156/156. -/
theorem cell28_arrivals :
    iter 156 791343264984850 = 1 ∧ iter 156 7122089384863649 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 791343264984850 ↔ P 7122089384863649 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 40, value 278835245525. -/
theorem cell28_meet : iter 40 791343264984850 = iter 40 7122089384863649 := by
  decide +kernel
/-- The 5 opposite-parity cells at j = 3032: [1, 10, 11, 12, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 6986386 ≠ iter k 62877473 ∧
    iter k 3576786706 ≠ iter k 32191080353 ∧
    iter k 7154069266 ≠ iter k 64386623393 ∧
    iter k 14310993682 ≠ iter k 128798943137 ∧
    iter k 915687108370 ≠ iter k 8241183975329 :=
  ⟨cell1_never_meet k, cell10_never_meet k, cell11_never_meet k, cell12_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ3032
