set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1842.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1842, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1842 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1842.  For the 9 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1842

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










/-- Cell 0 at j = 1842: u = 0 + 1842*2 = 3684, B = 2122066, arrivals 129/148. -/
theorem cell0_arrivals :
    iter 129 2122066 = 1 ∧ iter 148 19098593 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2122066 ↔ P 19098593 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 2122066 ≠ iter k 19098593 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 1842: u = 1 + 1842*4 = 7369, B = 4244626, arrivals 138/76. -/
theorem cell1_arrivals :
    iter 138 4244626 = 1 ∧ iter 76 38201633 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4244626 ↔ P 38201633 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 137, value 2. -/
theorem cell1_meet : iter 137 4244626 = iter 137 38201633 := by
  decide +kernel
/-- Cell 2 at j = 1842: u = 7 + 1842*8 = 14743, B = 8492050, arrivals 74/101. -/
theorem cell2_arrivals :
    iter 74 8492050 = 1 ∧ iter 101 76428449 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8492050 ↔ P 76428449 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 8492050 ≠ iter k 76428449 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 1842: u = 11 + 1842*16 = 29483, B = 16982290, arrivals 124/151. -/
theorem cell3_arrivals :
    iter 124 16982290 = 1 ∧ iter 151 152840609 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16982290 ↔ P 152840609 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 16982290 ≠ iter k 152840609 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 1842: u = 19 + 1842*32 = 58963, B = 33962770, arrivals 152/179. -/
theorem cell4_arrivals :
    iter 152 33962770 = 1 ∧ iter 179 305664929 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 33962770 ↔ P 305664929 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 33962770 ≠ iter k 305664929 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 1842: u = 3 + 1842*64 = 117891, B = 67905298, arrivals 134/153. -/
theorem cell5_arrivals :
    iter 134 67905298 = 1 ∧ iter 153 611147681 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 67905298 ↔ P 611147681 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 67905298 ≠ iter k 611147681 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 1842: u = 99 + 1842*128 = 235875, B = 135864082, arrivals 116/116. -/
theorem cell6_arrivals :
    iter 116 135864082 = 1 ∧ iter 116 1222776737 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 135864082 ↔ P 1222776737 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 74, value 87446. -/
theorem cell6_meet : iter 74 135864082 = iter 74 1222776737 := by
  decide +kernel
/-- Cell 7 at j = 1842: u = 35 + 1842*256 = 471587, B = 271634194, arrivals 82/128. -/
theorem cell7_arrivals :
    iter 82 271634194 = 1 ∧ iter 128 2444707745 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 271634194 ↔ P 2444707745 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 127, value 2. -/
theorem cell7_meet : iter 127 271634194 = iter 127 2444707745 := by
  decide +kernel
/-- Cell 8 at j = 1842: u = 419 + 1842*512 = 943523, B = 543469330, arrivals 118/118. -/
theorem cell8_arrivals :
    iter 118 543469330 = 1 ∧ iter 118 4891223969 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 543469330 ↔ P 4891223969 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 20, value 91814006. -/
theorem cell8_meet : iter 20 543469330 = iter 20 4891223969 := by
  decide +kernel
/-- Cell 9 at j = 1842: u = 675 + 1842*1024 = 1886883, B = 1086844690, arrivals 146/157. -/
theorem cell9_arrivals :
    iter 146 1086844690 = 1 ∧ iter 157 9781602209 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1086844690 ↔ P 9781602209 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 1086844690 ≠ iter k 9781602209 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 1842: u = 163 + 1842*2048 = 3772579, B = 2173005586, arrivals 166/120. -/
theorem cell10_arrivals :
    iter 166 2173005586 = 1 ∧ iter 120 19557050273 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2173005586 ↔ P 19557050273 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 165, value 2. -/
theorem cell10_meet : iter 165 2173005586 = iter 165 19557050273 := by
  decide +kernel
/-- Cell 11 at j = 1842: u = 1187 + 1842*4096 = 7546019, B = 4346507026, arrivals 148/167. -/
theorem cell11_arrivals :
    iter 148 4346507026 = 1 ∧ iter 167 39118563233 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4346507026 ↔ P 39118563233 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 4346507026 ≠ iter k 39118563233 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 1842: u = 7331 + 1842*8192 = 15096995, B = 8695869202, arrivals 111/149. -/
theorem cell12_arrivals :
    iter 111 8695869202 = 1 ∧ iter 149 78262822817 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8695869202 ↔ P 78262822817 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 148, value 2. -/
theorem cell12_meet : iter 148 8695869202 = iter 148 78262822817 := by
  decide +kernel
/-- Cell 13 at j = 1842: u = 3235 + 1842*16384 = 30182563, B = 17385156370, arrivals 123/123. -/
theorem cell13_arrivals :
    iter 123 17385156370 = 1 ∧ iter 123 156466407329 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17385156370 ↔ P 156466407329 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 55, value 1226540. -/
theorem cell13_meet : iter 55 17385156370 = iter 55 156466407329 := by
  decide +kernel
/-- Cell 14 at j = 1842: u = 11427 + 1842*32768 = 60370083, B = 34773167890, arrivals 162/151. -/
theorem cell14_arrivals :
    iter 162 34773167890 = 1 ∧ iter 151 312958511009 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 34773167890 ↔ P 312958511009 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 34773167890 ≠ iter k 312958511009 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 1842: u = 27811 + 1842*131072 = 241462435, B = 139082362642, arrivals 153/191. -/
theorem cell16_arrivals :
    iter 153 139082362642 = 1 ∧ iter 191 1251741263777 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 139082362642 ↔ P 1251741263777 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 190, value 2. -/
theorem cell16_meet : iter 190 139082362642 = iter 190 1251741263777 := by
  decide +kernel
/-- Cell 17 at j = 1842: u = 224419 + 1842*262144 = 483093667, B = 278261952274, arrivals 238/154. -/
theorem cell17_arrivals :
    iter 238 278261952274 = 1 ∧ iter 154 2504357570465 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 278261952274 ↔ P 2504357570465 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 237, value 2. -/
theorem cell17_meet : iter 237 278261952274 = iter 237 2504357570465 := by
  decide +kernel
/-- Cell 18 at j = 1842: u = 93347 + 1842*524288 = 965831843, B = 556319141650, arrivals 193/174. -/
theorem cell18_arrivals :
    iter 193 556319141650 = 1 ∧ iter 174 5006872274849 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 556319141650 ↔ P 5006872274849 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 556319141650 ≠ iter k 5006872274849 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 1842: u = 409824419 + 1842*452984832 = 834807884963, B = 480849341738770, arrivals 328/290. -/
theorem cell28_arrivals :
    iter 328 480849341738770 = 1 ∧ iter 290 4327644075648929 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 480849341738770 ↔ P 4327644075648929 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 327, value 2. -/
theorem cell28_meet : iter 327 480849341738770 = iter 327 4327644075648929 := by
  decide +kernel
/-- The 9 opposite-parity cells at j = 1842: [0, 2, 3, 4, 5, 9, 11, 14, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 2122066 ≠ iter k 19098593 ∧
    iter k 8492050 ≠ iter k 76428449 ∧
    iter k 16982290 ≠ iter k 152840609 ∧
    iter k 33962770 ≠ iter k 305664929 ∧
    iter k 67905298 ≠ iter k 611147681 ∧
    iter k 1086844690 ≠ iter k 9781602209 ∧
    iter k 4346507026 ≠ iter k 39118563233 ∧
    iter k 34773167890 ≠ iter k 312958511009 ∧
    iter k 556319141650 ≠ iter k 5006872274849 :=
  ⟨cell0_never_meet k, cell2_never_meet k, cell3_never_meet k, cell4_never_meet k, cell5_never_meet k, cell9_never_meet k, cell11_never_meet k, cell14_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ1842
