set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3573.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3573, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3573 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3573.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3573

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










/-- Cell 0 at j = 3573: u = 0 + 3573*2 = 7146, B = 4116178, arrivals 95/92. -/
theorem cell0_arrivals :
    iter 95 4116178 = 1 ∧ iter 92 37045601 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4116178 ↔ P 37045601 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 4116178 ≠ iter k 37045601 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 3573: u = 1 + 3573*4 = 14293, B = 8232850, arrivals 93/96. -/
theorem cell1_arrivals :
    iter 93 8232850 = 1 ∧ iter 96 74095649 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8232850 ↔ P 74095649 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 8232850 ≠ iter k 74095649 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 3573: u = 7 + 3573*8 = 28591, B = 16468498, arrivals 178/159. -/
theorem cell2_arrivals :
    iter 178 16468498 = 1 ∧ iter 159 148216481 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16468498 ↔ P 148216481 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 16468498 ≠ iter k 148216481 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 3573: u = 11 + 3573*16 = 57179, B = 32935186, arrivals 95/114. -/
theorem cell3_arrivals :
    iter 95 32935186 = 1 ∧ iter 114 296416673 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 32935186 ↔ P 296416673 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 32935186 ≠ iter k 296416673 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 3573: u = 19 + 3573*32 = 114355, B = 65868562, arrivals 134/199. -/
theorem cell4_arrivals :
    iter 134 65868562 = 1 ∧ iter 199 592817057 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 65868562 ↔ P 592817057 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 65868562 ≠ iter k 592817057 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 3573: u = 3 + 3573*64 = 228675, B = 131716882, arrivals 97/97. -/
theorem cell5_arrivals :
    iter 97 131716882 = 1 ∧ iter 97 1185451937 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 131716882 ↔ P 1185451937 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 22, value 16689242. -/
theorem cell5_meet : iter 22 131716882 = iter 22 1185451937 := by
  decide +kernel
/-- Cell 6 at j = 3573: u = 99 + 3573*128 = 457443, B = 263487250, arrivals 220/98. -/
theorem cell6_arrivals :
    iter 220 263487250 = 1 ∧ iter 98 2371385249 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 263487250 ↔ P 2371385249 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 219, value 2. -/
theorem cell6_meet : iter 219 263487250 = iter 219 2371385249 := by
  decide +kernel
/-- Cell 7 at j = 3573: u = 35 + 3573*256 = 914723, B = 526880530, arrivals 145/72. -/
theorem cell7_arrivals :
    iter 145 526880530 = 1 ∧ iter 72 4741924769 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 526880530 ↔ P 4741924769 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 526880530 ≠ iter k 4741924769 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 3573: u = 419 + 3573*512 = 1829795, B = 1053962002, arrivals 100/100. -/
theorem cell8_arrivals :
    iter 100 1053962002 = 1 ∧ iter 100 9485658017 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1053962002 ↔ P 9485658017 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 23, value 66771344. -/
theorem cell8_meet : iter 23 1053962002 = iter 23 9485658017 := by
  decide +kernel
/-- Cell 9 at j = 3573: u = 675 + 3573*1024 = 3659427, B = 2107830034, arrivals 139/139. -/
theorem cell9_arrivals :
    iter 139 2107830034 = 1 ∧ iter 139 18970470305 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2107830034 ↔ P 18970470305 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 25, value 100152551. -/
theorem cell9_meet : iter 25 2107830034 = iter 25 18970470305 := by
  decide +kernel
/-- Cell 10 at j = 3573: u = 163 + 3573*2048 = 7317667, B = 4214976274, arrivals 159/167. -/
theorem cell10_arrivals :
    iter 159 4214976274 = 1 ∧ iter 167 37934786465 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4214976274 ↔ P 37934786465 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 166, value 2. -/
theorem cell10_meet : iter 166 4214976274 = iter 166 37934786465 := by
  decide +kernel
/-- Cell 11 at j = 3573: u = 1187 + 3573*4096 = 14636195, B = 8430448402, arrivals 103/206. -/
theorem cell11_arrivals :
    iter 103 8430448402 = 1 ∧ iter 206 75874035617 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8430448402 ↔ P 75874035617 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 8430448402 ≠ iter k 75874035617 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 3573: u = 7331 + 3573*8192 = 29277347, B = 16863751954, arrivals 188/234. -/
theorem cell12_arrivals :
    iter 188 16863751954 = 1 ∧ iter 234 151773767585 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16863751954 ↔ P 151773767585 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 233, value 2. -/
theorem cell12_meet : iter 233 16863751954 = iter 233 151773767585 := by
  decide +kernel
/-- Cell 13 at j = 3573: u = 3235 + 3573*16384 = 58543267, B = 33720921874, arrivals 189/189. -/
theorem cell13_arrivals :
    iter 189 33720921874 = 1 ∧ iter 189 303488296865 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 33720921874 ↔ P 303488296865 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 31, value 75104705. -/
theorem cell13_meet : iter 31 33720921874 = iter 31 303488296865 := by
  decide +kernel
/-- Cell 14 at j = 3573: u = 11427 + 3573*32768 = 117091491, B = 67444698898, arrivals 171/109. -/
theorem cell14_arrivals :
    iter 171 67444698898 = 1 ∧ iter 109 607002290081 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 67444698898 ↔ P 607002290081 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 170, value 2. -/
theorem cell14_meet : iter 170 67444698898 = iter 170 607002290081 := by
  decide +kernel
/-- Cell 16 at j = 3573: u = 27811 + 3573*131072 = 468348067, B = 269768486674, arrivals 173/173. -/
theorem cell16_arrivals :
    iter 173 269768486674 = 1 ∧ iter 173 2427916380065 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 269768486674 ↔ P 2427916380065 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 131, value 9188. -/
theorem cell16_meet : iter 131 269768486674 = iter 131 2427916380065 := by
  decide +kernel
/-- Cell 17 at j = 3573: u = 224419 + 3573*262144 = 936864931, B = 539634200338, arrivals 193/239. -/
theorem cell17_arrivals :
    iter 193 539634200338 = 1 ∧ iter 239 4856707803041 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 539634200338 ↔ P 4856707803041 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 238, value 2. -/
theorem cell17_meet : iter 238 539634200338 = iter 238 4856707803041 := by
  decide +kernel
/-- Cell 18 at j = 3573: u = 93347 + 3573*524288 = 1873374371, B = 1079063637778, arrivals 167/240. -/
theorem cell18_arrivals :
    iter 167 1079063637778 = 1 ∧ iter 240 9711572740001 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1079063637778 ↔ P 9711572740001 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 1079063637778 ≠ iter k 9711572740001 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 3573: u = 409824419 + 3573*452984832 = 1618924629155, B = 932500586393362, arrivals 180/180. -/
theorem cell28_arrivals :
    iter 180 932500586393362 = 1 ∧ iter 180 8392505277540257 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 932500586393362 ↔ P 8392505277540257 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 45, value 30803718674. -/
theorem cell28_meet : iter 45 932500586393362 = iter 45 8392505277540257 := by
  decide +kernel
/-- The 8 opposite-parity cells at j = 3573: [0, 1, 2, 3, 4, 7, 11, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 4116178 ≠ iter k 37045601 ∧
    iter k 8232850 ≠ iter k 74095649 ∧
    iter k 16468498 ≠ iter k 148216481 ∧
    iter k 32935186 ≠ iter k 296416673 ∧
    iter k 65868562 ≠ iter k 592817057 ∧
    iter k 526880530 ≠ iter k 4741924769 ∧
    iter k 8430448402 ≠ iter k 75874035617 ∧
    iter k 1079063637778 ≠ iter k 9711572740001 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell2_never_meet k, cell3_never_meet k, cell4_never_meet k, cell7_never_meet k, cell11_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ3573
