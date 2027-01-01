set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1737.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1737, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1737 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1737.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1737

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










/-- Cell 0 at j = 1737: u = 0 + 1737*2 = 3474, B = 2001106, arrivals 67/178. -/
theorem cell0_arrivals :
    iter 67 2001106 = 1 ∧ iter 178 18009953 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2001106 ↔ P 18009953 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 2001106 ≠ iter k 18009953 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 1737: u = 1 + 1737*4 = 6949, B = 4002706, arrivals 103/79. -/
theorem cell1_arrivals :
    iter 103 4002706 = 1 ∧ iter 79 36024353 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4002706 ↔ P 36024353 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 102, value 2. -/
theorem cell1_meet : iter 102 4002706 = iter 102 36024353 := by
  decide +kernel
/-- Cell 2 at j = 1737: u = 7 + 1737*8 = 13903, B = 8008210, arrivals 169/96. -/
theorem cell2_arrivals :
    iter 169 8008210 = 1 ∧ iter 96 72073889 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8008210 ↔ P 72073889 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 8008210 ≠ iter k 72073889 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 1737: u = 11 + 1737*16 = 27803, B = 16014610, arrivals 97/67. -/
theorem cell3_arrivals :
    iter 97 16014610 = 1 ∧ iter 67 144131489 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16014610 ↔ P 144131489 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 96, value 2. -/
theorem cell3_meet : iter 96 16014610 = iter 96 144131489 := by
  decide +kernel
/-- Cell 4 at j = 1737: u = 19 + 1737*32 = 55603, B = 32027410, arrivals 171/114. -/
theorem cell4_arrivals :
    iter 171 32027410 = 1 ∧ iter 114 288246689 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 32027410 ↔ P 288246689 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 32027410 ≠ iter k 288246689 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 1737: u = 3 + 1737*64 = 111171, B = 64034578, arrivals 199/199. -/
theorem cell5_arrivals :
    iter 199 64034578 = 1 ∧ iter 199 576311201 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 64034578 ↔ P 576311201 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 21, value 16227056. -/
theorem cell5_meet : iter 21 64034578 = iter 21 576311201 := by
  decide +kernel
/-- Cell 6 at j = 1737: u = 99 + 1737*128 = 222435, B = 128122642, arrivals 116/116. -/
theorem cell6_arrivals :
    iter 116 128122642 = 1 ∧ iter 116 1153103777 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 128122642 ↔ P 1153103777 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 20, value 21645110. -/
theorem cell6_meet : iter 20 128122642 = iter 20 1153103777 := by
  decide +kernel
/-- Cell 7 at j = 1737: u = 35 + 1737*256 = 444707, B = 256151314, arrivals 74/74. -/
theorem cell7_arrivals :
    iter 74 256151314 = 1 ∧ iter 74 2305361825 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 256151314 ↔ P 2305361825 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 17, value 38466083. -/
theorem cell7_meet : iter 17 256151314 = iter 17 2305361825 := by
  decide +kernel
/-- Cell 8 at j = 1737: u = 419 + 1737*512 = 889763, B = 512503570, arrivals 75/75. -/
theorem cell8_arrivals :
    iter 75 512503570 = 1 ∧ iter 75 4612532129 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 512503570 ↔ P 4612532129 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 20, value 28860878. -/
theorem cell8_meet : iter 20 512503570 = iter 20 4612532129 := by
  decide +kernel
/-- Cell 9 at j = 1737: u = 675 + 1737*1024 = 1779363, B = 1024913170, arrivals 87/87. -/
theorem cell9_arrivals :
    iter 87 1024913170 = 1 ∧ iter 87 9224218529 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1024913170 ↔ P 9224218529 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 21, value 28858232. -/
theorem cell9_meet : iter 21 1024913170 = iter 21 9224218529 := by
  decide +kernel
/-- Cell 10 at j = 1737: u = 163 + 1737*2048 = 3557539, B = 2049142546, arrivals 112/215. -/
theorem cell10_arrivals :
    iter 112 2049142546 = 1 ∧ iter 215 18442282913 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2049142546 ↔ P 18442282913 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 2049142546 ≠ iter k 18442282913 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 1737: u = 1187 + 1737*4096 = 7115939, B = 4098780946, arrivals 124/143. -/
theorem cell11_arrivals :
    iter 124 4098780946 = 1 ∧ iter 143 36889028513 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4098780946 ↔ P 36889028513 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 4098780946 ≠ iter k 36889028513 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 1737: u = 7331 + 1737*8192 = 14236835, B = 8200417042, arrivals 179/171. -/
theorem cell12_arrivals :
    iter 179 8200417042 = 1 ∧ iter 171 73803753377 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8200417042 ↔ P 73803753377 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 178, value 2. -/
theorem cell12_meet : iter 178 8200417042 = iter 178 73803753377 := by
  decide +kernel
/-- Cell 13 at j = 1737: u = 3235 + 1737*16384 = 28462243, B = 16394252050, arrivals 115/115. -/
theorem cell13_arrivals :
    iter 115 16394252050 = 1 ∧ iter 115 147548268449 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16394252050 ↔ P 147548268449 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 59, value 1951814. -/
theorem cell13_meet : iter 59 16394252050 = iter 59 147548268449 := by
  decide +kernel
/-- Cell 14 at j = 1737: u = 11427 + 1737*32768 = 56929443, B = 32791359250, arrivals 181/246. -/
theorem cell14_arrivals :
    iter 181 32791359250 = 1 ∧ iter 246 295122233249 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 32791359250 ↔ P 295122233249 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 32791359250 ≠ iter k 295122233249 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 1737: u = 27811 + 1737*131072 = 227699875, B = 131155128082, arrivals 118/126. -/
theorem cell16_arrivals :
    iter 118 131155128082 = 1 ∧ iter 126 1180396152737 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 131155128082 ↔ P 1180396152737 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 125, value 2. -/
theorem cell16_meet : iter 125 131155128082 = iter 125 1180396152737 := by
  decide +kernel
/-- Cell 17 at j = 1737: u = 224419 + 1737*262144 = 455568547, B = 262407483154, arrivals 184/184. -/
theorem cell17_arrivals :
    iter 184 262407483154 = 1 ∧ iter 184 2361667348385 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 262407483154 ↔ P 2361667348385 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 85, value 9164. -/
theorem cell17_meet : iter 85 262407483154 = iter 85 2361667348385 := by
  decide +kernel
/-- Cell 18 at j = 1737: u = 93347 + 1737*524288 = 910781603, B = 524610203410, arrivals 212/212. -/
theorem cell18_arrivals :
    iter 212 524610203410 = 1 ∧ iter 212 4721491830689 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 524610203410 ↔ P 4721491830689 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 99, value 7337. -/
theorem cell18_meet : iter 99 524610203410 = iter 99 4721491830689 := by
  decide +kernel
/-- Cell 28 at j = 1737: u = 409824419 + 1737*452984832 = 787244477603, B = 453452819099410, arrivals 255/201. -/
theorem cell28_arrivals :
    iter 255 453452819099410 = 1 ∧ iter 201 4081075371894689 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 453452819099410 ↔ P 4081075371894689 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 254, value 2. -/
theorem cell28_meet : iter 254 453452819099410 = iter 254 4081075371894689 := by
  decide +kernel
/-- The 6 opposite-parity cells at j = 1737: [0, 2, 4, 10, 11, 14]. -/
theorem never_meet_cells (k : Nat) :
    iter k 2001106 ≠ iter k 18009953 ∧
    iter k 8008210 ≠ iter k 72073889 ∧
    iter k 32027410 ≠ iter k 288246689 ∧
    iter k 2049142546 ≠ iter k 18442282913 ∧
    iter k 4098780946 ≠ iter k 36889028513 ∧
    iter k 32791359250 ≠ iter k 295122233249 :=
  ⟨cell0_never_meet k, cell2_never_meet k, cell4_never_meet k, cell10_never_meet k, cell11_never_meet k, cell14_never_meet k⟩

end GuardedOutstandingJ1737
