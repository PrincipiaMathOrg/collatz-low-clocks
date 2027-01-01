set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2172.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2172, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2172 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2172.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2172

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










/-- Cell 0 at j = 2172: u = 0 + 2172*2 = 4344, B = 2502226, arrivals 123/91. -/
theorem cell0_arrivals :
    iter 123 2502226 = 1 ∧ iter 91 22520033 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2502226 ↔ P 22520033 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 122, value 2. -/
theorem cell0_meet : iter 122 2502226 = iter 122 22520033 := by
  decide +kernel
/-- Cell 1 at j = 2172: u = 1 + 2172*4 = 8689, B = 5004946, arrivals 108/181. -/
theorem cell1_arrivals :
    iter 108 5004946 = 1 ∧ iter 181 45044513 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5004946 ↔ P 45044513 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 5004946 ≠ iter k 45044513 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 2172: u = 7 + 2172*8 = 17383, B = 10012690, arrivals 125/163. -/
theorem cell2_arrivals :
    iter 125 10012690 = 1 ∧ iter 163 90114209 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10012690 ↔ P 90114209 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 162, value 2. -/
theorem cell2_meet : iter 162 10012690 = iter 162 90114209 := by
  decide +kernel
/-- Cell 3 at j = 2172: u = 11 + 2172*16 = 34763, B = 20023570, arrivals 110/183. -/
theorem cell3_arrivals :
    iter 110 20023570 = 1 ∧ iter 183 180212129 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 20023570 ↔ P 180212129 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 20023570 ≠ iter k 180212129 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 2172: u = 19 + 2172*32 = 69523, B = 40045330, arrivals 127/95. -/
theorem cell4_arrivals :
    iter 127 40045330 = 1 ∧ iter 95 360407969 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 40045330 ↔ P 360407969 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 126, value 2. -/
theorem cell4_meet : iter 126 40045330 = iter 126 360407969 := by
  decide +kernel
/-- Cell 5 at j = 2172: u = 3 + 2172*64 = 139011, B = 80070418, arrivals 223/101. -/
theorem cell5_arrivals :
    iter 223 80070418 = 1 ∧ iter 101 720633761 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 80070418 ↔ P 720633761 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 222, value 2. -/
theorem cell5_meet : iter 222 80070418 = iter 222 720633761 := by
  decide +kernel
/-- Cell 6 at j = 2172: u = 99 + 2172*128 = 278115, B = 160194322, arrivals 97/97. -/
theorem cell6_arrivals :
    iter 97 160194322 = 1 ∧ iter 97 1441748897 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 160194322 ↔ P 1441748897 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 27, value 1902890. -/
theorem cell6_meet : iter 27 160194322 = iter 27 1441748897 := by
  decide +kernel
/-- Cell 7 at j = 2172: u = 35 + 2172*256 = 556067, B = 320294674, arrivals 84/84. -/
theorem cell7_arrivals :
    iter 84 320294674 = 1 ∧ iter 84 2882652065 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 320294674 ↔ P 2882652065 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 32065634. -/
theorem cell7_meet : iter 16 320294674 = iter 16 2882652065 := by
  decide +kernel
/-- Cell 8 at j = 2172: u = 419 + 2172*512 = 1112483, B = 640790290, arrivals 99/99. -/
theorem cell8_arrivals :
    iter 99 640790290 = 1 ∧ iter 99 5767112609 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 640790290 ↔ P 5767112609 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 30, value 8563178. -/
theorem cell8_meet : iter 30 640790290 = iter 30 5767112609 := by
  decide +kernel
/-- Cell 9 at j = 2172: u = 675 + 2172*1024 = 2224803, B = 1281486610, arrivals 170/170. -/
theorem cell9_arrivals :
    iter 170 1281486610 = 1 ∧ iter 170 11533379489 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1281486610 ↔ P 11533379489 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 32, value 4281275. -/
theorem cell9_meet : iter 32 1281486610 = iter 32 11533379489 := by
  decide +kernel
/-- Cell 10 at j = 2172: u = 163 + 2172*2048 = 4448419, B = 2562289426, arrivals 133/198. -/
theorem cell10_arrivals :
    iter 133 2562289426 = 1 ∧ iter 198 23060604833 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2562289426 ↔ P 23060604833 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 2562289426 ≠ iter k 23060604833 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 2172: u = 1187 + 2172*4096 = 8897699, B = 5125074706, arrivals 191/102. -/
theorem cell11_arrivals :
    iter 191 5125074706 = 1 ∧ iter 102 46125672353 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5125074706 ↔ P 46125672353 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 5125074706 ≠ iter k 46125672353 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 2172: u = 7331 + 2172*8192 = 17800355, B = 10253004562, arrivals 119/192. -/
theorem cell12_arrivals :
    iter 119 10253004562 = 1 ∧ iter 192 92277041057 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10253004562 ↔ P 92277041057 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 10253004562 ≠ iter k 92277041057 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 2172: u = 3235 + 2172*16384 = 35589283, B = 20499427090, arrivals 193/204. -/
theorem cell13_arrivals :
    iter 193 20499427090 = 1 ∧ iter 204 184494843809 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 20499427090 ↔ P 184494843809 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 20499427090 ≠ iter k 184494843809 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 2172: u = 11427 + 2172*32768 = 71183523, B = 41001709330, arrivals 194/278. -/
theorem cell14_arrivals :
    iter 194 41001709330 = 1 ∧ iter 278 369015383969 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 41001709330 ↔ P 369015383969 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 277, value 2. -/
theorem cell14_meet : iter 277 41001709330 = iter 277 369015383969 := by
  decide +kernel
/-- Cell 16 at j = 2172: u = 27811 + 2172*131072 = 284716195, B = 163996528402, arrivals 207/234. -/
theorem cell16_arrivals :
    iter 207 163996528402 = 1 ∧ iter 234 1475968755617 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 163996528402 ↔ P 1475968755617 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 163996528402 ≠ iter k 1475968755617 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 2172: u = 224419 + 2172*262144 = 569601187, B = 328090283794, arrivals 178/281. -/
theorem cell17_arrivals :
    iter 178 328090283794 = 1 ∧ iter 281 2952812554145 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 328090283794 ↔ P 2952812554145 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 328090283794 ≠ iter k 2952812554145 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 2172: u = 93347 + 2172*524288 = 1138846883, B = 655975804690, arrivals 179/217. -/
theorem cell18_arrivals :
    iter 179 655975804690 = 1 ∧ iter 217 5903782242209 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 655975804690 ↔ P 5903782242209 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 216, value 2. -/
theorem cell18_meet : iter 216 655975804690 = iter 216 5903782242209 := by
  decide +kernel
/-- Cell 28 at j = 2172: u = 409824419 + 2172*452984832 = 984292879523, B = 566952698605330, arrivals 146/146. -/
theorem cell28_arrivals :
    iter 146 566952698605330 = 1 ∧ iter 146 5102574287447969 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 566952698605330 ↔ P 5102574287447969 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 48, value 189625130858. -/
theorem cell28_meet : iter 48 566952698605330 = iter 48 5102574287447969 := by
  decide +kernel
/-- The 8 opposite-parity cells at j = 2172: [1, 3, 10, 11, 12, 13, 16, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 5004946 ≠ iter k 45044513 ∧
    iter k 20023570 ≠ iter k 180212129 ∧
    iter k 2562289426 ≠ iter k 23060604833 ∧
    iter k 5125074706 ≠ iter k 46125672353 ∧
    iter k 10253004562 ≠ iter k 92277041057 ∧
    iter k 20499427090 ≠ iter k 184494843809 ∧
    iter k 163996528402 ≠ iter k 1475968755617 ∧
    iter k 328090283794 ≠ iter k 2952812554145 :=
  ⟨cell1_never_meet k, cell3_never_meet k, cell10_never_meet k, cell11_never_meet k, cell12_never_meet k, cell13_never_meet k, cell16_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ2172
