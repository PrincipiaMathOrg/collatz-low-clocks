set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1875.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1875, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1875 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1875.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1875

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










/-- Cell 0 at j = 1875: u = 0 + 1875*2 = 3750, B = 2160082, arrivals 80/129. -/
theorem cell0_arrivals :
    iter 80 2160082 = 1 ∧ iter 129 19440737 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2160082 ↔ P 19440737 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 2160082 ≠ iter k 19440737 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 1875: u = 1 + 1875*4 = 7501, B = 4320658, arrivals 92/92. -/
theorem cell1_arrivals :
    iter 92 4320658 = 1 ∧ iter 92 38885921 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4320658 ↔ P 38885921 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 41, value 61661. -/
theorem cell1_meet : iter 41 4320658 = iter 41 38885921 := by
  decide +kernel
/-- Cell 2 at j = 1875: u = 7 + 1875*8 = 15007, B = 8644114, arrivals 150/139. -/
theorem cell2_arrivals :
    iter 150 8644114 = 1 ∧ iter 139 77797025 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8644114 ↔ P 77797025 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 8644114 ≠ iter k 77797025 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 1875: u = 11 + 1875*16 = 30011, B = 17286418, arrivals 83/121. -/
theorem cell3_arrivals :
    iter 83 17286418 = 1 ∧ iter 121 155577761 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17286418 ↔ P 155577761 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 120, value 2. -/
theorem cell3_meet : iter 120 17286418 = iter 120 155577761 := by
  decide +kernel
/-- Cell 4 at j = 1875: u = 19 + 1875*32 = 60019, B = 34571026, arrivals 141/122. -/
theorem cell4_arrivals :
    iter 141 34571026 = 1 ∧ iter 122 311139233 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 34571026 ↔ P 311139233 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 34571026 ≠ iter k 311139233 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 1875: u = 3 + 1875*64 = 120003, B = 69121810, arrivals 134/169. -/
theorem cell5_arrivals :
    iter 134 69121810 = 1 ∧ iter 169 622096289 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 69121810 ↔ P 622096289 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 69121810 ≠ iter k 622096289 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 1875: u = 99 + 1875*128 = 240099, B = 138297106, arrivals 135/97. -/
theorem cell6_arrivals :
    iter 135 138297106 = 1 ∧ iter 97 1244673953 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 138297106 ↔ P 1244673953 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 134, value 2. -/
theorem cell6_meet : iter 134 138297106 = iter 134 1244673953 := by
  decide +kernel
/-- Cell 7 at j = 1875: u = 35 + 1875*256 = 480035, B = 276500242, arrivals 98/98. -/
theorem cell7_arrivals :
    iter 98 276500242 = 1 ∧ iter 98 2488502177 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 276500242 ↔ P 2488502177 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 19, value 93424205. -/
theorem cell7_meet : iter 19 276500242 = iter 19 2488502177 := by
  decide +kernel
/-- Cell 8 at j = 1875: u = 419 + 1875*512 = 960419, B = 553201426, arrivals 145/156. -/
theorem cell8_arrivals :
    iter 145 553201426 = 1 ∧ iter 156 4978812833 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 553201426 ↔ P 4978812833 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 553201426 ≠ iter k 4978812833 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 1875: u = 675 + 1875*1024 = 1920675, B = 1106308882, arrivals 127/127. -/
theorem cell9_arrivals :
    iter 127 1106308882 = 1 ∧ iter 127 9956779937 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1106308882 ↔ P 9956779937 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 79, value 600788. -/
theorem cell9_meet : iter 79 1106308882 = iter 79 9956779937 := by
  decide +kernel
/-- Cell 10 at j = 1875: u = 163 + 1875*2048 = 3840163, B = 2211933970, arrivals 90/158. -/
theorem cell10_arrivals :
    iter 90 2211933970 = 1 ∧ iter 158 19907405729 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2211933970 ↔ P 19907405729 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 157, value 2. -/
theorem cell10_meet : iter 157 2211933970 = iter 157 19907405729 := by
  decide +kernel
/-- Cell 11 at j = 1875: u = 1187 + 1875*4096 = 7681187, B = 4424363794, arrivals 259/259. -/
theorem cell11_arrivals :
    iter 259 4424363794 = 1 ∧ iter 259 39819274145 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4424363794 ↔ P 39819274145 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 97, value 1623638. -/
theorem cell11_meet : iter 97 4424363794 = iter 97 39819274145 := by
  decide +kernel
/-- Cell 12 at j = 1875: u = 7331 + 1875*8192 = 15367331, B = 8851582738, arrivals 149/160. -/
theorem cell12_arrivals :
    iter 149 8851582738 = 1 ∧ iter 160 79664244641 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8851582738 ↔ P 79664244641 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 8851582738 ≠ iter k 79664244641 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 1875: u = 3235 + 1875*16384 = 30723235, B = 17696583442, arrivals 169/145. -/
theorem cell13_arrivals :
    iter 169 17696583442 = 1 ∧ iter 145 159269250977 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17696583442 ↔ P 159269250977 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 168, value 2. -/
theorem cell13_meet : iter 168 17696583442 = iter 168 159269250977 := by
  decide +kernel
/-- Cell 14 at j = 1875: u = 11427 + 1875*32768 = 61451427, B = 35396022034, arrivals 143/235. -/
theorem cell14_arrivals :
    iter 143 35396022034 = 1 ∧ iter 235 318564198305 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 35396022034 ↔ P 318564198305 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 234, value 2. -/
theorem cell14_meet : iter 234 35396022034 = iter 234 318564198305 := by
  decide +kernel
/-- Cell 16 at j = 1875: u = 27811 + 1875*131072 = 245787811, B = 141573779218, arrivals 237/237. -/
theorem cell16_arrivals :
    iter 237 141573779218 = 1 ∧ iter 237 1274164012961 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 141573779218 ↔ P 1274164012961 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 30, value 630638561. -/
theorem cell16_meet : iter 30 141573779218 = iter 30 1274164012961 := by
  decide +kernel
/-- Cell 17 at j = 1875: u = 224419 + 1875*262144 = 491744419, B = 283244785426, arrivals 154/200. -/
theorem cell17_arrivals :
    iter 154 283244785426 = 1 ∧ iter 200 2549203068833 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 283244785426 ↔ P 2549203068833 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 199, value 2. -/
theorem cell17_meet : iter 199 283244785426 = iter 199 2549203068833 := by
  decide +kernel
/-- Cell 18 at j = 1875: u = 93347 + 1875*524288 = 983133347, B = 566284807954, arrivals 239/220. -/
theorem cell18_arrivals :
    iter 239 566284807954 = 1 ∧ iter 220 5096563271585 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 566284807954 ↔ P 5096563271585 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 566284807954 ≠ iter k 5096563271585 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 1875: u = 409824419 + 1875*452984832 = 849756384419, B = 489459677425426, arrivals 239/339. -/
theorem cell28_arrivals :
    iter 239 489459677425426 = 1 ∧ iter 339 4405137096828833 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 489459677425426 ↔ P 4405137096828833 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 338, value 2. -/
theorem cell28_meet : iter 338 489459677425426 = iter 338 4405137096828833 := by
  decide +kernel
/-- The 7 opposite-parity cells at j = 1875: [0, 2, 4, 5, 8, 12, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 2160082 ≠ iter k 19440737 ∧
    iter k 8644114 ≠ iter k 77797025 ∧
    iter k 34571026 ≠ iter k 311139233 ∧
    iter k 69121810 ≠ iter k 622096289 ∧
    iter k 553201426 ≠ iter k 4978812833 ∧
    iter k 8851582738 ≠ iter k 79664244641 ∧
    iter k 566284807954 ≠ iter k 5096563271585 :=
  ⟨cell0_never_meet k, cell2_never_meet k, cell4_never_meet k, cell5_never_meet k, cell8_never_meet k, cell12_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ1875
