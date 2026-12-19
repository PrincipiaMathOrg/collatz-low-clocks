set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 458.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 458, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 458 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 458.  For the 5 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ458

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










/-- Cell 0 at j = 458: u = 0 + 458*2 = 916, B = 527698, arrivals 108/100. -/
theorem cell0_arrivals :
    iter 108 527698 = 1 ∧ iter 100 4749281 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 527698 ↔ P 4749281 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 107, value 2. -/
theorem cell0_meet : iter 107 527698 = iter 107 4749281 := by
  decide +kernel
/-- Cell 1 at j = 458: u = 1 + 458*4 = 1833, B = 1055890, arrivals 52/52. -/
theorem cell1_arrivals :
    iter 52 1055890 = 1 ∧ iter 52 9503009 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1055890 ↔ P 9503009 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 25, value 16724. -/
theorem cell1_meet : iter 25 1055890 = iter 25 9503009 := by
  decide +kernel
/-- Cell 2 at j = 458: u = 7 + 458*8 = 3671, B = 2114578, arrivals 53/137. -/
theorem cell2_arrivals :
    iter 53 2114578 = 1 ∧ iter 137 19031201 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2114578 ↔ P 19031201 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 136, value 2. -/
theorem cell2_meet : iter 136 2114578 = iter 136 19031201 := by
  decide +kernel
/-- Cell 3 at j = 458: u = 11 + 458*16 = 7339, B = 4227346, arrivals 103/214. -/
theorem cell3_arrivals :
    iter 103 4227346 = 1 ∧ iter 214 38046113 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4227346 ↔ P 38046113 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 4227346 ≠ iter k 38046113 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 458: u = 19 + 458*32 = 14675, B = 8452882, arrivals 58/58. -/
theorem cell4_arrivals :
    iter 58 8452882 = 1 ∧ iter 58 76075937 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8452882 ↔ P 76075937 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 41, value 497. -/
theorem cell4_meet : iter 41 8452882 = iter 41 76075937 := by
  decide +kernel
/-- Cell 5 at j = 458: u = 3 + 458*64 = 29315, B = 16885522, arrivals 75/121. -/
theorem cell5_arrivals :
    iter 75 16885522 = 1 ∧ iter 121 151969697 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16885522 ↔ P 151969697 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 120, value 2. -/
theorem cell5_meet : iter 120 16885522 = iter 120 151969697 := by
  decide +kernel
/-- Cell 6 at j = 458: u = 99 + 458*128 = 58723, B = 33824530, arrivals 60/106. -/
theorem cell6_arrivals :
    iter 60 33824530 = 1 ∧ iter 106 304420769 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 33824530 ↔ P 304420769 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 105, value 2. -/
theorem cell6_meet : iter 105 33824530 = iter 105 304420769 := by
  decide +kernel
/-- Cell 7 at j = 458: u = 35 + 458*256 = 117283, B = 67555090, arrivals 91/123. -/
theorem cell7_arrivals :
    iter 91 67555090 = 1 ∧ iter 123 607995809 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 67555090 ↔ P 607995809 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 122, value 2. -/
theorem cell7_meet : iter 122 67555090 = iter 122 607995809 := by
  decide +kernel
/-- Cell 8 at j = 458: u = 419 + 458*512 = 234915, B = 135311122, arrivals 181/124. -/
theorem cell8_arrivals :
    iter 181 135311122 = 1 ∧ iter 124 1217800097 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 135311122 ↔ P 1217800097 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 135311122 ≠ iter k 1217800097 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 458: u = 675 + 458*1024 = 469667, B = 270528274, arrivals 93/136. -/
theorem cell9_arrivals :
    iter 93 270528274 = 1 ∧ iter 136 2434754465 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 270528274 ↔ P 2434754465 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 270528274 ≠ iter k 2434754465 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 458: u = 163 + 458*2048 = 938147, B = 540372754, arrivals 126/202. -/
theorem cell10_arrivals :
    iter 126 540372754 = 1 ∧ iter 202 4863354785 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 540372754 ↔ P 4863354785 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 201, value 2. -/
theorem cell10_meet : iter 201 540372754 = iter 201 4863354785 := by
  decide +kernel
/-- Cell 11 at j = 458: u = 1187 + 458*4096 = 1877155, B = 1081241362, arrivals 127/127. -/
theorem cell11_arrivals :
    iter 127 1081241362 = 1 ∧ iter 127 9731172257 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1081241362 ↔ P 9731172257 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 35, value 36574355. -/
theorem cell11_meet : iter 35 1081241362 = iter 35 9731172257 := by
  decide +kernel
/-- Cell 12 at j = 458: u = 7331 + 458*8192 = 3759267, B = 2165337874, arrivals 128/193. -/
theorem cell12_arrivals :
    iter 128 2165337874 = 1 ∧ iter 193 19488040865 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2165337874 ↔ P 19488040865 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 2165337874 ≠ iter k 19488040865 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 458: u = 3235 + 458*16384 = 7507107, B = 4324093714, arrivals 97/213. -/
theorem cell13_arrivals :
    iter 97 4324093714 = 1 ∧ iter 213 38916843425 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4324093714 ↔ P 38916843425 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 212, value 2. -/
theorem cell13_meet : iter 212 4324093714 = iter 212 38916843425 := by
  decide +kernel
/-- Cell 14 at j = 458: u = 11427 + 458*32768 = 15019171, B = 8651042578, arrivals 214/195. -/
theorem cell14_arrivals :
    iter 214 8651042578 = 1 ∧ iter 195 77859383201 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8651042578 ↔ P 77859383201 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 8651042578 ≠ iter k 77859383201 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 458: u = 27811 + 458*131072 = 60058787, B = 34593861394, arrivals 132/216. -/
theorem cell16_arrivals :
    iter 132 34593861394 = 1 ∧ iter 216 311344752545 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 34593861394 ↔ P 311344752545 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 215, value 2. -/
theorem cell16_meet : iter 215 34593861394 = iter 215 311344752545 := by
  decide +kernel
/-- Cell 17 at j = 458: u = 224419 + 458*262144 = 120286371, B = 69284949778, arrivals 133/133. -/
theorem cell17_arrivals :
    iter 133 69284949778 = 1 ∧ iter 133 623564548001 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 69284949778 ↔ P 623564548001 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 62, value 38189. -/
theorem cell17_meet : iter 62 69284949778 = iter 62 623564548001 := by
  decide +kernel
/-- Cell 18 at j = 458: u = 93347 + 458*524288 = 240217251, B = 138365136658, arrivals 88/256. -/
theorem cell18_arrivals :
    iter 88 138365136658 = 1 ∧ iter 256 1245286229921 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 138365136658 ↔ P 1245286229921 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 255, value 2. -/
theorem cell18_meet : iter 255 138365136658 = iter 255 1245286229921 := by
  decide +kernel
/-- Cell 28 at j = 458: u = 409824419 + 458*452984832 = 207876877475, B = 119737081425682, arrivals 207/215. -/
theorem cell28_arrivals :
    iter 207 119737081425682 = 1 ∧ iter 215 1077633732831137 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 119737081425682 ↔ P 1077633732831137 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 214, value 2. -/
theorem cell28_meet : iter 214 119737081425682 = iter 214 1077633732831137 := by
  decide +kernel
/-- The 5 opposite-parity cells at j = 458: [3, 8, 9, 12, 14]. -/
theorem never_meet_cells (k : Nat) :
    iter k 4227346 ≠ iter k 38046113 ∧
    iter k 135311122 ≠ iter k 1217800097 ∧
    iter k 270528274 ≠ iter k 2434754465 ∧
    iter k 2165337874 ≠ iter k 19488040865 ∧
    iter k 8651042578 ≠ iter k 77859383201 :=
  ⟨cell3_never_meet k, cell8_never_meet k, cell9_never_meet k, cell12_never_meet k, cell14_never_meet k⟩

end GuardedOutstandingJ458
