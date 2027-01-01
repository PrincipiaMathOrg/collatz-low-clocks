set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1063.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1063, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1063 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1063.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1063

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










/-- Cell 0 at j = 1063: u = 0 + 1063*2 = 2126, B = 1224658, arrivals 114/133. -/
theorem cell0_arrivals :
    iter 114 1224658 = 1 ∧ iter 133 11021921 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1224658 ↔ P 11021921 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 1224658 ≠ iter k 11021921 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 1063: u = 1 + 1063*4 = 4253, B = 2449810, arrivals 80/77. -/
theorem cell1_arrivals :
    iter 80 2449810 = 1 ∧ iter 77 22048289 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2449810 ↔ P 22048289 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 2449810 ≠ iter k 22048289 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 1063: u = 7 + 1063*8 = 8511, B = 4902418, arrivals 81/116. -/
theorem cell2_arrivals :
    iter 81 4902418 = 1 ∧ iter 116 44121761 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4902418 ↔ P 44121761 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 4902418 ≠ iter k 44121761 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 1063: u = 11 + 1063*16 = 17019, B = 9803026, arrivals 136/82. -/
theorem cell3_arrivals :
    iter 136 9803026 = 1 ∧ iter 82 88227233 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9803026 ↔ P 88227233 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 135, value 2. -/
theorem cell3_meet : iter 135 9803026 = iter 135 88227233 := by
  decide +kernel
/-- Cell 4 at j = 1063: u = 19 + 1063*32 = 34035, B = 19604242, arrivals 202/118. -/
theorem cell4_arrivals :
    iter 202 19604242 = 1 ∧ iter 118 176438177 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19604242 ↔ P 176438177 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 201, value 2. -/
theorem cell4_meet : iter 201 19604242 = iter 201 176438177 := by
  decide +kernel
/-- Cell 5 at j = 1063: u = 3 + 1063*64 = 68035, B = 39188242, arrivals 119/157. -/
theorem cell5_arrivals :
    iter 119 39188242 = 1 ∧ iter 157 352694177 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 39188242 ↔ P 352694177 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 156, value 2. -/
theorem cell5_meet : iter 156 39188242 = iter 156 352694177 := by
  decide +kernel
/-- Cell 6 at j = 1063: u = 99 + 1063*128 = 136163, B = 78429970, arrivals 82/120. -/
theorem cell6_arrivals :
    iter 82 78429970 = 1 ∧ iter 120 705869729 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 78429970 ↔ P 705869729 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 119, value 2. -/
theorem cell6_meet : iter 119 78429970 = iter 119 705869729 := by
  decide +kernel
/-- Cell 7 at j = 1063: u = 35 + 1063*256 = 272163, B = 156765970, arrivals 159/75. -/
theorem cell7_arrivals :
    iter 159 156765970 = 1 ∧ iter 75 1410893729 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 156765970 ↔ P 1410893729 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 158, value 2. -/
theorem cell7_meet : iter 158 156765970 = iter 158 1410893729 := by
  decide +kernel
/-- Cell 8 at j = 1063: u = 419 + 1063*512 = 544675, B = 313732882, arrivals 87/122. -/
theorem cell8_arrivals :
    iter 87 313732882 = 1 ∧ iter 122 2823595937 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 313732882 ↔ P 2823595937 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 313732882 ≠ iter k 2823595937 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 1063: u = 675 + 1063*1024 = 1089187, B = 627371794, arrivals 207/123. -/
theorem cell9_arrivals :
    iter 207 627371794 = 1 ∧ iter 123 5646346145 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 627371794 ↔ P 5646346145 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 206, value 2. -/
theorem cell9_meet : iter 206 627371794 = iter 206 5646346145 := by
  decide +kernel
/-- Cell 10 at j = 1063: u = 163 + 1063*2048 = 2177187, B = 1254059794, arrivals 124/143. -/
theorem cell10_arrivals :
    iter 124 1254059794 = 1 ∧ iter 143 11286538145 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1254059794 ↔ P 11286538145 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 1254059794 ≠ iter k 11286538145 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 1063: u = 1187 + 1063*4096 = 4355235, B = 2508615442, arrivals 90/90. -/
theorem cell11_arrivals :
    iter 90 2508615442 = 1 ∧ iter 90 22577538977 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2508615442 ↔ P 22577538977 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 44, value 165737. -/
theorem cell11_meet : iter 44 2508615442 = iter 44 22577538977 := by
  decide +kernel
/-- Cell 12 at j = 1063: u = 7331 + 1063*8192 = 8715427, B = 5020086034, arrivals 210/210. -/
theorem cell12_arrivals :
    iter 210 5020086034 = 1 ∧ iter 210 45180774305 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5020086034 ↔ P 45180774305 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 95, value 10109. -/
theorem cell12_meet : iter 95 5020086034 = iter 95 45180774305 := by
  decide +kernel
/-- Cell 13 at j = 1063: u = 3235 + 1063*16384 = 17419427, B = 10033590034, arrivals 154/154. -/
theorem cell13_arrivals :
    iter 154 10033590034 = 1 ∧ iter 154 90302310305 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10033590034 ↔ P 90302310305 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 63, value 671933. -/
theorem cell13_meet : iter 63 10033590034 = iter 63 90302310305 := by
  decide +kernel
/-- Cell 14 at j = 1063: u = 11427 + 1063*32768 = 34843811, B = 20070035218, arrivals 269/269. -/
theorem cell14_arrivals :
    iter 269 20070035218 = 1 ∧ iter 269 180630316961 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 20070035218 ↔ P 180630316961 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 176, value 1334. -/
theorem cell14_meet : iter 176 20070035218 = iter 176 180630316961 := by
  decide +kernel
/-- Cell 16 at j = 1063: u = 27811 + 1063*131072 = 139357347, B = 80269831954, arrivals 160/160. -/
theorem cell16_arrivals :
    iter 160 80269831954 = 1 ∧ iter 160 722428487585 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 80269831954 ↔ P 722428487585 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 30, value 119186975. -/
theorem cell16_meet : iter 30 80269831954 = iter 30 722428487585 := by
  decide +kernel
/-- Cell 17 at j = 1063: u = 224419 + 1063*262144 = 278883491, B = 160636890898, arrivals 96/96. -/
theorem cell17_arrivals :
    iter 96 160636890898 = 1 ∧ iter 96 1445732018081 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 160636890898 ↔ P 1445732018081 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 84, value 416. -/
theorem cell17_meet : iter 84 160636890898 = iter 84 1445732018081 := by
  decide +kernel
/-- Cell 18 at j = 1063: u = 93347 + 1063*524288 = 557411491, B = 321069018898, arrivals 170/132. -/
theorem cell18_arrivals :
    iter 170 321069018898 = 1 ∧ iter 132 2889621170081 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 321069018898 ↔ P 2889621170081 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 169, value 2. -/
theorem cell18_meet : iter 169 321069018898 = iter 169 2889621170081 := by
  decide +kernel
/-- Cell 28 at j = 1063: u = 409824419 + 1063*452984832 = 481932700835, B = 277593235681042, arrivals 156/343. -/
theorem cell28_arrivals :
    iter 156 277593235681042 = 1 ∧ iter 343 2498339121129377 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 277593235681042 ↔ P 2498339121129377 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 277593235681042 ≠ iter k 2498339121129377 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 6 opposite-parity cells at j = 1063: [0, 1, 2, 8, 10, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 1224658 ≠ iter k 11021921 ∧
    iter k 2449810 ≠ iter k 22048289 ∧
    iter k 4902418 ≠ iter k 44121761 ∧
    iter k 313732882 ≠ iter k 2823595937 ∧
    iter k 1254059794 ≠ iter k 11286538145 ∧
    iter k 277593235681042 ≠ iter k 2498339121129377 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell2_never_meet k, cell8_never_meet k, cell10_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ1063
