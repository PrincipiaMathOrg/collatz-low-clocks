set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2073.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2073, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2073 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2073.  For the 9 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2073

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










/-- Cell 0 at j = 2073: u = 0 + 2073*2 = 4146, B = 2388178, arrivals 80/145. -/
theorem cell0_arrivals :
    iter 80 2388178 = 1 ∧ iter 145 21493601 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2388178 ↔ P 21493601 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 2388178 ≠ iter k 21493601 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 2073: u = 1 + 2073*4 = 8293, B = 4776850, arrivals 97/70. -/
theorem cell1_arrivals :
    iter 97 4776850 = 1 ∧ iter 70 42991649 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4776850 ↔ P 42991649 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 4776850 ≠ iter k 42991649 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 2073: u = 7 + 2073*8 = 16591, B = 9556498, arrivals 101/98. -/
theorem cell2_arrivals :
    iter 101 9556498 = 1 ∧ iter 98 86008481 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9556498 ↔ P 86008481 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 9556498 ≠ iter k 86008481 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 2073: u = 11 + 2073*16 = 33179, B = 19111186, arrivals 175/175. -/
theorem cell3_arrivals :
    iter 175 19111186 = 1 ∧ iter 175 172000673 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19111186 ↔ P 172000673 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 28, value 3064700. -/
theorem cell3_meet : iter 28 19111186 = iter 28 172000673 := by
  decide +kernel
/-- Cell 4 at j = 2073: u = 19 + 2073*32 = 66355, B = 38220562, arrivals 138/100. -/
theorem cell4_arrivals :
    iter 138 38220562 = 1 ∧ iter 100 343985057 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 38220562 ↔ P 343985057 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 137, value 2. -/
theorem cell4_meet : iter 137 38220562 = iter 137 343985057 := by
  decide +kernel
/-- Cell 5 at j = 2073: u = 3 + 2073*64 = 132675, B = 76420882, arrivals 104/139. -/
theorem cell5_arrivals :
    iter 104 76420882 = 1 ∧ iter 139 687787937 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 76420882 ↔ P 687787937 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 76420882 ≠ iter k 687787937 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 2073: u = 99 + 2073*128 = 265443, B = 152895250, arrivals 75/216. -/
theorem cell6_arrivals :
    iter 75 152895250 = 1 ∧ iter 216 1376057249 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 152895250 ↔ P 1376057249 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 152895250 ≠ iter k 1376057249 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 2073: u = 35 + 2073*256 = 530723, B = 305696530, arrivals 79/79. -/
theorem cell7_arrivals :
    iter 79 305696530 = 1 ∧ iter 79 2751268769 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 305696530 ↔ P 2751268769 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 17, value 45906257. -/
theorem cell7_meet : iter 17 305696530 = iter 17 2751268769 := by
  decide +kernel
/-- Cell 8 at j = 2073: u = 419 + 2073*512 = 1061795, B = 611594002, arrivals 134/77. -/
theorem cell8_arrivals :
    iter 134 611594002 = 1 ∧ iter 77 5504346017 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 611594002 ↔ P 5504346017 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 611594002 ≠ iter k 5504346017 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 2073: u = 675 + 2073*1024 = 2123427, B = 1223094034, arrivals 181/181. -/
theorem cell9_arrivals :
    iter 181 1223094034 = 1 ∧ iter 181 11007846305 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1223094034 ↔ P 11007846305 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 28, value 7264343. -/
theorem cell9_meet : iter 28 1223094034 = iter 28 11007846305 := by
  decide +kernel
/-- Cell 10 at j = 2073: u = 163 + 2073*2048 = 4245667, B = 2445504274, arrivals 106/193. -/
theorem cell10_arrivals :
    iter 106 2445504274 = 1 ∧ iter 193 22009538465 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2445504274 ↔ P 22009538465 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 2445504274 ≠ iter k 22009538465 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 2073: u = 1187 + 2073*4096 = 8492195, B = 4891504402, arrivals 175/83. -/
theorem cell11_arrivals :
    iter 175 4891504402 = 1 ∧ iter 83 44023539617 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4891504402 ↔ P 44023539617 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 174, value 2. -/
theorem cell11_meet : iter 174 4891504402 = iter 174 44023539617 := by
  decide +kernel
/-- Cell 12 at j = 2073: u = 7331 + 2073*8192 = 16989347, B = 9785863954, arrivals 108/176. -/
theorem cell12_arrivals :
    iter 108 9785863954 = 1 ∧ iter 176 88072775585 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9785863954 ↔ P 88072775585 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 175, value 2. -/
theorem cell12_meet : iter 175 9785863954 = iter 175 88072775585 := by
  decide +kernel
/-- Cell 13 at j = 2073: u = 3235 + 2073*16384 = 33967267, B = 19565145874, arrivals 120/147. -/
theorem cell13_arrivals :
    iter 120 19565145874 = 1 ∧ iter 147 176086312865 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19565145874 ↔ P 176086312865 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 19565145874 ≠ iter k 176086312865 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 2073: u = 11427 + 2073*32768 = 67939491, B = 39133146898, arrivals 159/205. -/
theorem cell14_arrivals :
    iter 159 39133146898 = 1 ∧ iter 205 352198322081 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 39133146898 ↔ P 352198322081 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 204, value 2. -/
theorem cell14_meet : iter 204 39133146898 = iter 204 352198322081 := by
  decide +kernel
/-- Cell 16 at j = 2073: u = 27811 + 2073*131072 = 271740067, B = 156522278674, arrivals 123/150. -/
theorem cell16_arrivals :
    iter 123 156522278674 = 1 ∧ iter 150 1408700508065 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 156522278674 ↔ P 1408700508065 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 156522278674 ≠ iter k 1408700508065 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 2073: u = 224419 + 2073*262144 = 543648931, B = 313141784338, arrivals 181/151. -/
theorem cell17_arrivals :
    iter 181 313141784338 = 1 ∧ iter 151 2818276059041 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 313141784338 ↔ P 2818276059041 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 180, value 2. -/
theorem cell17_meet : iter 180 313141784338 = iter 180 2818276059041 := by
  decide +kernel
/-- Cell 18 at j = 2073: u = 93347 + 2073*524288 = 1086942371, B = 626078805778, arrivals 190/190. -/
theorem cell18_arrivals :
    iter 190 626078805778 = 1 ∧ iter 190 5634709252001 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 626078805778 ↔ P 5634709252001 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 184, value 20. -/
theorem cell18_meet : iter 184 626078805778 = iter 184 5634709252001 := by
  decide +kernel
/-- Cell 28 at j = 2073: u = 409824419 + 2073*452984832 = 939447381155, B = 541121691545362, arrivals 187/187. -/
theorem cell28_arrivals :
    iter 187 541121691545362 = 1 ∧ iter 187 4870095223908257 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 541121691545362 ↔ P 4870095223908257 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 36, value 112988416043. -/
theorem cell28_meet : iter 36 541121691545362 = iter 36 4870095223908257 := by
  decide +kernel
/-- The 9 opposite-parity cells at j = 2073: [0, 1, 2, 5, 6, 8, 10, 13, 16]. -/
theorem never_meet_cells (k : Nat) :
    iter k 2388178 ≠ iter k 21493601 ∧
    iter k 4776850 ≠ iter k 42991649 ∧
    iter k 9556498 ≠ iter k 86008481 ∧
    iter k 76420882 ≠ iter k 687787937 ∧
    iter k 152895250 ≠ iter k 1376057249 ∧
    iter k 611594002 ≠ iter k 5504346017 ∧
    iter k 2445504274 ≠ iter k 22009538465 ∧
    iter k 19565145874 ≠ iter k 176086312865 ∧
    iter k 156522278674 ≠ iter k 1408700508065 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell2_never_meet k, cell5_never_meet k, cell6_never_meet k, cell8_never_meet k, cell10_never_meet k, cell13_never_meet k, cell16_never_meet k⟩

end GuardedOutstandingJ2073
