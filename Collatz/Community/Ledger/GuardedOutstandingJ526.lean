set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 526.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 526, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 526 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 526.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ526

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










/-- Cell 0 at j = 526: u = 0 + 526*2 = 1052, B = 606034, arrivals 143/75. -/
theorem cell0_arrivals :
    iter 143 606034 = 1 ∧ iter 75 5454305 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 606034 ↔ P 5454305 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 142, value 2. -/
theorem cell0_meet : iter 142 606034 = iter 142 5454305 := by
  decide +kernel
/-- Cell 1 at j = 526: u = 1 + 526*4 = 2105, B = 1212562, arrivals 133/133. -/
theorem cell1_arrivals :
    iter 133 1212562 = 1 ∧ iter 133 10913057 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1212562 ↔ P 10913057 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 23, value 25607. -/
theorem cell1_meet : iter 23 1212562 = iter 23 10913057 := by
  decide +kernel
/-- Cell 2 at j = 526: u = 7 + 526*8 = 4215, B = 2427922, arrivals 77/145. -/
theorem cell2_arrivals :
    iter 77 2427922 = 1 ∧ iter 145 21851297 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2427922 ↔ P 21851297 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 144, value 2. -/
theorem cell2_meet : iter 144 2427922 = iter 144 21851297 := by
  decide +kernel
/-- Cell 3 at j = 526: u = 11 + 526*16 = 8427, B = 4854034, arrivals 230/192. -/
theorem cell3_arrivals :
    iter 230 4854034 = 1 ∧ iter 192 43686305 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4854034 ↔ P 43686305 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 229, value 2. -/
theorem cell3_meet : iter 229 4854034 = iter 229 43686305 := by
  decide +kernel
/-- Cell 4 at j = 526: u = 19 + 526*32 = 16851, B = 9706258, arrivals 79/155. -/
theorem cell4_arrivals :
    iter 79 9706258 = 1 ∧ iter 155 87356321 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9706258 ↔ P 87356321 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 154, value 2. -/
theorem cell4_meet : iter 154 9706258 = iter 154 87356321 := by
  decide +kernel
/-- Cell 5 at j = 526: u = 3 + 526*64 = 33667, B = 19392274, arrivals 83/118. -/
theorem cell5_arrivals :
    iter 83 19392274 = 1 ∧ iter 118 174530465 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19392274 ↔ P 174530465 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 19392274 ≠ iter k 174530465 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 526: u = 99 + 526*128 = 67427, B = 38838034, arrivals 138/176. -/
theorem cell6_arrivals :
    iter 138 38838034 = 1 ∧ iter 176 349542305 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 38838034 ↔ P 349542305 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 175, value 2. -/
theorem cell6_meet : iter 175 38838034 = iter 175 349542305 := by
  decide +kernel
/-- Cell 7 at j = 526: u = 35 + 526*256 = 134691, B = 77582098, arrivals 158/139. -/
theorem cell7_arrivals :
    iter 158 77582098 = 1 ∧ iter 139 698238881 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 77582098 ↔ P 698238881 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 77582098 ≠ iter k 698238881 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 526: u = 419 + 526*512 = 269731, B = 155365138, arrivals 140/140. -/
theorem cell8_arrivals :
    iter 140 155365138 = 1 ∧ iter 140 1398286241 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 155365138 ↔ P 1398286241 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 19, value 17498315. -/
theorem cell8_meet : iter 19 155365138 = iter 19 1398286241 := by
  decide +kernel
/-- Cell 9 at j = 526: u = 675 + 526*1024 = 539299, B = 310636306, arrivals 206/160. -/
theorem cell9_arrivals :
    iter 206 310636306 = 1 ∧ iter 160 2795726753 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 310636306 ↔ P 2795726753 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 205, value 2. -/
theorem cell9_meet : iter 205 310636306 = iter 205 2795726753 := by
  decide +kernel
/-- Cell 10 at j = 526: u = 163 + 526*2048 = 1077411, B = 620588818, arrivals 88/115. -/
theorem cell10_arrivals :
    iter 88 620588818 = 1 ∧ iter 115 5585299361 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 620588818 ↔ P 5585299361 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 620588818 ≠ iter k 5585299361 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 526: u = 1187 + 526*4096 = 2155683, B = 1241673490, arrivals 89/138. -/
theorem cell11_arrivals :
    iter 89 1241673490 = 1 ∧ iter 138 11175061409 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1241673490 ↔ P 11175061409 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 1241673490 ≠ iter k 11175061409 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 526: u = 7331 + 526*8192 = 4316323, B = 2486202130, arrivals 87/163. -/
theorem cell12_arrivals :
    iter 87 2486202130 = 1 ∧ iter 163 22375819169 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2486202130 ↔ P 22375819169 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 162, value 2. -/
theorem cell12_meet : iter 162 2486202130 = iter 162 22375819169 := by
  decide +kernel
/-- Cell 13 at j = 526: u = 3235 + 526*16384 = 8621219, B = 4965822226, arrivals 140/164. -/
theorem cell13_arrivals :
    iter 140 4965822226 = 1 ∧ iter 164 44692400033 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4965822226 ↔ P 44692400033 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 163, value 2. -/
theorem cell13_meet : iter 163 4965822226 = iter 163 44692400033 := by
  decide +kernel
/-- Cell 14 at j = 526: u = 11427 + 526*32768 = 17247395, B = 9934499602, arrivals 127/249. -/
theorem cell14_arrivals :
    iter 127 9934499602 = 1 ∧ iter 249 89410496417 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9934499602 ↔ P 89410496417 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 248, value 2. -/
theorem cell14_meet : iter 248 9934499602 = iter 248 89410496417 := by
  decide +kernel
/-- Cell 16 at j = 526: u = 27811 + 526*131072 = 68971683, B = 39727689490, arrivals 143/224. -/
theorem cell16_arrivals :
    iter 143 39727689490 = 1 ∧ iter 224 357549205409 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 39727689490 ↔ P 357549205409 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 39727689490 ≠ iter k 357549205409 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 526: u = 224419 + 526*262144 = 138112163, B = 79552605970, arrivals 92/317. -/
theorem cell17_arrivals :
    iter 92 79552605970 = 1 ∧ iter 317 715973453729 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 79552605970 ↔ P 715973453729 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 79552605970 ≠ iter k 715973453729 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 526: u = 93347 + 526*524288 = 275868835, B = 158900449042, arrivals 131/131. -/
theorem cell18_arrivals :
    iter 131 158900449042 = 1 ∧ iter 131 1430104041377 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 158900449042 ↔ P 1430104041377 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 50, value 13286612. -/
theorem cell18_meet : iter 50 158900449042 = iter 50 1430104041377 := by
  decide +kernel
/-- Cell 28 at j = 526: u = 409824419 + 526*452984832 = 238679846051, B = 137479591325458, arrivals 150/166. -/
theorem cell28_arrivals :
    iter 150 137479591325458 = 1 ∧ iter 166 1237316321929121 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 137479591325458 ↔ P 1237316321929121 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 165, value 2. -/
theorem cell28_meet : iter 165 137479591325458 = iter 165 1237316321929121 := by
  decide +kernel
/-- The 6 opposite-parity cells at j = 526: [5, 7, 10, 11, 16, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 19392274 ≠ iter k 174530465 ∧
    iter k 77582098 ≠ iter k 698238881 ∧
    iter k 620588818 ≠ iter k 5585299361 ∧
    iter k 1241673490 ≠ iter k 11175061409 ∧
    iter k 39727689490 ≠ iter k 357549205409 ∧
    iter k 79552605970 ≠ iter k 715973453729 :=
  ⟨cell5_never_meet k, cell7_never_meet k, cell10_never_meet k, cell11_never_meet k, cell16_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ526
