set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1072.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1072, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1072 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1072.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1072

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










/-- Cell 0 at j = 1072: u = 0 + 1072*2 = 2144, B = 1235026, arrivals 79/79. -/
theorem cell0_arrivals :
    iter 79 1235026 = 1 ∧ iter 79 11115233 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1235026 ↔ P 11115233 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 33, value 18569. -/
theorem cell0_meet : iter 33 1235026 = iter 33 11115233 := by
  decide +kernel
/-- Cell 1 at j = 1072: u = 1 + 1072*4 = 4289, B = 2470546, arrivals 142/142. -/
theorem cell1_arrivals :
    iter 142 2470546 = 1 ∧ iter 142 22234913 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2470546 ↔ P 22234913 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 40, value 23510. -/
theorem cell1_meet : iter 40 2470546 = iter 40 22234913 := by
  decide +kernel
/-- Cell 2 at j = 1072: u = 7 + 1072*8 = 8583, B = 4943890, arrivals 116/97. -/
theorem cell2_arrivals :
    iter 116 4943890 = 1 ∧ iter 97 44495009 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4943890 ↔ P 44495009 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 4943890 ≠ iter k 44495009 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 1072: u = 11 + 1072*16 = 17163, B = 9885970, arrivals 117/128. -/
theorem cell3_arrivals :
    iter 117 9885970 = 1 ∧ iter 128 88973729 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9885970 ↔ P 88973729 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 9885970 ≠ iter k 88973729 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 1072: u = 19 + 1072*32 = 34323, B = 19770130, arrivals 99/99. -/
theorem cell4_arrivals :
    iter 99 19770130 = 1 ∧ iter 99 177931169 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19770130 ↔ P 177931169 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 50, value 4961. -/
theorem cell4_meet : iter 50 19770130 = iter 50 177931169 := by
  decide +kernel
/-- Cell 5 at j = 1072: u = 3 + 1072*64 = 68611, B = 39520018, arrivals 100/100. -/
theorem cell5_arrivals :
    iter 100 39520018 = 1 ∧ iter 100 355680161 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 39520018 ↔ P 355680161 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 25, value 5633327. -/
theorem cell5_meet : iter 25 39520018 = iter 25 355680161 := by
  decide +kernel
/-- Cell 6 at j = 1072: u = 99 + 1072*128 = 137315, B = 79093522, arrivals 85/115. -/
theorem cell6_arrivals :
    iter 85 79093522 = 1 ∧ iter 115 711841697 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 79093522 ↔ P 711841697 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 114, value 2. -/
theorem cell6_meet : iter 114 79093522 = iter 114 711841697 := by
  decide +kernel
/-- Cell 7 at j = 1072: u = 35 + 1072*256 = 274467, B = 158093074, arrivals 116/116. -/
theorem cell7_arrivals :
    iter 116 158093074 = 1 ∧ iter 116 1422837665 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 158093074 ↔ P 1422837665 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 15827159. -/
theorem cell7_meet : iter 16 158093074 = iter 16 1422837665 := by
  decide +kernel
/-- Cell 8 at j = 1072: u = 419 + 1072*512 = 549283, B = 316387090, arrivals 133/133. -/
theorem cell8_arrivals :
    iter 133 316387090 = 1 ∧ iter 133 2847483809 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 316387090 ↔ P 2847483809 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 18, value 23755826. -/
theorem cell8_meet : iter 18 316387090 = iter 18 2847483809 := by
  decide +kernel
/-- Cell 9 at j = 1072: u = 675 + 1072*1024 = 1098403, B = 632680210, arrivals 161/218. -/
theorem cell9_arrivals :
    iter 161 632680210 = 1 ∧ iter 218 5694121889 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 632680210 ↔ P 5694121889 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 632680210 ≠ iter k 5694121889 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 1072: u = 163 + 1072*2048 = 2195619, B = 1264676626, arrivals 89/162. -/
theorem cell10_arrivals :
    iter 89 1264676626 = 1 ∧ iter 162 11382089633 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1264676626 ↔ P 11382089633 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 1264676626 ≠ iter k 11382089633 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 1072: u = 1187 + 1072*4096 = 4392099, B = 2529849106, arrivals 152/87. -/
theorem cell11_arrivals :
    iter 152 2529849106 = 1 ∧ iter 87 22768641953 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2529849106 ↔ P 22768641953 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 2529849106 ≠ iter k 22768641953 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 1072: u = 7331 + 1072*8192 = 8789155, B = 5062553362, arrivals 145/137. -/
theorem cell12_arrivals :
    iter 145 5062553362 = 1 ∧ iter 137 45562980257 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5062553362 ↔ P 45562980257 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 144, value 2. -/
theorem cell12_meet : iter 144 5062553362 = iter 144 45562980257 := by
  decide +kernel
/-- Cell 13 at j = 1072: u = 3235 + 1072*16384 = 17566883, B = 10118524690, arrivals 157/165. -/
theorem cell13_arrivals :
    iter 157 10118524690 = 1 ∧ iter 165 91066722209 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10118524690 ↔ P 91066722209 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 164, value 2. -/
theorem cell13_meet : iter 164 10118524690 = iter 164 91066722209 := by
  decide +kernel
/-- Cell 14 at j = 1072: u = 11427 + 1072*32768 = 35138723, B = 20239904530, arrivals 155/212. -/
theorem cell14_arrivals :
    iter 155 20239904530 = 1 ∧ iter 212 182159140769 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 20239904530 ↔ P 182159140769 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 20239904530 ≠ iter k 182159140769 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 1072: u = 27811 + 1072*131072 = 140536995, B = 80949309202, arrivals 195/222. -/
theorem cell16_arrivals :
    iter 195 80949309202 = 1 ∧ iter 222 728543782817 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 80949309202 ↔ P 728543782817 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 80949309202 ≠ iter k 728543782817 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 1072: u = 224419 + 1072*262144 = 281242787, B = 161995845394, arrivals 158/142. -/
theorem cell17_arrivals :
    iter 158 161995845394 = 1 ∧ iter 142 1457962608545 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 161995845394 ↔ P 1457962608545 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 157, value 2. -/
theorem cell17_meet : iter 157 161995845394 = iter 157 1457962608545 := by
  decide +kernel
/-- Cell 18 at j = 1072: u = 93347 + 1072*524288 = 562130083, B = 323786927890, arrivals 113/243. -/
theorem cell18_arrivals :
    iter 113 323786927890 = 1 ∧ iter 243 2914082351009 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 323786927890 ↔ P 2914082351009 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 242, value 2. -/
theorem cell18_meet : iter 242 323786927890 = iter 242 2914082351009 := by
  decide +kernel
/-- Cell 28 at j = 1072: u = 409824419 + 1072*452984832 = 486009564323, B = 279941509050130, arrivals 221/148. -/
theorem cell28_arrivals :
    iter 221 279941509050130 = 1 ∧ iter 148 2519473581451169 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 279941509050130 ↔ P 2519473581451169 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 279941509050130 ≠ iter k 2519473581451169 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 8 opposite-parity cells at j = 1072: [2, 3, 9, 10, 11, 14, 16, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 4943890 ≠ iter k 44495009 ∧
    iter k 9885970 ≠ iter k 88973729 ∧
    iter k 632680210 ≠ iter k 5694121889 ∧
    iter k 1264676626 ≠ iter k 11382089633 ∧
    iter k 2529849106 ≠ iter k 22768641953 ∧
    iter k 20239904530 ≠ iter k 182159140769 ∧
    iter k 80949309202 ≠ iter k 728543782817 ∧
    iter k 279941509050130 ≠ iter k 2519473581451169 :=
  ⟨cell2_never_meet k, cell3_never_meet k, cell9_never_meet k, cell10_never_meet k, cell11_never_meet k, cell14_never_meet k, cell16_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ1072
