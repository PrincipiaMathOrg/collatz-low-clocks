set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1514.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1514, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1514 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1514.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1514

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










/-- Cell 0 at j = 1514: u = 0 + 1514*2 = 3028, B = 1744210, arrivals 70/105. -/
theorem cell0_arrivals :
    iter 70 1744210 = 1 ∧ iter 105 15697889 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1744210 ↔ P 15697889 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 1744210 ≠ iter k 15697889 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 1514: u = 1 + 1514*4 = 6057, B = 3488914, arrivals 144/163. -/
theorem cell1_arrivals :
    iter 144 3488914 = 1 ∧ iter 163 31400225 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3488914 ↔ P 31400225 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 3488914 ≠ iter k 31400225 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 1514: u = 7 + 1514*8 = 12119, B = 6980626, arrivals 107/72. -/
theorem cell2_arrivals :
    iter 107 6980626 = 1 ∧ iter 72 62825633 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6980626 ↔ P 62825633 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 6980626 ≠ iter k 62825633 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 1514: u = 11 + 1514*16 = 24235, B = 13959442, arrivals 73/108. -/
theorem cell3_arrivals :
    iter 73 13959442 = 1 ∧ iter 108 125634977 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13959442 ↔ P 125634977 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 13959442 ≠ iter k 125634977 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 1514: u = 19 + 1514*32 = 48467, B = 27917074, arrivals 71/109. -/
theorem cell4_arrivals :
    iter 71 27917074 = 1 ∧ iter 109 251253665 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 27917074 ↔ P 251253665 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 108, value 2. -/
theorem cell4_meet : iter 108 27917074 = iter 108 251253665 := by
  decide +kernel
/-- Cell 5 at j = 1514: u = 3 + 1514*64 = 96899, B = 55813906, arrivals 75/194. -/
theorem cell5_arrivals :
    iter 75 55813906 = 1 ∧ iter 194 502325153 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 55813906 ↔ P 502325153 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 55813906 ≠ iter k 502325153 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 1514: u = 99 + 1514*128 = 193891, B = 111681298, arrivals 111/111. -/
theorem cell6_arrivals :
    iter 111 111681298 = 1 ∧ iter 111 1005131681 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 111681298 ↔ P 1005131681 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 93, value 101. -/
theorem cell6_meet : iter 93 111681298 = iter 93 1005131681 := by
  decide +kernel
/-- Cell 7 at j = 1514: u = 35 + 1514*256 = 387619, B = 223268626, arrivals 112/112. -/
theorem cell7_arrivals :
    iter 112 223268626 = 1 ∧ iter 112 2009417633 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 223268626 ↔ P 2009417633 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 29, value 663032. -/
theorem cell7_meet : iter 29 223268626 = iter 29 2009417633 := by
  decide +kernel
/-- Cell 8 at j = 1514: u = 419 + 1514*512 = 775587, B = 446738194, arrivals 140/140. -/
theorem cell8_arrivals :
    iter 140 446738194 = 1 ∧ iter 140 4020643745 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 446738194 ↔ P 4020643745 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 21, value 113208293. -/
theorem cell8_meet : iter 21 446738194 = iter 21 4020643745 := by
  decide +kernel
/-- Cell 9 at j = 1514: u = 675 + 1514*1024 = 1551011, B = 893382418, arrivals 198/79. -/
theorem cell9_arrivals :
    iter 198 893382418 = 1 ∧ iter 79 8040441761 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 893382418 ↔ P 8040441761 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 893382418 ≠ iter k 8040441761 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 1514: u = 163 + 1514*2048 = 3100835, B = 1786081042, arrivals 180/115. -/
theorem cell10_arrivals :
    iter 180 1786081042 = 1 ∧ iter 115 16074729377 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1786081042 ↔ P 16074729377 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 1786081042 ≠ iter k 16074729377 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 1514: u = 1187 + 1514*4096 = 6202531, B = 3572657938, arrivals 135/143. -/
theorem cell11_arrivals :
    iter 135 3572657938 = 1 ∧ iter 143 32153921441 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3572657938 ↔ P 32153921441 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 142, value 2. -/
theorem cell11_meet : iter 142 3572657938 = iter 142 32153921441 := by
  decide +kernel
/-- Cell 12 at j = 1514: u = 7331 + 1514*8192 = 12410019, B = 7148171026, arrivals 144/182. -/
theorem cell12_arrivals :
    iter 144 7148171026 = 1 ∧ iter 182 64333539233 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7148171026 ↔ P 64333539233 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 181, value 2. -/
theorem cell12_meet : iter 181 7148171026 = iter 181 64333539233 := by
  decide +kernel
/-- Cell 13 at j = 1514: u = 3235 + 1514*16384 = 24808611, B = 14289760018, arrivals 145/145. -/
theorem cell13_arrivals :
    iter 145 14289760018 = 1 ∧ iter 145 128607840161 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14289760018 ↔ P 128607840161 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 63, value 35444. -/
theorem cell13_meet : iter 63 14289760018 = iter 63 128607840161 := by
  decide +kernel
/-- Cell 14 at j = 1514: u = 11427 + 1514*32768 = 49622179, B = 28582375186, arrivals 119/119. -/
theorem cell14_arrivals :
    iter 119 28582375186 = 1 ∧ iter 119 257241376673 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 28582375186 ↔ P 257241376673 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 54, value 4033028. -/
theorem cell14_meet : iter 54 28582375186 = iter 54 257241376673 := by
  decide +kernel
/-- Cell 16 at j = 1514: u = 27811 + 1514*131072 = 198470819, B = 114319191826, arrivals 86/140. -/
theorem cell16_arrivals :
    iter 86 114319191826 = 1 ∧ iter 140 1028872726433 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 114319191826 ↔ P 1028872726433 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 139, value 2. -/
theorem cell16_meet : iter 139 114319191826 = iter 139 1028872726433 := by
  decide +kernel
/-- Cell 17 at j = 1514: u = 224419 + 1514*262144 = 397110435, B = 228735610642, arrivals 149/225. -/
theorem cell17_arrivals :
    iter 149 228735610642 = 1 ∧ iter 225 2058620495777 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 228735610642 ↔ P 2058620495777 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 224, value 2. -/
theorem cell17_meet : iter 224 228735610642 = iter 224 2058620495777 := by
  decide +kernel
/-- Cell 18 at j = 1514: u = 93347 + 1514*524288 = 793865379, B = 457266458386, arrivals 188/264. -/
theorem cell18_arrivals :
    iter 188 457266458386 = 1 ∧ iter 264 4115398125473 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 457266458386 ↔ P 4115398125473 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 263, value 2. -/
theorem cell18_meet : iter 263 457266458386 = iter 263 4115398125473 := by
  decide +kernel
/-- Cell 28 at j = 1514: u = 409824419 + 1514*452984832 = 686228860067, B = 395267823398674, arrivals 296/296. -/
theorem cell28_arrivals :
    iter 296 395267823398674 = 1 ∧ iter 296 3557410410588065 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 395267823398674 ↔ P 3557410410588065 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 124, value 63816401. -/
theorem cell28_meet : iter 124 395267823398674 = iter 124 3557410410588065 := by
  decide +kernel
/-- The 7 opposite-parity cells at j = 1514: [0, 1, 2, 3, 5, 9, 10]. -/
theorem never_meet_cells (k : Nat) :
    iter k 1744210 ≠ iter k 15697889 ∧
    iter k 3488914 ≠ iter k 31400225 ∧
    iter k 6980626 ≠ iter k 62825633 ∧
    iter k 13959442 ≠ iter k 125634977 ∧
    iter k 55813906 ≠ iter k 502325153 ∧
    iter k 893382418 ≠ iter k 8040441761 ∧
    iter k 1786081042 ≠ iter k 16074729377 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell2_never_meet k, cell3_never_meet k, cell5_never_meet k, cell9_never_meet k, cell10_never_meet k⟩

end GuardedOutstandingJ1514
