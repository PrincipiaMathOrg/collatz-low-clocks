set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 232.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 232, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 232 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 232.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ232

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










/-- Cell 0 at j = 232: u = 0 + 232*2 = 464, B = 267346, arrivals 153/53. -/
theorem cell0_arrivals :
    iter 153 267346 = 1 ∧ iter 53 2406113 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 267346 ↔ P 2406113 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 152, value 2. -/
theorem cell0_meet : iter 152 267346 = iter 152 2406113 := by
  decide +kernel
/-- Cell 1 at j = 232: u = 1 + 232*4 = 929, B = 535186, arrivals 65/97. -/
theorem cell1_arrivals :
    iter 65 535186 = 1 ∧ iter 97 4816673 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 535186 ↔ P 4816673 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 96, value 2. -/
theorem cell1_meet : iter 96 535186 = iter 96 4816673 := by
  decide +kernel
/-- Cell 2 at j = 232: u = 7 + 232*8 = 1863, B = 1073170, arrivals 109/136. -/
theorem cell2_arrivals :
    iter 109 1073170 = 1 ∧ iter 136 9658529 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1073170 ↔ P 9658529 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 1073170 ≠ iter k 9658529 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 232: u = 11 + 232*16 = 3723, B = 2144530, arrivals 99/156. -/
theorem cell3_arrivals :
    iter 99 2144530 = 1 ∧ iter 156 19300769 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2144530 ↔ P 19300769 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 2144530 ≠ iter k 19300769 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 232: u = 19 + 232*32 = 7443, B = 4287250, arrivals 84/84. -/
theorem cell4_arrivals :
    iter 84 4287250 = 1 ∧ iter 84 38585249 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4287250 ↔ P 38585249 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 32, value 128909. -/
theorem cell4_meet : iter 32 4287250 = iter 32 38585249 := by
  decide +kernel
/-- Cell 5 at j = 232: u = 3 + 232*64 = 14851, B = 8554258, arrivals 58/185. -/
theorem cell5_arrivals :
    iter 58 8554258 = 1 ∧ iter 185 76988321 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8554258 ↔ P 76988321 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 8554258 ≠ iter k 76988321 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 232: u = 99 + 232*128 = 29795, B = 17162002, arrivals 102/140. -/
theorem cell6_arrivals :
    iter 102 17162002 = 1 ∧ iter 140 154458017 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17162002 ↔ P 154458017 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 139, value 2. -/
theorem cell6_meet : iter 139 17162002 = iter 139 154458017 := by
  decide +kernel
/-- Cell 7 at j = 232: u = 35 + 232*256 = 59427, B = 34230034, arrivals 103/103. -/
theorem cell7_arrivals :
    iter 103 34230034 = 1 ∧ iter 103 308070305 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 34230034 ↔ P 308070305 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 3426869. -/
theorem cell7_meet : iter 16 34230034 = iter 16 308070305 := by
  decide +kernel
/-- Cell 8 at j = 232: u = 419 + 232*512 = 119203, B = 68661010, arrivals 104/104. -/
theorem cell8_arrivals :
    iter 104 68661010 = 1 ∧ iter 104 617949089 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 68661010 ↔ P 617949089 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 18, value 5155391. -/
theorem cell8_meet : iter 18 68661010 = iter 18 617949089 := by
  decide +kernel
/-- Cell 9 at j = 232: u = 675 + 232*1024 = 238243, B = 137228050, arrivals 124/124. -/
theorem cell9_arrivals :
    iter 124 137228050 = 1 ∧ iter 124 1235052449 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 137228050 ↔ P 1235052449 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 24, value 4346885. -/
theorem cell9_meet : iter 24 137228050 = iter 24 1235052449 := by
  decide +kernel
/-- Cell 10 at j = 232: u = 163 + 232*2048 = 475299, B = 273772306, arrivals 106/163. -/
theorem cell10_arrivals :
    iter 106 273772306 = 1 ∧ iter 163 2463950753 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 273772306 ↔ P 2463950753 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 273772306 ≠ iter k 2463950753 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 232: u = 1187 + 232*4096 = 951459, B = 548040466, arrivals 172/75. -/
theorem cell11_arrivals :
    iter 172 548040466 = 1 ∧ iter 75 4932364193 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 548040466 ↔ P 4932364193 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 548040466 ≠ iter k 4932364193 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 232: u = 7331 + 232*8192 = 1907875, B = 1098936082, arrivals 108/108. -/
theorem cell12_arrivals :
    iter 108 1098936082 = 1 ∧ iter 108 9890424737 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1098936082 ↔ P 9890424737 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 84, value 692. -/
theorem cell12_meet : iter 84 1098936082 = iter 84 9890424737 := by
  decide +kernel
/-- Cell 13 at j = 232: u = 3235 + 232*16384 = 3804323, B = 2191290130, arrivals 193/166. -/
theorem cell13_arrivals :
    iter 193 2191290130 = 1 ∧ iter 166 19721611169 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2191290130 ↔ P 19721611169 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 2191290130 ≠ iter k 19721611169 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 232: u = 11427 + 232*32768 = 7613603, B = 4385435410, arrivals 78/167. -/
theorem cell14_arrivals :
    iter 78 4385435410 = 1 ∧ iter 167 39468918689 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4385435410 ↔ P 39468918689 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 4385435410 ≠ iter k 39468918689 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 232: u = 27811 + 232*131072 = 30436515, B = 17531432722, arrivals 180/188. -/
theorem cell16_arrivals :
    iter 180 17531432722 = 1 ∧ iter 188 157782894497 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17531432722 ↔ P 157782894497 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 187, value 2. -/
theorem cell16_meet : iter 187 17531432722 = iter 187 157782894497 := by
  decide +kernel
/-- Cell 17 at j = 232: u = 224419 + 232*262144 = 61041827, B = 35160092434, arrivals 162/189. -/
theorem cell17_arrivals :
    iter 162 35160092434 = 1 ∧ iter 189 316440831905 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 35160092434 ↔ P 316440831905 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 35160092434 ≠ iter k 316440831905 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 232: u = 93347 + 232*524288 = 121728163, B = 70115421970, arrivals 144/114. -/
theorem cell18_arrivals :
    iter 144 70115421970 = 1 ∧ iter 114 631038797729 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 70115421970 ↔ P 631038797729 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 143, value 2. -/
theorem cell18_meet : iter 143 70115421970 = iter 143 631038797729 := by
  decide +kernel
/-- Cell 28 at j = 232: u = 409824419 + 232*452984832 = 105502305443, B = 60769327935250, arrivals 157/157. -/
theorem cell28_arrivals :
    iter 157 60769327935250 = 1 ∧ iter 157 546923951417249 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 60769327935250 ↔ P 546923951417249 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 40, value 64237472759. -/
theorem cell28_meet : iter 40 60769327935250 = iter 40 546923951417249 := by
  decide +kernel
/-- The 8 opposite-parity cells at j = 232: [2, 3, 5, 10, 11, 13, 14, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 1073170 ≠ iter k 9658529 ∧
    iter k 2144530 ≠ iter k 19300769 ∧
    iter k 8554258 ≠ iter k 76988321 ∧
    iter k 273772306 ≠ iter k 2463950753 ∧
    iter k 548040466 ≠ iter k 4932364193 ∧
    iter k 2191290130 ≠ iter k 19721611169 ∧
    iter k 4385435410 ≠ iter k 39468918689 ∧
    iter k 35160092434 ≠ iter k 316440831905 :=
  ⟨cell2_never_meet k, cell3_never_meet k, cell5_never_meet k, cell10_never_meet k, cell11_never_meet k, cell13_never_meet k, cell14_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ232
