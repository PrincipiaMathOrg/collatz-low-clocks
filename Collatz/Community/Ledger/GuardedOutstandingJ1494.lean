set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1494.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1494, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1494 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1494.  For the 9 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1494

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










/-- Cell 0 at j = 1494: u = 0 + 1494*2 = 2988, B = 1721170, arrivals 151/89. -/
theorem cell0_arrivals :
    iter 151 1721170 = 1 ∧ iter 89 15490529 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1721170 ↔ P 15490529 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 150, value 2. -/
theorem cell0_meet : iter 150 1721170 = iter 150 15490529 := by
  decide +kernel
/-- Cell 1 at j = 1494: u = 1 + 1494*4 = 5977, B = 3442834, arrivals 152/152. -/
theorem cell1_arrivals :
    iter 152 3442834 = 1 ∧ iter 152 30985505 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3442834 ↔ P 30985505 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 18, value 775514. -/
theorem cell1_meet : iter 18 3442834 = iter 18 30985505 := by
  decide +kernel
/-- Cell 2 at j = 1494: u = 7 + 1494*8 = 11959, B = 6888466, arrivals 80/145. -/
theorem cell2_arrivals :
    iter 80 6888466 = 1 ∧ iter 145 61996193 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6888466 ↔ P 61996193 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 6888466 ≠ iter k 61996193 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 1494: u = 11 + 1494*16 = 23915, B = 13775122, arrivals 211/146. -/
theorem cell3_arrivals :
    iter 211 13775122 = 1 ∧ iter 146 123976097 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13775122 ↔ P 123976097 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 13775122 ≠ iter k 123976097 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 1494: u = 19 + 1494*32 = 47827, B = 27548434, arrivals 147/128. -/
theorem cell4_arrivals :
    iter 147 27548434 = 1 ∧ iter 128 247935905 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 27548434 ↔ P 247935905 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 27548434 ≠ iter k 247935905 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 1494: u = 3 + 1494*64 = 95619, B = 55076626, arrivals 186/129. -/
theorem cell5_arrivals :
    iter 186 55076626 = 1 ∧ iter 129 495689633 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 55076626 ↔ P 495689633 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 55076626 ≠ iter k 495689633 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 1494: u = 99 + 1494*128 = 191331, B = 110206738, arrivals 168/130. -/
theorem cell6_arrivals :
    iter 168 110206738 = 1 ∧ iter 130 991860641 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 110206738 ↔ P 991860641 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 167, value 2. -/
theorem cell6_meet : iter 167 110206738 = iter 167 991860641 := by
  decide +kernel
/-- Cell 7 at j = 1494: u = 35 + 1494*256 = 382499, B = 220319506, arrivals 150/77. -/
theorem cell7_arrivals :
    iter 150 220319506 = 1 ∧ iter 77 1982875553 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 220319506 ↔ P 1982875553 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 220319506 ≠ iter k 1982875553 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 1494: u = 419 + 1494*512 = 765347, B = 440839954, arrivals 132/62. -/
theorem cell8_arrivals :
    iter 132 440839954 = 1 ∧ iter 62 3967559585 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 440839954 ↔ P 3967559585 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 131, value 2. -/
theorem cell8_meet : iter 131 440839954 = iter 131 3967559585 := by
  decide +kernel
/-- Cell 9 at j = 1494: u = 675 + 1494*1024 = 1530531, B = 881585938, arrivals 152/152. -/
theorem cell9_arrivals :
    iter 152 881585938 = 1 ∧ iter 152 7934273441 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 881585938 ↔ P 7934273441 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 48, value 294860. -/
theorem cell9_meet : iter 48 881585938 = iter 48 7934273441 := by
  decide +kernel
/-- Cell 10 at j = 1494: u = 163 + 1494*2048 = 3059875, B = 1762488082, arrivals 80/134. -/
theorem cell10_arrivals :
    iter 80 1762488082 = 1 ∧ iter 134 15862392737 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1762488082 ↔ P 15862392737 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 133, value 2. -/
theorem cell10_meet : iter 133 1762488082 = iter 133 15862392737 := by
  decide +kernel
/-- Cell 11 at j = 1494: u = 1187 + 1494*4096 = 6120611, B = 3525472018, arrivals 162/135. -/
theorem cell11_arrivals :
    iter 162 3525472018 = 1 ∧ iter 135 31729248161 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3525472018 ↔ P 31729248161 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 3525472018 ≠ iter k 31729248161 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 1494: u = 7331 + 1494*8192 = 12246179, B = 7053799186, arrivals 101/163. -/
theorem cell12_arrivals :
    iter 101 7053799186 = 1 ∧ iter 163 63484192673 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7053799186 ↔ P 63484192673 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 162, value 2. -/
theorem cell12_meet : iter 162 7053799186 = iter 162 63484192673 := by
  decide +kernel
/-- Cell 13 at j = 1494: u = 3235 + 1494*16384 = 24480931, B = 14101016338, arrivals 183/156. -/
theorem cell13_arrivals :
    iter 183 14101016338 = 1 ∧ iter 156 126909147041 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14101016338 ↔ P 126909147041 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 14101016338 ≠ iter k 126909147041 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 1494: u = 11427 + 1494*32768 = 48966819, B = 28204887826, arrivals 176/176. -/
theorem cell14_arrivals :
    iter 176 28204887826 = 1 ∧ iter 176 253843990433 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 28204887826 ↔ P 253843990433 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 77, value 84044. -/
theorem cell14_meet : iter 77 28204887826 = iter 77 253843990433 := by
  decide +kernel
/-- Cell 16 at j = 1494: u = 27811 + 1494*131072 = 195849379, B = 112809242386, arrivals 105/197. -/
theorem cell16_arrivals :
    iter 105 112809242386 = 1 ∧ iter 197 1015283181473 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 112809242386 ↔ P 1015283181473 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 196, value 2. -/
theorem cell16_meet : iter 196 112809242386 = iter 196 1015283181473 := by
  decide +kernel
/-- Cell 17 at j = 1494: u = 224419 + 1494*262144 = 391867555, B = 225715711762, arrivals 168/171. -/
theorem cell17_arrivals :
    iter 168 225715711762 = 1 ∧ iter 171 2031441405857 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 225715711762 ↔ P 2031441405857 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 225715711762 ≠ iter k 2031441405857 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 1494: u = 93347 + 1494*524288 = 783379619, B = 451226660626, arrivals 142/199. -/
theorem cell18_arrivals :
    iter 142 451226660626 = 1 ∧ iter 199 4061039945633 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 451226660626 ↔ P 4061039945633 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 451226660626 ≠ iter k 4061039945633 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 1494: u = 409824419 + 1494*452984832 = 677169163427, B = 390049438134034, arrivals 226/204. -/
theorem cell28_arrivals :
    iter 226 390049438134034 = 1 ∧ iter 204 3510444943206305 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 390049438134034 ↔ P 3510444943206305 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 225, value 2. -/
theorem cell28_meet : iter 225 390049438134034 = iter 225 3510444943206305 := by
  decide +kernel
/-- The 9 opposite-parity cells at j = 1494: [2, 3, 4, 5, 7, 11, 13, 17, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 6888466 ≠ iter k 61996193 ∧
    iter k 13775122 ≠ iter k 123976097 ∧
    iter k 27548434 ≠ iter k 247935905 ∧
    iter k 55076626 ≠ iter k 495689633 ∧
    iter k 220319506 ≠ iter k 1982875553 ∧
    iter k 3525472018 ≠ iter k 31729248161 ∧
    iter k 14101016338 ≠ iter k 126909147041 ∧
    iter k 225715711762 ≠ iter k 2031441405857 ∧
    iter k 451226660626 ≠ iter k 4061039945633 :=
  ⟨cell2_never_meet k, cell3_never_meet k, cell4_never_meet k, cell5_never_meet k, cell7_never_meet k, cell11_never_meet k, cell13_never_meet k, cell17_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ1494
