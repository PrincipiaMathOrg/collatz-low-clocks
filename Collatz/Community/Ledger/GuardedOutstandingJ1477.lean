set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1477.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1477, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1477 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1477.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1477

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










/-- Cell 0 at j = 1477: u = 0 + 1477*2 = 2954, B = 1701586, arrivals 143/162. -/
theorem cell0_arrivals :
    iter 143 1701586 = 1 ∧ iter 162 15314273 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1701586 ↔ P 15314273 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 1701586 ≠ iter k 15314273 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 1477: u = 1 + 1477*4 = 5909, B = 3403666, arrivals 117/163. -/
theorem cell1_arrivals :
    iter 117 3403666 = 1 ∧ iter 163 30632993 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3403666 ↔ P 30632993 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 162, value 2. -/
theorem cell1_meet : iter 162 3403666 = iter 162 30632993 := by
  decide +kernel
/-- Cell 2 at j = 1477: u = 7 + 1477*8 = 11823, B = 6810130, arrivals 126/164. -/
theorem cell2_arrivals :
    iter 126 6810130 = 1 ∧ iter 164 61291169 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6810130 ↔ P 61291169 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 163, value 2. -/
theorem cell2_meet : iter 163 6810130 = iter 163 61291169 := by
  decide +kernel
/-- Cell 3 at j = 1477: u = 11 + 1477*16 = 23643, B = 13618450, arrivals 89/146. -/
theorem cell3_arrivals :
    iter 89 13618450 = 1 ∧ iter 146 122566049 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13618450 ↔ P 122566049 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 13618450 ≠ iter k 122566049 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 1477: u = 19 + 1477*32 = 47283, B = 27235090, arrivals 93/142. -/
theorem cell4_arrivals :
    iter 93 27235090 = 1 ∧ iter 142 245115809 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 27235090 ↔ P 245115809 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 27235090 ≠ iter k 245115809 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 1477: u = 3 + 1477*64 = 94531, B = 54449938, arrivals 121/167. -/
theorem cell5_arrivals :
    iter 121 54449938 = 1 ∧ iter 167 490049441 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 54449938 ↔ P 490049441 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 166, value 2. -/
theorem cell5_meet : iter 166 54449938 = iter 166 490049441 := by
  decide +kernel
/-- Cell 6 at j = 1477: u = 99 + 1477*128 = 189155, B = 108953362, arrivals 95/149. -/
theorem cell6_arrivals :
    iter 95 108953362 = 1 ∧ iter 149 980580257 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 108953362 ↔ P 980580257 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 148, value 2. -/
theorem cell6_meet : iter 148 108953362 = iter 148 980580257 := by
  decide +kernel
/-- Cell 7 at j = 1477: u = 35 + 1477*256 = 378147, B = 217812754, arrivals 207/169. -/
theorem cell7_arrivals :
    iter 207 217812754 = 1 ∧ iter 169 1960314785 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 217812754 ↔ P 1960314785 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 206, value 2. -/
theorem cell7_meet : iter 206 217812754 = iter 206 1960314785 := by
  decide +kernel
/-- Cell 8 at j = 1477: u = 419 + 1477*512 = 756643, B = 435826450, arrivals 97/151. -/
theorem cell8_arrivals :
    iter 97 435826450 = 1 ∧ iter 151 3922438049 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 435826450 ↔ P 3922438049 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 150, value 2. -/
theorem cell8_meet : iter 150 435826450 = iter 150 3922438049 := by
  decide +kernel
/-- Cell 9 at j = 1477: u = 675 + 1477*1024 = 1513123, B = 871558930, arrivals 152/95. -/
theorem cell9_arrivals :
    iter 152 871558930 = 1 ∧ iter 95 7844030369 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 871558930 ↔ P 7844030369 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 871558930 ≠ iter k 7844030369 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 1477: u = 163 + 1477*2048 = 3025059, B = 1742434066, arrivals 218/148. -/
theorem cell10_arrivals :
    iter 218 1742434066 = 1 ∧ iter 148 15681906593 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1742434066 ↔ P 15681906593 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 217, value 2. -/
theorem cell10_meet : iter 217 1742434066 = iter 217 15681906593 := by
  decide +kernel
/-- Cell 11 at j = 1477: u = 1187 + 1477*4096 = 6050979, B = 3485363986, arrivals 127/127. -/
theorem cell11_arrivals :
    iter 127 3485363986 = 1 ∧ iter 127 31368275873 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3485363986 ↔ P 31368275873 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 32, value 34932395. -/
theorem cell11_meet : iter 32 3485363986 = iter 32 31368275873 := by
  decide +kernel
/-- Cell 12 at j = 1477: u = 7331 + 1477*8192 = 12106915, B = 6973583122, arrivals 128/185. -/
theorem cell12_arrivals :
    iter 128 6973583122 = 1 ∧ iter 185 62762248097 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6973583122 ↔ P 62762248097 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 6973583122 ≠ iter k 62762248097 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 1477: u = 3235 + 1477*16384 = 24202403, B = 13940584210, arrivals 156/151. -/
theorem cell13_arrivals :
    iter 156 13940584210 = 1 ∧ iter 151 125465257889 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13940584210 ↔ P 125465257889 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 13940584210 ≠ iter k 125465257889 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 1477: u = 11427 + 1477*32768 = 48409763, B = 27884023570, arrivals 176/241. -/
theorem cell14_arrivals :
    iter 176 27884023570 = 1 ∧ iter 241 250956212129 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 27884023570 ↔ P 250956212129 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 27884023570 ≠ iter k 250956212129 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 1477: u = 27811 + 1477*131072 = 193621155, B = 111525785362, arrivals 159/159. -/
theorem cell16_arrivals :
    iter 159 111525785362 = 1 ∧ iter 159 1003732068257 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 111525785362 ↔ P 1003732068257 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 78, value 498476. -/
theorem cell16_meet : iter 78 111525785362 = iter 78 1003732068257 := by
  decide +kernel
/-- Cell 17 at j = 1477: u = 224419 + 1477*262144 = 387411107, B = 223148797714, arrivals 103/179. -/
theorem cell17_arrivals :
    iter 103 223148797714 = 1 ∧ iter 179 2008339179425 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 223148797714 ↔ P 2008339179425 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 178, value 2. -/
theorem cell17_meet : iter 178 223148797714 = iter 178 2008339179425 := by
  decide +kernel
/-- Cell 18 at j = 1477: u = 93347 + 1477*524288 = 774466723, B = 446092832530, arrivals 283/134. -/
theorem cell18_arrivals :
    iter 283 446092832530 = 1 ∧ iter 134 4014835492769 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 446092832530 ↔ P 4014835492769 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 446092832530 ≠ iter k 4014835492769 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 1477: u = 409824419 + 1477*452984832 = 669468421283, B = 385613810659090, arrivals 112/112. -/
theorem cell28_arrivals :
    iter 112 385613810659090 = 1 ∧ iter 112 3470524295931809 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 385613810659090 ↔ P 3470524295931809 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 68, value 29888768. -/
theorem cell28_meet : iter 68 385613810659090 = iter 68 3470524295931809 := by
  decide +kernel
/-- The 8 opposite-parity cells at j = 1477: [0, 3, 4, 9, 12, 13, 14, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 1701586 ≠ iter k 15314273 ∧
    iter k 13618450 ≠ iter k 122566049 ∧
    iter k 27235090 ≠ iter k 245115809 ∧
    iter k 871558930 ≠ iter k 7844030369 ∧
    iter k 6973583122 ≠ iter k 62762248097 ∧
    iter k 13940584210 ≠ iter k 125465257889 ∧
    iter k 27884023570 ≠ iter k 250956212129 ∧
    iter k 446092832530 ≠ iter k 4014835492769 :=
  ⟨cell0_never_meet k, cell3_never_meet k, cell4_never_meet k, cell9_never_meet k, cell12_never_meet k, cell13_never_meet k, cell14_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ1477
