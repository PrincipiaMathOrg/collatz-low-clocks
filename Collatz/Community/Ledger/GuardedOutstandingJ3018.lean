set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3018.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3018, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3018 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3018.  For the 11 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3018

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










/-- Cell 0 at j = 3018: u = 0 + 3018*2 = 6036, B = 3476818, arrivals 106/133. -/
theorem cell0_arrivals :
    iter 106 3476818 = 1 ∧ iter 133 31291361 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3476818 ↔ P 31291361 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 3476818 ≠ iter k 31291361 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 3018: u = 1 + 3018*4 = 12073, B = 6954130, arrivals 126/107. -/
theorem cell1_arrivals :
    iter 126 6954130 = 1 ∧ iter 107 62587169 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6954130 ↔ P 62587169 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 6954130 ≠ iter k 62587169 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 3018: u = 7 + 3018*8 = 24151, B = 13911058, arrivals 70/165. -/
theorem cell2_arrivals :
    iter 70 13911058 = 1 ∧ iter 165 125199521 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13911058 ↔ P 125199521 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 13911058 ≠ iter k 125199521 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 3018: u = 11 + 3018*16 = 48299, B = 27820306, arrivals 71/109. -/
theorem cell3_arrivals :
    iter 71 27820306 = 1 ∧ iter 109 250382753 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 27820306 ↔ P 250382753 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 108, value 2. -/
theorem cell3_meet : iter 108 27820306 = iter 108 250382753 := by
  decide +kernel
/-- Cell 4 at j = 3018: u = 19 + 3018*32 = 96595, B = 55638802, arrivals 129/110. -/
theorem cell4_arrivals :
    iter 129 55638802 = 1 ∧ iter 110 500749217 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 55638802 ↔ P 500749217 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 55638802 ≠ iter k 500749217 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 3018: u = 3 + 3018*64 = 193155, B = 111257362, arrivals 260/168. -/
theorem cell5_arrivals :
    iter 260 111257362 = 1 ∧ iter 168 1001316257 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 111257362 ↔ P 1001316257 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 259, value 2. -/
theorem cell5_meet : iter 259 111257362 = iter 259 1001316257 := by
  decide +kernel
/-- Cell 6 at j = 3018: u = 99 + 3018*128 = 386403, B = 222568210, arrivals 112/169. -/
theorem cell6_arrivals :
    iter 112 222568210 = 1 ∧ iter 169 2003113889 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 222568210 ↔ P 2003113889 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 222568210 ≠ iter k 2003113889 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 3018: u = 35 + 3018*256 = 772643, B = 445042450, arrivals 140/140. -/
theorem cell7_arrivals :
    iter 140 445042450 = 1 ∧ iter 140 4005382049 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 445042450 ↔ P 4005382049 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 68, value 25148. -/
theorem cell7_meet : iter 68 445042450 = iter 68 4005382049 := by
  decide +kernel
/-- Cell 8 at j = 3018: u = 419 + 3018*512 = 1545635, B = 890285842, arrivals 98/76. -/
theorem cell8_arrivals :
    iter 98 890285842 = 1 ∧ iter 76 8012572577 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 890285842 ↔ P 8012572577 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 97, value 2. -/
theorem cell8_meet : iter 97 890285842 = iter 97 8012572577 := by
  decide +kernel
/-- Cell 9 at j = 3018: u = 675 + 3018*1024 = 3091107, B = 1780477714, arrivals 164/96. -/
theorem cell9_arrivals :
    iter 164 1780477714 = 1 ∧ iter 96 16024299425 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1780477714 ↔ P 16024299425 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 163, value 2. -/
theorem cell9_meet : iter 163 1780477714 = iter 163 16024299425 := by
  decide +kernel
/-- Cell 10 at j = 3018: u = 163 + 3018*2048 = 6181027, B = 3560271634, arrivals 211/146. -/
theorem cell10_arrivals :
    iter 211 3560271634 = 1 ∧ iter 146 32042444705 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3560271634 ↔ P 32042444705 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 3560271634 ≠ iter k 32042444705 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 3018: u = 1187 + 3018*4096 = 12362915, B = 7121039122, arrivals 163/174. -/
theorem cell11_arrivals :
    iter 163 7121039122 = 1 ∧ iter 174 64089352097 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7121039122 ↔ P 64089352097 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 7121039122 ≠ iter k 64089352097 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 3018: u = 7331 + 3018*8192 = 24730787, B = 14244933394, arrivals 175/164. -/
theorem cell12_arrivals :
    iter 175 14244933394 = 1 ∧ iter 164 128204400545 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14244933394 ↔ P 128204400545 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 14244933394 ≠ iter k 128204400545 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 3018: u = 3235 + 3018*16384 = 49450147, B = 28483284754, arrivals 146/103. -/
theorem cell13_arrivals :
    iter 146 28483284754 = 1 ∧ iter 103 256349562785 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 28483284754 ↔ P 256349562785 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 28483284754 ≠ iter k 256349562785 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 3018: u = 11427 + 3018*32768 = 98905251, B = 56969424658, arrivals 147/185. -/
theorem cell14_arrivals :
    iter 147 56969424658 = 1 ∧ iter 185 512724821921 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 56969424658 ↔ P 512724821921 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 184, value 2. -/
theorem cell14_meet : iter 184 56969424658 = iter 184 512724821921 := by
  decide +kernel
/-- Cell 16 at j = 3018: u = 27811 + 3018*131072 = 395603107, B = 227867389714, arrivals 168/152. -/
theorem cell16_arrivals :
    iter 168 227867389714 = 1 ∧ iter 152 2050806507425 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 227867389714 ↔ P 2050806507425 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 167, value 2. -/
theorem cell16_meet : iter 167 227867389714 = iter 167 2050806507425 := by
  decide +kernel
/-- Cell 17 at j = 3018: u = 224419 + 3018*262144 = 791375011, B = 455832006418, arrivals 107/226. -/
theorem cell17_arrivals :
    iter 107 455832006418 = 1 ∧ iter 226 4102488057761 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 455832006418 ↔ P 4102488057761 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 455832006418 ≠ iter k 4102488057761 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 3018: u = 93347 + 3018*524288 = 1582394531, B = 911459249938, arrivals 154/189. -/
theorem cell18_arrivals :
    iter 154 911459249938 = 1 ∧ iter 189 8203133249441 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 911459249938 ↔ P 8203133249441 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 911459249938 ≠ iter k 8203133249441 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 3018: u = 409824419 + 3018*452984832 = 1367518047395, B = 787690395299602, arrivals 175/175. -/
theorem cell28_arrivals :
    iter 175 787690395299602 = 1 ∧ iter 175 7089213557696417 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 787690395299602 ↔ P 7089213557696417 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 51, value 3659081816. -/
theorem cell28_meet : iter 51 787690395299602 = iter 51 7089213557696417 := by
  decide +kernel
/-- The 11 opposite-parity cells at j = 3018: [0, 1, 2, 4, 6, 10, 11, 12, 13, 17, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 3476818 ≠ iter k 31291361 ∧
    iter k 6954130 ≠ iter k 62587169 ∧
    iter k 13911058 ≠ iter k 125199521 ∧
    iter k 55638802 ≠ iter k 500749217 ∧
    iter k 222568210 ≠ iter k 2003113889 ∧
    iter k 3560271634 ≠ iter k 32042444705 ∧
    iter k 7121039122 ≠ iter k 64089352097 ∧
    iter k 14244933394 ≠ iter k 128204400545 ∧
    iter k 28483284754 ≠ iter k 256349562785 ∧
    iter k 455832006418 ≠ iter k 4102488057761 ∧
    iter k 911459249938 ≠ iter k 8203133249441 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell2_never_meet k, cell4_never_meet k, cell6_never_meet k, cell10_never_meet k, cell11_never_meet k, cell12_never_meet k, cell13_never_meet k, cell17_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ3018
