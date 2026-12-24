set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1854.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1854, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1854 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1854.  For the 10 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1854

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










/-- Cell 0 at j = 1854: u = 0 + 1854*2 = 3708, B = 2135890, arrivals 67/156. -/
theorem cell0_arrivals :
    iter 67 2135890 = 1 ∧ iter 156 19223009 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2135890 ↔ P 19223009 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 2135890 ≠ iter k 19223009 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 1854: u = 1 + 1854*4 = 7417, B = 4272274, arrivals 157/84. -/
theorem cell1_arrivals :
    iter 157 4272274 = 1 ∧ iter 84 38450465 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4272274 ↔ P 38450465 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 4272274 ≠ iter k 38450465 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 1854: u = 7 + 1854*8 = 14839, B = 8547346, arrivals 185/185. -/
theorem cell2_arrivals :
    iter 185 8547346 = 1 ∧ iter 185 76926113 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8547346 ↔ P 76926113 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 59, value 27479. -/
theorem cell2_meet : iter 59 8547346 = iter 59 76926113 := by
  decide +kernel
/-- Cell 3 at j = 1854: u = 11 + 1854*16 = 29675, B = 17092882, arrivals 70/197. -/
theorem cell3_arrivals :
    iter 70 17092882 = 1 ∧ iter 197 153835937 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17092882 ↔ P 153835937 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 17092882 ≠ iter k 153835937 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 1854: u = 19 + 1854*32 = 59347, B = 34183954, arrivals 198/133. -/
theorem cell4_arrivals :
    iter 198 34183954 = 1 ∧ iter 133 307655585 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 34183954 ↔ P 307655585 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 34183954 ≠ iter k 307655585 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 1854: u = 3 + 1854*64 = 118659, B = 68347666, arrivals 161/72. -/
theorem cell5_arrivals :
    iter 161 68347666 = 1 ∧ iter 72 615128993 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 68347666 ↔ P 615128993 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 68347666 ≠ iter k 615128993 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 1854: u = 99 + 1854*128 = 237411, B = 136748818, arrivals 127/73. -/
theorem cell6_arrivals :
    iter 127 136748818 = 1 ∧ iter 73 1230739361 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 136748818 ↔ P 1230739361 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 126, value 2. -/
theorem cell6_meet : iter 126 136748818 = iter 126 1230739361 := by
  decide +kernel
/-- Cell 7 at j = 1854: u = 35 + 1854*256 = 474659, B = 273403666, arrivals 90/174. -/
theorem cell7_arrivals :
    iter 90 273403666 = 1 ∧ iter 174 2460632993 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 273403666 ↔ P 2460632993 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 173, value 2. -/
theorem cell7_meet : iter 173 273403666 = iter 173 2460632993 := by
  decide +kernel
/-- Cell 8 at j = 1854: u = 419 + 1854*512 = 949667, B = 547008274, arrivals 164/164. -/
theorem cell8_arrivals :
    iter 164 547008274 = 1 ∧ iter 164 4923074465 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 547008274 ↔ P 4923074465 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 19, value 61607918. -/
theorem cell8_meet : iter 19 547008274 = iter 19 4923074465 := by
  decide +kernel
/-- Cell 9 at j = 1854: u = 675 + 1854*1024 = 1899171, B = 1093922578, arrivals 146/287. -/
theorem cell9_arrivals :
    iter 146 1093922578 = 1 ∧ iter 287 9845303201 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1093922578 ↔ P 9845303201 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 1093922578 ≠ iter k 9845303201 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 1854: u = 163 + 1854*2048 = 3797155, B = 2187161362, arrivals 166/147. -/
theorem cell10_arrivals :
    iter 166 2187161362 = 1 ∧ iter 147 19684452257 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2187161362 ↔ P 19684452257 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 2187161362 ≠ iter k 19684452257 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 1854: u = 1187 + 1854*4096 = 7595171, B = 4374818578, arrivals 167/129. -/
theorem cell11_arrivals :
    iter 167 4374818578 = 1 ∧ iter 129 39373367201 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4374818578 ↔ P 39373367201 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 166, value 2. -/
theorem cell11_meet : iter 166 4374818578 = iter 166 39373367201 := by
  decide +kernel
/-- Cell 12 at j = 1854: u = 7331 + 1854*8192 = 15195299, B = 8752492306, arrivals 195/149. -/
theorem cell12_arrivals :
    iter 195 8752492306 = 1 ∧ iter 149 78772430753 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8752492306 ↔ P 78772430753 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 194, value 2. -/
theorem cell12_meet : iter 194 8752492306 = iter 194 78772430753 := by
  decide +kernel
/-- Cell 13 at j = 1854: u = 3235 + 1854*16384 = 30379171, B = 17498402578, arrivals 234/131. -/
theorem cell13_arrivals :
    iter 234 17498402578 = 1 ∧ iter 131 157485623201 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17498402578 ↔ P 157485623201 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 17498402578 ≠ iter k 157485623201 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 1854: u = 11427 + 1854*32768 = 60763299, B = 34999660306, arrivals 170/181. -/
theorem cell14_arrivals :
    iter 170 34999660306 = 1 ∧ iter 181 314996942753 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 34999660306 ↔ P 314996942753 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 34999660306 ≠ iter k 314996942753 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 1854: u = 27811 + 1854*131072 = 243035299, B = 139988332306, arrivals 118/237. -/
theorem cell16_arrivals :
    iter 118 139988332306 = 1 ∧ iter 237 1259894990753 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 139988332306 ↔ P 1259894990753 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 139988332306 ≠ iter k 1259894990753 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 1854: u = 224419 + 1854*262144 = 486239395, B = 280073891602, arrivals 173/211. -/
theorem cell17_arrivals :
    iter 173 280073891602 = 1 ∧ iter 211 2520665024417 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 280073891602 ↔ P 2520665024417 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 210, value 2. -/
theorem cell17_meet : iter 210 280073891602 = iter 210 2520665024417 := by
  decide +kernel
/-- Cell 18 at j = 1854: u = 93347 + 1854*524288 = 972123299, B = 559943020306, arrivals 136/174. -/
theorem cell18_arrivals :
    iter 136 559943020306 = 1 ∧ iter 174 5039487182753 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 559943020306 ↔ P 5039487182753 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 173, value 2. -/
theorem cell18_meet : iter 173 559943020306 = iter 173 5039487182753 := by
  decide +kernel
/-- Cell 28 at j = 1854: u = 409824419 + 1854*452984832 = 840243702947, B = 483980372897554, arrivals 160/174. -/
theorem cell28_arrivals :
    iter 160 483980372897554 = 1 ∧ iter 174 4355823356077985 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 483980372897554 ↔ P 4355823356077985 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 173, value 2. -/
theorem cell28_meet : iter 173 483980372897554 = iter 173 4355823356077985 := by
  decide +kernel
/-- The 10 opposite-parity cells at j = 1854: [0, 1, 3, 4, 5, 9, 10, 13, 14, 16]. -/
theorem never_meet_cells (k : Nat) :
    iter k 2135890 ≠ iter k 19223009 ∧
    iter k 4272274 ≠ iter k 38450465 ∧
    iter k 17092882 ≠ iter k 153835937 ∧
    iter k 34183954 ≠ iter k 307655585 ∧
    iter k 68347666 ≠ iter k 615128993 ∧
    iter k 1093922578 ≠ iter k 9845303201 ∧
    iter k 2187161362 ≠ iter k 19684452257 ∧
    iter k 17498402578 ≠ iter k 157485623201 ∧
    iter k 34999660306 ≠ iter k 314996942753 ∧
    iter k 139988332306 ≠ iter k 1259894990753 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell3_never_meet k, cell4_never_meet k, cell5_never_meet k, cell9_never_meet k, cell10_never_meet k, cell13_never_meet k, cell14_never_meet k, cell16_never_meet k⟩

end GuardedOutstandingJ1854
