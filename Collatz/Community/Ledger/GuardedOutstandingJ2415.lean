set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2415.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2415, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2415 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2415.  For the 5 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2415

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










/-- Cell 0 at j = 2415: u = 0 + 2415*2 = 4830, B = 2782162, arrivals 74/74. -/
theorem cell0_arrivals :
    iter 74 2782162 = 1 ∧ iter 74 25039457 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2782162 ↔ P 25039457 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 41, value 4412. -/
theorem cell0_meet : iter 41 2782162 = iter 41 25039457 := by
  decide +kernel
/-- Cell 1 at j = 2415: u = 1 + 2415*4 = 9661, B = 5564818, arrivals 132/132. -/
theorem cell1_arrivals :
    iter 132 5564818 = 1 ∧ iter 132 50083361 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5564818 ↔ P 50083361 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 126, value 20. -/
theorem cell1_meet : iter 126 5564818 = iter 126 50083361 := by
  decide +kernel
/-- Cell 2 at j = 2415: u = 7 + 2415*8 = 19327, B = 11132434, arrivals 122/141. -/
theorem cell2_arrivals :
    iter 122 11132434 = 1 ∧ iter 141 100191905 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11132434 ↔ P 100191905 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 11132434 ≠ iter k 100191905 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 2415: u = 11 + 2415*16 = 38651, B = 22263058, arrivals 134/142. -/
theorem cell3_arrivals :
    iter 134 22263058 = 1 ∧ iter 142 200367521 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 22263058 ↔ P 200367521 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 141, value 2. -/
theorem cell3_meet : iter 141 22263058 = iter 141 200367521 := by
  decide +kernel
/-- Cell 4 at j = 2415: u = 19 + 2415*32 = 77299, B = 44524306, arrivals 143/135. -/
theorem cell4_arrivals :
    iter 143 44524306 = 1 ∧ iter 135 400718753 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 44524306 ↔ P 400718753 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 142, value 2. -/
theorem cell4_meet : iter 142 44524306 = iter 142 400718753 := by
  decide +kernel
/-- Cell 5 at j = 2415: u = 3 + 2415*64 = 154563, B = 89028370, arrivals 163/136. -/
theorem cell5_arrivals :
    iter 163 89028370 = 1 ∧ iter 136 801255329 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 89028370 ↔ P 801255329 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 89028370 ≠ iter k 801255329 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 2415: u = 99 + 2415*128 = 309219, B = 178110226, arrivals 145/137. -/
theorem cell6_arrivals :
    iter 145 178110226 = 1 ∧ iter 137 1602992033 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 178110226 ↔ P 1602992033 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 144, value 2. -/
theorem cell6_meet : iter 144 178110226 = iter 144 1602992033 := by
  decide +kernel
/-- Cell 7 at j = 2415: u = 35 + 2415*256 = 618275, B = 356126482, arrivals 211/211. -/
theorem cell7_arrivals :
    iter 211 356126482 = 1 ∧ iter 211 3205138337 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 356126482 ↔ P 3205138337 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 18, value 80218937. -/
theorem cell7_meet : iter 18 356126482 = iter 18 3205138337 := by
  decide +kernel
/-- Cell 8 at j = 2415: u = 419 + 2415*512 = 1236899, B = 712453906, arrivals 101/101. -/
theorem cell8_arrivals :
    iter 101 712453906 = 1 ∧ iter 101 6412085153 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 712453906 ↔ P 6412085153 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 46, value 2859482. -/
theorem cell8_meet : iter 46 712453906 = iter 46 6412085153 := by
  decide +kernel
/-- Cell 9 at j = 2415: u = 675 + 2415*1024 = 2473635, B = 1424813842, arrivals 148/205. -/
theorem cell9_arrivals :
    iter 148 1424813842 = 1 ∧ iter 205 12823324577 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1424813842 ↔ P 12823324577 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 1424813842 ≠ iter k 12823324577 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 2415: u = 163 + 2415*2048 = 4946083, B = 2848943890, arrivals 84/214. -/
theorem cell10_arrivals :
    iter 84 2848943890 = 1 ∧ iter 214 25640495009 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2848943890 ↔ P 25640495009 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 213, value 2. -/
theorem cell10_meet : iter 213 2848943890 = iter 213 25640495009 := by
  decide +kernel
/-- Cell 11 at j = 2415: u = 1187 + 2415*4096 = 9893027, B = 5698383634, arrivals 142/150. -/
theorem cell11_arrivals :
    iter 142 5698383634 = 1 ∧ iter 150 51285452705 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5698383634 ↔ P 51285452705 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 149, value 2. -/
theorem cell11_meet : iter 149 5698383634 = iter 149 51285452705 := by
  decide +kernel
/-- Cell 12 at j = 2415: u = 7331 + 2415*8192 = 19791011, B = 11399622418, arrivals 189/189. -/
theorem cell12_arrivals :
    iter 189 11399622418 = 1 ∧ iter 189 102596601761 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11399622418 ↔ P 102596601761 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 161, value 1262. -/
theorem cell12_meet : iter 161 11399622418 = iter 161 102596601761 := by
  decide +kernel
/-- Cell 13 at j = 2415: u = 3235 + 2415*16384 = 39570595, B = 22792662802, arrivals 90/171. -/
theorem cell13_arrivals :
    iter 90 22792662802 = 1 ∧ iter 171 205133965217 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 22792662802 ↔ P 205133965217 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 22792662802 ≠ iter k 205133965217 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 2415: u = 11427 + 2415*32768 = 79146147, B = 45588180754, arrivals 145/218. -/
theorem cell14_arrivals :
    iter 145 45588180754 = 1 ∧ iter 218 410293626785 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 45588180754 ↔ P 410293626785 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 45588180754 ≠ iter k 410293626785 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 2415: u = 27811 + 2415*131072 = 316566691, B = 182342414098, arrivals 147/147. -/
theorem cell16_arrivals :
    iter 147 182342414098 = 1 ∧ iter 147 1641081726881 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 182342414098 ↔ P 1641081726881 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 42, value 1301054501. -/
theorem cell16_meet : iter 42 182342414098 = iter 42 1641081726881 := by
  decide +kernel
/-- Cell 17 at j = 2415: u = 224419 + 2415*262144 = 633302179, B = 364782055186, arrivals 156/110. -/
theorem cell17_arrivals :
    iter 156 364782055186 = 1 ∧ iter 110 3283038496673 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 364782055186 ↔ P 3283038496673 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 155, value 2. -/
theorem cell17_meet : iter 155 364782055186 = iter 155 3283038496673 := by
  decide +kernel
/-- Cell 18 at j = 2415: u = 93347 + 2415*524288 = 1266248867, B = 729359347474, arrivals 157/157. -/
theorem cell18_arrivals :
    iter 157 729359347474 = 1 ∧ iter 157 6564234127265 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 729359347474 ↔ P 6564234127265 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 126, value 1091. -/
theorem cell18_meet : iter 126 729359347474 = iter 126 6564234127265 := by
  decide +kernel
/-- Cell 28 at j = 2415: u = 409824419 + 2415*452984832 = 1094368193699, B = 630356079570706, arrivals 284/162. -/
theorem cell28_arrivals :
    iter 284 630356079570706 = 1 ∧ iter 162 5673204716136353 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 630356079570706 ↔ P 5673204716136353 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 283, value 2. -/
theorem cell28_meet : iter 283 630356079570706 = iter 283 5673204716136353 := by
  decide +kernel
/-- The 5 opposite-parity cells at j = 2415: [2, 5, 9, 13, 14]. -/
theorem never_meet_cells (k : Nat) :
    iter k 11132434 ≠ iter k 100191905 ∧
    iter k 89028370 ≠ iter k 801255329 ∧
    iter k 1424813842 ≠ iter k 12823324577 ∧
    iter k 22792662802 ≠ iter k 205133965217 ∧
    iter k 45588180754 ≠ iter k 410293626785 :=
  ⟨cell2_never_meet k, cell5_never_meet k, cell9_never_meet k, cell13_never_meet k, cell14_never_meet k⟩

end GuardedOutstandingJ2415
