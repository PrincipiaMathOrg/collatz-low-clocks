set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1097.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1097, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1097 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1097.  For the 5 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1097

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










/-- Cell 0 at j = 1097: u = 0 + 1097*2 = 2194, B = 1263826, arrivals 71/190. -/
theorem cell0_arrivals :
    iter 71 1263826 = 1 ∧ iter 190 11374433 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1263826 ↔ P 11374433 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 1263826 ≠ iter k 11374433 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 1097: u = 1 + 1097*4 = 4389, B = 2528146, arrivals 50/96. -/
theorem cell1_arrivals :
    iter 50 2528146 = 1 ∧ iter 96 22753313 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2528146 ↔ P 22753313 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 95, value 2. -/
theorem cell1_meet : iter 95 2528146 = iter 95 22753313 := by
  decide +kernel
/-- Cell 2 at j = 1097: u = 7 + 1097*8 = 8783, B = 5059090, arrivals 135/73. -/
theorem cell2_arrivals :
    iter 135 5059090 = 1 ∧ iter 73 45531809 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5059090 ↔ P 45531809 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 134, value 2. -/
theorem cell2_meet : iter 134 5059090 = iter 134 45531809 := by
  decide +kernel
/-- Cell 3 at j = 1097: u = 11 + 1097*16 = 17563, B = 10116370, arrivals 136/117. -/
theorem cell3_arrivals :
    iter 136 10116370 = 1 ∧ iter 117 91047329 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10116370 ↔ P 91047329 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 10116370 ≠ iter k 91047329 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 1097: u = 19 + 1097*32 = 35123, B = 20230930, arrivals 126/126. -/
theorem cell4_arrivals :
    iter 126 20230930 = 1 ∧ iter 126 182078369 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 20230930 ↔ P 182078369 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 31, value 3649799. -/
theorem cell4_meet : iter 31 20230930 = iter 31 182078369 := by
  decide +kernel
/-- Cell 5 at j = 1097: u = 3 + 1097*64 = 70211, B = 40441618, arrivals 108/108. -/
theorem cell5_arrivals :
    iter 108 40441618 = 1 ∧ iter 108 363974561 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 40441618 ↔ P 363974561 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 23, value 23058776. -/
theorem cell5_meet : iter 23 40441618 = iter 23 363974561 := by
  decide +kernel
/-- Cell 6 at j = 1097: u = 99 + 1097*128 = 140515, B = 80936722, arrivals 147/147. -/
theorem cell6_arrivals :
    iter 147 80936722 = 1 ∧ iter 147 728430497 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 80936722 ↔ P 728430497 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 20, value 13673495. -/
theorem cell6_meet : iter 20 80936722 = iter 20 728430497 := by
  decide +kernel
/-- Cell 7 at j = 1097: u = 35 + 1097*256 = 280867, B = 161779474, arrivals 78/78. -/
theorem cell7_arrivals :
    iter 78 161779474 = 1 ∧ iter 78 1456015265 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 161779474 ↔ P 1456015265 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 17, value 24294323. -/
theorem cell7_meet : iter 17 161779474 = iter 17 1456015265 := by
  decide +kernel
/-- Cell 8 at j = 1097: u = 419 + 1097*512 = 562083, B = 323759890, arrivals 114/114. -/
theorem cell8_arrivals :
    iter 114 323759890 = 1 ∧ iter 114 2913839009 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 323759890 ↔ P 2913839009 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 20, value 18232058. -/
theorem cell8_meet : iter 20 323759890 = iter 20 2913839009 := by
  decide +kernel
/-- Cell 9 at j = 1097: u = 675 + 1097*1024 = 1124003, B = 647425810, arrivals 142/142. -/
theorem cell9_arrivals :
    iter 142 647425810 = 1 ∧ iter 142 5826832289 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 647425810 ↔ P 5826832289 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 21, value 18229412. -/
theorem cell9_meet : iter 21 647425810 = iter 21 5826832289 := by
  decide +kernel
/-- Cell 10 at j = 1097: u = 163 + 1097*2048 = 2246819, B = 1294167826, arrivals 162/116. -/
theorem cell10_arrivals :
    iter 162 1294167826 = 1 ∧ iter 116 11647510433 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1294167826 ↔ P 11647510433 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 161, value 2. -/
theorem cell10_meet : iter 161 1294167826 = iter 161 11647510433 := by
  decide +kernel
/-- Cell 11 at j = 1097: u = 1187 + 1097*4096 = 4494499, B = 2588831506, arrivals 82/171. -/
theorem cell11_arrivals :
    iter 82 2588831506 = 1 ∧ iter 171 23299483553 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2588831506 ↔ P 23299483553 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 2588831506 ≠ iter k 23299483553 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 1097: u = 7331 + 1097*8192 = 8993955, B = 5180518162, arrivals 145/199. -/
theorem cell12_arrivals :
    iter 145 5180518162 = 1 ∧ iter 199 46624663457 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5180518162 ↔ P 46624663457 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 198, value 2. -/
theorem cell12_meet : iter 198 5180518162 = iter 198 46624663457 := by
  decide +kernel
/-- Cell 13 at j = 1097: u = 3235 + 1097*16384 = 17976483, B = 10354454290, arrivals 165/257. -/
theorem cell13_arrivals :
    iter 165 10354454290 = 1 ∧ iter 257 93190088609 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10354454290 ↔ P 93190088609 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 256, value 2. -/
theorem cell13_meet : iter 256 10354454290 = iter 256 93190088609 := by
  decide +kernel
/-- Cell 14 at j = 1097: u = 11427 + 1097*32768 = 35957923, B = 20711763730, arrivals 193/158. -/
theorem cell14_arrivals :
    iter 193 20711763730 = 1 ∧ iter 158 186405873569 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 20711763730 ↔ P 186405873569 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 20711763730 ≠ iter k 186405873569 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 1097: u = 27811 + 1097*131072 = 143813795, B = 82836746002, arrivals 119/119. -/
theorem cell16_arrivals :
    iter 119 82836746002 = 1 ∧ iter 119 745530714017 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 82836746002 ↔ P 745530714017 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 42, value 2432342. -/
theorem cell16_meet : iter 42 82836746002 = iter 42 745530714017 := by
  decide +kernel
/-- Cell 17 at j = 1097: u = 224419 + 1097*262144 = 287796387, B = 165770718994, arrivals 158/123. -/
theorem cell17_arrivals :
    iter 158 165770718994 = 1 ∧ iter 123 1491936470945 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 165770718994 ↔ P 1491936470945 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 165770718994 ≠ iter k 1491936470945 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 1097: u = 93347 + 1097*524288 = 575237283, B = 331336675090, arrivals 173/121. -/
theorem cell18_arrivals :
    iter 173 331336675090 = 1 ∧ iter 121 2982030075809 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 331336675090 ↔ P 2982030075809 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 172, value 2. -/
theorem cell18_meet : iter 172 331336675090 = iter 172 2982030075809 := by
  decide +kernel
/-- Cell 28 at j = 1097: u = 409824419 + 1097*452984832 = 497334185123, B = 286464490630930, arrivals 210/164. -/
theorem cell28_arrivals :
    iter 210 286464490630930 = 1 ∧ iter 164 2578180415678369 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 286464490630930 ↔ P 2578180415678369 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 209, value 2. -/
theorem cell28_meet : iter 209 286464490630930 = iter 209 2578180415678369 := by
  decide +kernel
/-- The 5 opposite-parity cells at j = 1097: [0, 3, 11, 14, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 1263826 ≠ iter k 11374433 ∧
    iter k 10116370 ≠ iter k 91047329 ∧
    iter k 2588831506 ≠ iter k 23299483553 ∧
    iter k 20711763730 ≠ iter k 186405873569 ∧
    iter k 165770718994 ≠ iter k 1491936470945 :=
  ⟨cell0_never_meet k, cell3_never_meet k, cell11_never_meet k, cell14_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ1097
