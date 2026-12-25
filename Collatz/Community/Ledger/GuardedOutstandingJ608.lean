set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 608.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 608, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 608 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 608.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ608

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










/-- Cell 0 at j = 608: u = 0 + 608*2 = 1216, B = 700498, arrivals 72/175. -/
theorem cell0_arrivals :
    iter 72 700498 = 1 ∧ iter 175 6304481 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 700498 ↔ P 6304481 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 700498 ≠ iter k 6304481 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 608: u = 1 + 608*4 = 2433, B = 1401490, arrivals 111/73. -/
theorem cell1_arrivals :
    iter 111 1401490 = 1 ∧ iter 73 12613409 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1401490 ↔ P 12613409 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 110, value 2. -/
theorem cell1_meet : iter 110 1401490 = iter 110 12613409 := by
  decide +kernel
/-- Cell 2 at j = 608: u = 7 + 608*8 = 4871, B = 2805778, arrivals 88/169. -/
theorem cell2_arrivals :
    iter 88 2805778 = 1 ∧ iter 169 25252001 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2805778 ↔ P 25252001 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 2805778 ≠ iter k 25252001 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 608: u = 11 + 608*16 = 9739, B = 5609746, arrivals 89/140. -/
theorem cell3_arrivals :
    iter 89 5609746 = 1 ∧ iter 140 50487713 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5609746 ↔ P 50487713 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 5609746 ≠ iter k 50487713 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 608: u = 19 + 608*32 = 19475, B = 11217682, arrivals 160/160. -/
theorem cell4_arrivals :
    iter 160 11217682 = 1 ∧ iter 160 100959137 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11217682 ↔ P 100959137 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 29, value 899444. -/
theorem cell4_meet : iter 29 11217682 = iter 29 100959137 := by
  decide +kernel
/-- Cell 5 at j = 608: u = 3 + 608*64 = 38915, B = 22415122, arrivals 91/91. -/
theorem cell5_arrivals :
    iter 91 22415122 = 1 ∧ iter 91 201736097 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 22415122 ↔ P 201736097 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 20, value 3786824. -/
theorem cell5_meet : iter 20 22415122 = iter 20 201736097 := by
  decide +kernel
/-- Cell 6 at j = 608: u = 99 + 608*128 = 77923, B = 44883730, arrivals 92/78. -/
theorem cell6_arrivals :
    iter 92 44883730 = 1 ∧ iter 78 403953569 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 44883730 ↔ P 403953569 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 91, value 2. -/
theorem cell6_meet : iter 91 44883730 = iter 91 403953569 := by
  decide +kernel
/-- Cell 7 at j = 608: u = 35 + 608*256 = 155683, B = 89673490, arrivals 125/125. -/
theorem cell7_arrivals :
    iter 125 89673490 = 1 ∧ iter 125 807061409 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 89673490 ↔ P 807061409 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 8977475. -/
theorem cell7_meet : iter 16 89673490 = iter 16 807061409 := by
  decide +kernel
/-- Cell 8 at j = 608: u = 419 + 608*512 = 311715, B = 179547922, arrivals 118/118. -/
theorem cell8_arrivals :
    iter 118 179547922 = 1 ∧ iter 118 1615931297 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 179547922 ↔ P 1615931297 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 18, value 13481300. -/
theorem cell8_meet : iter 18 179547922 = iter 18 1615931297 := by
  decide +kernel
/-- Cell 9 at j = 608: u = 675 + 608*1024 = 623267, B = 359001874, arrivals 100/127. -/
theorem cell9_arrivals :
    iter 100 359001874 = 1 ∧ iter 127 3231016865 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 359001874 ↔ P 3231016865 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 359001874 ≠ iter k 3231016865 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 608: u = 163 + 608*2048 = 1245347, B = 717319954, arrivals 74/96. -/
theorem cell10_arrivals :
    iter 74 717319954 = 1 ∧ iter 96 6455879585 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 717319954 ↔ P 6455879585 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 95, value 2. -/
theorem cell10_meet : iter 95 717319954 = iter 95 6455879585 := by
  decide +kernel
/-- Cell 11 at j = 608: u = 1187 + 608*4096 = 2491555, B = 1435135762, arrivals 97/97. -/
theorem cell11_arrivals :
    iter 97 1435135762 = 1 ∧ iter 97 12916221857 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1435135762 ↔ P 12916221857 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 56, value 151877. -/
theorem cell11_meet : iter 56 1435135762 = iter 56 12916221857 := by
  decide +kernel
/-- Cell 12 at j = 608: u = 7331 + 608*8192 = 4988067, B = 2873126674, arrivals 182/130. -/
theorem cell12_arrivals :
    iter 182 2873126674 = 1 ∧ iter 130 25858140065 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2873126674 ↔ P 25858140065 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 181, value 2. -/
theorem cell12_meet : iter 181 2873126674 = iter 181 25858140065 := by
  decide +kernel
/-- Cell 13 at j = 608: u = 3235 + 608*16384 = 9964707, B = 5739671314, arrivals 161/99. -/
theorem cell13_arrivals :
    iter 161 5739671314 = 1 ∧ iter 99 51657041825 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5739671314 ↔ P 51657041825 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 160, value 2. -/
theorem cell13_meet : iter 160 5739671314 = iter 160 51657041825 := by
  decide +kernel
/-- Cell 14 at j = 608: u = 11427 + 608*32768 = 19934371, B = 11482197778, arrivals 227/116. -/
theorem cell14_arrivals :
    iter 227 11482197778 = 1 ∧ iter 116 103339780001 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11482197778 ↔ P 103339780001 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 11482197778 ≠ iter k 103339780001 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 608: u = 27811 + 608*131072 = 79719587, B = 45918482194, arrivals 102/102. -/
theorem cell16_arrivals :
    iter 102 45918482194 = 1 ∧ iter 102 413266339745 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 45918482194 ↔ P 413266339745 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 57, value 2429696. -/
theorem cell16_meet : iter 57 45918482194 = iter 57 413266339745 := by
  decide +kernel
/-- Cell 17 at j = 608: u = 224419 + 608*262144 = 159607971, B = 91934191378, arrivals 81/146. -/
theorem cell17_arrivals :
    iter 81 91934191378 = 1 ∧ iter 146 827407722401 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 91934191378 ↔ P 827407722401 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 91934191378 ≠ iter k 827407722401 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 608: u = 93347 + 608*524288 = 318860451, B = 183663619858, arrivals 128/174. -/
theorem cell18_arrivals :
    iter 128 183663619858 = 1 ∧ iter 174 1652972578721 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 183663619858 ↔ P 1652972578721 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 173, value 2. -/
theorem cell18_meet : iter 173 183663619858 = iter 173 1652972578721 := by
  decide +kernel
/-- Cell 28 at j = 608: u = 409824419 + 608*452984832 = 275824602275, B = 158874970910482, arrivals 179/179. -/
theorem cell28_arrivals :
    iter 179 158874970910482 = 1 ∧ iter 179 1429874738194337 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 158874970910482 ↔ P 1429874738194337 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 44, value 31489137785. -/
theorem cell28_meet : iter 44 158874970910482 = iter 44 1429874738194337 := by
  decide +kernel
/-- The 6 opposite-parity cells at j = 608: [0, 2, 3, 9, 14, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 700498 ≠ iter k 6304481 ∧
    iter k 2805778 ≠ iter k 25252001 ∧
    iter k 5609746 ≠ iter k 50487713 ∧
    iter k 359001874 ≠ iter k 3231016865 ∧
    iter k 11482197778 ≠ iter k 103339780001 ∧
    iter k 91934191378 ≠ iter k 827407722401 :=
  ⟨cell0_never_meet k, cell2_never_meet k, cell3_never_meet k, cell9_never_meet k, cell14_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ608
