set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3245.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3245, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3245 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3245.  For the 4 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3245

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










/-- Cell 0 at j = 3245: u = 0 + 3245*2 = 6490, B = 3738322, arrivals 90/76. -/
theorem cell0_arrivals :
    iter 90 3738322 = 1 ∧ iter 76 33644897 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3738322 ↔ P 33644897 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 89, value 2. -/
theorem cell0_meet : iter 89 3738322 = iter 89 33644897 := by
  decide +kernel
/-- Cell 1 at j = 3245: u = 1 + 3245*4 = 12981, B = 7477138, arrivals 69/107. -/
theorem cell1_arrivals :
    iter 69 7477138 = 1 ∧ iter 107 67294241 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7477138 ↔ P 67294241 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 106, value 2. -/
theorem cell1_meet : iter 106 7477138 = iter 106 67294241 := by
  decide +kernel
/-- Cell 2 at j = 3245: u = 7 + 3245*8 = 25967, B = 14957074, arrivals 154/154. -/
theorem cell2_arrivals :
    iter 154 14957074 = 1 ∧ iter 154 134613665 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14957074 ↔ P 134613665 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 71, value 2855. -/
theorem cell2_meet : iter 71 14957074 = iter 71 134613665 := by
  decide +kernel
/-- Cell 3 at j = 3245: u = 11 + 3245*16 = 51931, B = 29912338, arrivals 125/125. -/
theorem cell3_arrivals :
    iter 125 29912338 = 1 ∧ iter 125 269211041 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 29912338 ↔ P 269211041 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 74, value 6419. -/
theorem cell3_meet : iter 74 29912338 = iter 74 269211041 := by
  decide +kernel
/-- Cell 4 at j = 3245: u = 19 + 3245*32 = 103859, B = 59822866, arrivals 164/183. -/
theorem cell4_arrivals :
    iter 164 59822866 = 1 ∧ iter 183 538405793 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 59822866 ↔ P 538405793 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 59822866 ≠ iter k 538405793 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 3245: u = 3 + 3245*64 = 207683, B = 119625490, arrivals 157/157. -/
theorem cell5_arrivals :
    iter 157 119625490 = 1 ∧ iter 157 1076629409 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 119625490 ↔ P 1076629409 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 54, value 455744. -/
theorem cell5_meet : iter 54 119625490 = iter 54 1076629409 := by
  decide +kernel
/-- Cell 6 at j = 3245: u = 99 + 3245*128 = 415459, B = 239304466, arrivals 112/128. -/
theorem cell6_arrivals :
    iter 112 239304466 = 1 ∧ iter 128 2153740193 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 239304466 ↔ P 2153740193 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 127, value 2. -/
theorem cell6_meet : iter 127 239304466 = iter 127 2153740193 := by
  decide +kernel
/-- Cell 7 at j = 3245: u = 35 + 3245*256 = 830755, B = 478514962, arrivals 167/83. -/
theorem cell7_arrivals :
    iter 167 478514962 = 1 ∧ iter 83 4306634657 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 478514962 ↔ P 4306634657 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 166, value 2. -/
theorem cell7_meet : iter 166 478514962 = iter 166 4306634657 := by
  decide +kernel
/-- Cell 8 at j = 3245: u = 419 + 3245*512 = 1661859, B = 957230866, arrivals 168/130. -/
theorem cell8_arrivals :
    iter 168 957230866 = 1 ∧ iter 130 8615077793 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 957230866 ↔ P 8615077793 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 167, value 2. -/
theorem cell8_meet : iter 167 957230866 = iter 167 8615077793 := by
  decide +kernel
/-- Cell 9 at j = 3245: u = 675 + 3245*1024 = 3323555, B = 1914367762, arrivals 188/123. -/
theorem cell9_arrivals :
    iter 188 1914367762 = 1 ∧ iter 123 17229309857 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1914367762 ↔ P 17229309857 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 1914367762 ≠ iter k 17229309857 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 3245: u = 163 + 3245*2048 = 6645923, B = 3828051730, arrivals 100/105. -/
theorem cell10_arrivals :
    iter 100 3828051730 = 1 ∧ iter 105 34452465569 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3828051730 ↔ P 34452465569 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 3828051730 ≠ iter k 34452465569 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 3245: u = 1187 + 3245*4096 = 13292707, B = 7656599314, arrivals 171/171. -/
theorem cell11_arrivals :
    iter 171 7656599314 = 1 ∧ iter 171 68909393825 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7656599314 ↔ P 68909393825 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 104, value 65855. -/
theorem cell11_meet : iter 104 7656599314 = iter 104 68909393825 := by
  decide +kernel
/-- Cell 12 at j = 3245: u = 7331 + 3245*8192 = 26590371, B = 15316053778, arrivals 134/134. -/
theorem cell12_arrivals :
    iter 134 15316053778 = 1 ∧ iter 134 137844484001 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15316053778 ↔ P 137844484001 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 65, value 769268. -/
theorem cell12_meet : iter 65 15316053778 = iter 65 137844484001 := by
  decide +kernel
/-- Cell 13 at j = 3245: u = 3235 + 3245*16384 = 53169315, B = 30625525522, arrivals 119/203. -/
theorem cell13_arrivals :
    iter 119 30625525522 = 1 ∧ iter 203 275629729697 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 30625525522 ↔ P 275629729697 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 202, value 2. -/
theorem cell13_meet : iter 202 30625525522 = iter 202 275629729697 := by
  decide +kernel
/-- Cell 14 at j = 3245: u = 11427 + 3245*32768 = 106343587, B = 61253906194, arrivals 166/166. -/
theorem cell14_arrivals :
    iter 166 61253906194 = 1 ∧ iter 166 551285155745 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 61253906194 ↔ P 551285155745 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 58, value 4861712. -/
theorem cell14_meet : iter 58 61253906194 = iter 58 551285155745 := by
  decide +kernel
/-- Cell 16 at j = 3245: u = 27811 + 3245*131072 = 425356451, B = 245005315858, arrivals 122/130. -/
theorem cell16_arrivals :
    iter 122 245005315858 = 1 ∧ iter 130 2205047842721 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 245005315858 ↔ P 2205047842721 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 129, value 2. -/
theorem cell16_meet : iter 129 245005315858 = iter 129 2205047842721 := by
  decide +kernel
/-- Cell 17 at j = 3245: u = 224419 + 3245*262144 = 850881699, B = 490107858706, arrivals 139/207. -/
theorem cell17_arrivals :
    iter 139 490107858706 = 1 ∧ iter 207 4410970728353 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 490107858706 ↔ P 4410970728353 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 206, value 2. -/
theorem cell17_meet : iter 206 490107858706 = iter 206 4410970728353 := by
  decide +kernel
/-- Cell 18 at j = 3245: u = 93347 + 3245*524288 = 1701407907, B = 980010954514, arrivals 281/197. -/
theorem cell18_arrivals :
    iter 281 980010954514 = 1 ∧ iter 197 8820098590625 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 980010954514 ↔ P 8820098590625 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 280, value 2. -/
theorem cell18_meet : iter 280 980010954514 = iter 280 8820098590625 := by
  decide +kernel
/-- Cell 28 at j = 3245: u = 409824419 + 3245*452984832 = 1470345604259, B = 846919068053266, arrivals 202/197. -/
theorem cell28_arrivals :
    iter 202 846919068053266 = 1 ∧ iter 197 7622271612479393 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 846919068053266 ↔ P 7622271612479393 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 846919068053266 ≠ iter k 7622271612479393 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 4 opposite-parity cells at j = 3245: [4, 9, 10, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 59822866 ≠ iter k 538405793 ∧
    iter k 1914367762 ≠ iter k 17229309857 ∧
    iter k 3828051730 ≠ iter k 34452465569 ∧
    iter k 846919068053266 ≠ iter k 7622271612479393 :=
  ⟨cell4_never_meet k, cell9_never_meet k, cell10_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ3245
