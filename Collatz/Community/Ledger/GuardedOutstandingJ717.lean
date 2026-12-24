set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 717.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 717, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 717 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 717.  For the 10 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ717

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










/-- Cell 0 at j = 717: u = 0 + 717*2 = 1434, B = 826066, arrivals 123/134. -/
theorem cell0_arrivals :
    iter 123 826066 = 1 ∧ iter 134 7434593 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 826066 ↔ P 7434593 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 826066 ≠ iter k 7434593 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 717: u = 1 + 717*4 = 2869, B = 1652626, arrivals 59/97. -/
theorem cell1_arrivals :
    iter 59 1652626 = 1 ∧ iter 97 14873633 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1652626 ↔ P 14873633 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 96, value 2. -/
theorem cell1_meet : iter 96 1652626 = iter 96 14873633 := by
  decide +kernel
/-- Cell 2 at j = 717: u = 7 + 717*8 = 5743, B = 3308050, arrivals 60/98. -/
theorem cell2_arrivals :
    iter 60 3308050 = 1 ∧ iter 98 29772449 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3308050 ↔ P 29772449 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 97, value 2. -/
theorem cell2_meet : iter 97 3308050 = iter 97 29772449 := by
  decide +kernel
/-- Cell 3 at j = 717: u = 11 + 717*16 = 11483, B = 6614290, arrivals 102/102. -/
theorem cell3_arrivals :
    iter 102 6614290 = 1 ∧ iter 102 59528609 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6614290 ↔ P 59528609 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 56, value 170093. -/
theorem cell3_meet : iter 56 6614290 = iter 56 59528609 := by
  decide +kernel
/-- Cell 4 at j = 717: u = 19 + 717*32 = 22963, B = 13226770, arrivals 81/100. -/
theorem cell4_arrivals :
    iter 81 13226770 = 1 ∧ iter 100 119040929 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13226770 ↔ P 119040929 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 13226770 ≠ iter k 119040929 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 717: u = 3 + 717*64 = 45891, B = 26433298, arrivals 147/128. -/
theorem cell5_arrivals :
    iter 147 26433298 = 1 ∧ iter 128 237899681 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 26433298 ↔ P 237899681 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 26433298 ≠ iter k 237899681 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 717: u = 99 + 717*128 = 91875, B = 52920082, arrivals 178/167. -/
theorem cell6_arrivals :
    iter 178 52920082 = 1 ∧ iter 167 476280737 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 52920082 ↔ P 476280737 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 52920082 ≠ iter k 476280737 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 717: u = 35 + 717*256 = 183587, B = 105746194, arrivals 141/141. -/
theorem cell7_arrivals :
    iter 141 105746194 = 1 ∧ iter 141 951715745 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 105746194 ↔ P 951715745 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 50, value 983. -/
theorem cell7_meet : iter 50 105746194 = iter 50 951715745 := by
  decide +kernel
/-- Cell 8 at j = 717: u = 419 + 717*512 = 367523, B = 211693330, arrivals 123/104. -/
theorem cell8_arrivals :
    iter 123 211693330 = 1 ∧ iter 104 1905239969 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 211693330 ↔ P 1905239969 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 211693330 ≠ iter k 1905239969 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 717: u = 675 + 717*1024 = 734883, B = 423292690, arrivals 124/189. -/
theorem cell9_arrivals :
    iter 124 423292690 = 1 ∧ iter 189 3809634209 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 423292690 ↔ P 3809634209 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 423292690 ≠ iter k 3809634209 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 717: u = 163 + 717*2048 = 1468579, B = 845901586, arrivals 117/136. -/
theorem cell10_arrivals :
    iter 117 845901586 = 1 ∧ iter 136 7613114273 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 845901586 ↔ P 7613114273 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 845901586 ≠ iter k 7613114273 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 717: u = 1187 + 717*4096 = 2938019, B = 1692299026, arrivals 210/107. -/
theorem cell11_arrivals :
    iter 210 1692299026 = 1 ∧ iter 107 15230691233 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1692299026 ↔ P 15230691233 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 1692299026 ≠ iter k 15230691233 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 717: u = 7331 + 717*8192 = 5880995, B = 3387453202, arrivals 165/138. -/
theorem cell12_arrivals :
    iter 165 3387453202 = 1 ∧ iter 138 30487078817 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3387453202 ↔ P 30487078817 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 3387453202 ≠ iter k 30487078817 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 717: u = 3235 + 717*16384 = 11750563, B = 6768324370, arrivals 109/109. -/
theorem cell13_arrivals :
    iter 109 6768324370 = 1 ∧ iter 109 60914919329 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6768324370 ↔ P 60914919329 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 35, value 8479523. -/
theorem cell13_meet : iter 35 6768324370 = iter 35 60914919329 := by
  decide +kernel
/-- Cell 14 at j = 717: u = 11427 + 717*32768 = 23506083, B = 13539503890, arrivals 110/110. -/
theorem cell14_arrivals :
    iter 110 13539503890 = 1 ∧ iter 110 121855535009 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13539503890 ↔ P 121855535009 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 35, value 152663597. -/
theorem cell14_meet : iter 35 13539503890 = iter 35 121855535009 := by
  decide +kernel
/-- Cell 16 at j = 717: u = 27811 + 717*131072 = 94006435, B = 54147706642, arrivals 150/112. -/
theorem cell16_arrivals :
    iter 150 54147706642 = 1 ∧ iter 112 487329359777 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 54147706642 ↔ P 487329359777 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 149, value 2. -/
theorem cell16_meet : iter 149 54147706642 = iter 149 487329359777 := by
  decide +kernel
/-- Cell 17 at j = 717: u = 224419 + 717*262144 = 188181667, B = 108392640274, arrivals 124/140. -/
theorem cell17_arrivals :
    iter 124 108392640274 = 1 ∧ iter 140 975533762465 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 108392640274 ↔ P 975533762465 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 139, value 2. -/
theorem cell17_meet : iter 139 108392640274 = iter 139 975533762465 := by
  decide +kernel
/-- Cell 18 at j = 717: u = 93347 + 717*524288 = 376007843, B = 216580517650, arrivals 141/141. -/
theorem cell18_arrivals :
    iter 141 216580517650 = 1 ∧ iter 141 1949224658849 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 216580517650 ↔ P 1949224658849 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 84, value 45380. -/
theorem cell18_meet : iter 84 216580517650 = iter 84 1949224658849 := by
  decide +kernel
/-- Cell 28 at j = 717: u = 409824419 + 717*452984832 = 325199948963, B = 187315170602770, arrivals 119/184. -/
theorem cell28_arrivals :
    iter 119 187315170602770 = 1 ∧ iter 184 1685836535424929 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 187315170602770 ↔ P 1685836535424929 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 187315170602770 ≠ iter k 1685836535424929 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 10 opposite-parity cells at j = 717: [0, 4, 5, 6, 8, 9, 10, 11, 12, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 826066 ≠ iter k 7434593 ∧
    iter k 13226770 ≠ iter k 119040929 ∧
    iter k 26433298 ≠ iter k 237899681 ∧
    iter k 52920082 ≠ iter k 476280737 ∧
    iter k 211693330 ≠ iter k 1905239969 ∧
    iter k 423292690 ≠ iter k 3809634209 ∧
    iter k 845901586 ≠ iter k 7613114273 ∧
    iter k 1692299026 ≠ iter k 15230691233 ∧
    iter k 3387453202 ≠ iter k 30487078817 ∧
    iter k 187315170602770 ≠ iter k 1685836535424929 :=
  ⟨cell0_never_meet k, cell4_never_meet k, cell5_never_meet k, cell6_never_meet k, cell8_never_meet k, cell9_never_meet k, cell10_never_meet k, cell11_never_meet k, cell12_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ717
