set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 200.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 200, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 200 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 200.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ200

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










/-- Cell 0 at j = 200: u = 0 + 200*2 = 400, B = 230482, arrivals 91/129. -/
theorem cell0_arrivals :
    iter 91 230482 = 1 ∧ iter 129 2074337 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 230482 ↔ P 2074337 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 128, value 2. -/
theorem cell0_meet : iter 128 230482 = iter 128 2074337 := by
  decide +kernel
/-- Cell 1 at j = 200: u = 1 + 200*4 = 801, B = 461458, arrivals 111/111. -/
theorem cell1_arrivals :
    iter 111 461458 = 1 ∧ iter 111 4153121 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 461458 ↔ P 4153121 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 21, value 38981. -/
theorem cell1_meet : iter 21 461458 = iter 21 4153121 := by
  decide +kernel
/-- Cell 2 at j = 200: u = 7 + 200*8 = 1607, B = 925714, arrivals 123/93. -/
theorem cell2_arrivals :
    iter 123 925714 = 1 ∧ iter 93 8331425 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 925714 ↔ P 8331425 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 122, value 2. -/
theorem cell2_meet : iter 122 925714 = iter 122 8331425 := by
  decide +kernel
/-- Cell 3 at j = 200: u = 11 + 200*16 = 3211, B = 1849618, arrivals 197/140. -/
theorem cell3_arrivals :
    iter 197 1849618 = 1 ∧ iter 140 16646561 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1849618 ↔ P 16646561 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 1849618 ≠ iter k 16646561 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 200: u = 19 + 200*32 = 6419, B = 3697426, arrivals 125/125. -/
theorem cell4_arrivals :
    iter 125 3697426 = 1 ∧ iter 125 33276833 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3697426 ↔ P 33276833 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 30, value 148232. -/
theorem cell4_meet : iter 30 3697426 = iter 30 33276833 := by
  decide +kernel
/-- Cell 5 at j = 200: u = 3 + 200*64 = 12803, B = 7374610, arrivals 96/134. -/
theorem cell5_arrivals :
    iter 96 7374610 = 1 ∧ iter 134 66371489 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7374610 ↔ P 66371489 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 133, value 2. -/
theorem cell5_meet : iter 133 7374610 = iter 133 66371489 := by
  decide +kernel
/-- Cell 6 at j = 200: u = 99 + 200*128 = 25699, B = 14802706, arrivals 62/78. -/
theorem cell6_arrivals :
    iter 62 14802706 = 1 ∧ iter 78 133224353 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14802706 ↔ P 133224353 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 77, value 2. -/
theorem cell6_meet : iter 77 14802706 = iter 77 133224353 := by
  decide +kernel
/-- Cell 7 at j = 200: u = 35 + 200*256 = 51235, B = 29511442, arrivals 136/136. -/
theorem cell7_arrivals :
    iter 136 29511442 = 1 ∧ iter 136 265602977 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 29511442 ↔ P 265602977 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 2954477. -/
theorem cell7_meet : iter 16 29511442 = iter 16 265602977 := by
  decide +kernel
/-- Cell 8 at j = 200: u = 419 + 200*512 = 102819, B = 59223826, arrivals 248/248. -/
theorem cell8_arrivals :
    iter 248 59223826 = 1 ∧ iter 248 533014433 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 59223826 ↔ P 533014433 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 18, value 4446803. -/
theorem cell8_meet : iter 18 59223826 = iter 18 533014433 := by
  decide +kernel
/-- Cell 9 at j = 200: u = 675 + 200*1024 = 205475, B = 118353682, arrivals 111/100. -/
theorem cell9_arrivals :
    iter 111 118353682 = 1 ∧ iter 100 1065183137 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 118353682 ↔ P 1065183137 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 118353682 ≠ iter k 1065183137 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 200: u = 163 + 200*2048 = 409763, B = 236023570, arrivals 139/115. -/
theorem cell10_arrivals :
    iter 139 236023570 = 1 ∧ iter 115 2124212129 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 236023570 ↔ P 2124212129 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 138, value 2. -/
theorem cell10_meet : iter 138 236023570 = iter 138 2124212129 := by
  decide +kernel
/-- Cell 11 at j = 200: u = 1187 + 200*4096 = 820387, B = 472542994, arrivals 67/116. -/
theorem cell11_arrivals :
    iter 67 472542994 = 1 ∧ iter 116 4252886945 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 472542994 ↔ P 4252886945 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 472542994 ≠ iter k 4252886945 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 200: u = 7331 + 200*8192 = 1645731, B = 947941138, arrivals 84/103. -/
theorem cell12_arrivals :
    iter 84 947941138 = 1 ∧ iter 103 8531470241 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 947941138 ↔ P 8531470241 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 947941138 ≠ iter k 8531470241 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 200: u = 3235 + 200*16384 = 3280035, B = 1889300242, arrivals 153/118. -/
theorem cell13_arrivals :
    iter 153 1889300242 = 1 ∧ iter 118 17003702177 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1889300242 ↔ P 17003702177 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 1889300242 ≠ iter k 17003702177 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 200: u = 11427 + 200*32768 = 6565027, B = 3781455634, arrivals 162/135. -/
theorem cell14_arrivals :
    iter 162 3781455634 = 1 ∧ iter 135 34033100705 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3781455634 ↔ P 34033100705 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 3781455634 ≠ iter k 34033100705 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 200: u = 27811 + 200*131072 = 26242211, B = 15115513618, arrivals 145/183. -/
theorem cell16_arrivals :
    iter 145 15115513618 = 1 ∧ iter 183 136039622561 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15115513618 ↔ P 136039622561 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 182, value 2. -/
theorem cell16_meet : iter 182 15115513618 = iter 182 136039622561 := by
  decide +kernel
/-- Cell 17 at j = 200: u = 224419 + 200*262144 = 52653219, B = 30328254226, arrivals 138/138. -/
theorem cell17_arrivals :
    iter 138 30328254226 = 1 ∧ iter 138 272954288033 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 30328254226 ↔ P 272954288033 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 63, value 2031032. -/
theorem cell17_meet : iter 63 30328254226 = iter 63 272954288033 := by
  decide +kernel
/-- Cell 18 at j = 200: u = 93347 + 200*524288 = 104950947, B = 60451745554, arrivals 155/155. -/
theorem cell18_arrivals :
    iter 155 60451745554 = 1 ∧ iter 155 544065709985 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 60451745554 ↔ P 544065709985 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 44, value 11981582. -/
theorem cell18_meet : iter 44 60451745554 = iter 44 544065709985 := by
  decide +kernel
/-- Cell 28 at j = 200: u = 409824419 + 200*452984832 = 91006790819, B = 52419911511826, arrivals 128/128. -/
theorem cell28_arrivals :
    iter 128 52419911511826 = 1 ∧ iter 128 471779203606433 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 52419911511826 ↔ P 471779203606433 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 37, value 16418236961. -/
theorem cell28_meet : iter 37 52419911511826 = iter 37 471779203606433 := by
  decide +kernel
/-- The 6 opposite-parity cells at j = 200: [3, 9, 11, 12, 13, 14]. -/
theorem never_meet_cells (k : Nat) :
    iter k 1849618 ≠ iter k 16646561 ∧
    iter k 118353682 ≠ iter k 1065183137 ∧
    iter k 472542994 ≠ iter k 4252886945 ∧
    iter k 947941138 ≠ iter k 8531470241 ∧
    iter k 1889300242 ≠ iter k 17003702177 ∧
    iter k 3781455634 ≠ iter k 34033100705 :=
  ⟨cell3_never_meet k, cell9_never_meet k, cell11_never_meet k, cell12_never_meet k, cell13_never_meet k, cell14_never_meet k⟩

end GuardedOutstandingJ200
