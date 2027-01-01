set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 903.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 903, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 903 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 903.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ903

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










/-- Cell 0 at j = 903: u = 0 + 903*2 = 1806, B = 1040338, arrivals 90/55. -/
theorem cell0_arrivals :
    iter 90 1040338 = 1 ∧ iter 55 9363041 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1040338 ↔ P 9363041 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 1040338 ≠ iter k 9363041 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 903: u = 1 + 903*4 = 3613, B = 2081170, arrivals 56/105. -/
theorem cell1_arrivals :
    iter 56 2081170 = 1 ∧ iter 105 18730529 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2081170 ↔ P 18730529 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 2081170 ≠ iter k 18730529 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 903: u = 7 + 903*8 = 7231, B = 4165138, arrivals 130/73. -/
theorem cell2_arrivals :
    iter 130 4165138 = 1 ∧ iter 73 37486241 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4165138 ↔ P 37486241 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 4165138 ≠ iter k 37486241 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 903: u = 11 + 903*16 = 14459, B = 8328466, arrivals 150/123. -/
theorem cell3_arrivals :
    iter 150 8328466 = 1 ∧ iter 123 74956193 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8328466 ↔ P 74956193 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 8328466 ≠ iter k 74956193 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 903: u = 19 + 903*32 = 28915, B = 16655122, arrivals 94/140. -/
theorem cell4_arrivals :
    iter 94 16655122 = 1 ∧ iter 140 149896097 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16655122 ↔ P 149896097 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 139, value 2. -/
theorem cell4_meet : iter 139 16655122 = iter 139 149896097 := by
  decide +kernel
/-- Cell 5 at j = 903: u = 3 + 903*64 = 57795, B = 33290002, arrivals 141/141. -/
theorem cell5_arrivals :
    iter 141 33290002 = 1 ∧ iter 141 299610017 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 33290002 ↔ P 299610017 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 79, value 54236. -/
theorem cell5_meet : iter 79 33290002 = iter 79 299610017 := by
  decide +kernel
/-- Cell 6 at j = 903: u = 99 + 903*128 = 115683, B = 66633490, arrivals 126/126. -/
theorem cell6_arrivals :
    iter 126 66633490 = 1 ∧ iter 126 599701409 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 66633490 ↔ P 599701409 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 46, value 89147. -/
theorem cell6_meet : iter 46 66633490 = iter 46 599701409 := by
  decide +kernel
/-- Cell 7 at j = 903: u = 35 + 903*256 = 231203, B = 133173010, arrivals 200/143. -/
theorem cell7_arrivals :
    iter 200 133173010 = 1 ∧ iter 143 1198557089 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 133173010 ↔ P 1198557089 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 133173010 ≠ iter k 1198557089 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 903: u = 419 + 903*512 = 462755, B = 266546962, arrivals 136/201. -/
theorem cell8_arrivals :
    iter 136 266546962 = 1 ∧ iter 201 2398922657 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 266546962 ↔ P 2398922657 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 266546962 ≠ iter k 2398922657 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 903: u = 675 + 903*1024 = 925347, B = 532999954, arrivals 137/175. -/
theorem cell9_arrivals :
    iter 137 532999954 = 1 ∧ iter 175 4796999585 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 532999954 ↔ P 4796999585 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 174, value 2. -/
theorem cell9_meet : iter 174 532999954 = iter 174 4796999585 := by
  decide +kernel
/-- Cell 10 at j = 903: u = 163 + 903*2048 = 1849507, B = 1065316114, arrivals 203/203. -/
theorem cell10_arrivals :
    iter 203 1065316114 = 1 ∧ iter 203 9587845025 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1065316114 ↔ P 9587845025 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 50, value 29693. -/
theorem cell10_meet : iter 50 1065316114 = iter 50 9587845025 := by
  decide +kernel
/-- Cell 11 at j = 903: u = 1187 + 903*4096 = 3699875, B = 2131128082, arrivals 166/242. -/
theorem cell11_arrivals :
    iter 166 2131128082 = 1 ∧ iter 242 19180152737 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2131128082 ↔ P 19180152737 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 241, value 2. -/
theorem cell11_meet : iter 241 2131128082 = iter 241 19180152737 := by
  decide +kernel
/-- Cell 12 at j = 903: u = 7331 + 903*8192 = 7404707, B = 4265111314, arrivals 102/232. -/
theorem cell12_arrivals :
    iter 102 4265111314 = 1 ∧ iter 232 38386001825 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4265111314 ↔ P 38386001825 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 231, value 2. -/
theorem cell12_meet : iter 231 4265111314 = iter 231 38386001825 := by
  decide +kernel
/-- Cell 13 at j = 903: u = 3235 + 903*16384 = 14797987, B = 8523640594, arrivals 217/149. -/
theorem cell13_arrivals :
    iter 217 8523640594 = 1 ∧ iter 149 76712765345 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8523640594 ↔ P 76712765345 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 216, value 2. -/
theorem cell13_meet : iter 216 8523640594 = iter 216 76712765345 := by
  decide +kernel
/-- Cell 14 at j = 903: u = 11427 + 903*32768 = 29600931, B = 17050136338, arrivals 104/245. -/
theorem cell14_arrivals :
    iter 104 17050136338 = 1 ∧ iter 245 153451227041 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17050136338 ↔ P 153451227041 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 17050136338 ≠ iter k 153451227041 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 903: u = 27811 + 903*131072 = 118385827, B = 68190236434, arrivals 171/171. -/
theorem cell16_arrivals :
    iter 171 68190236434 = 1 ∧ iter 171 613712127905 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 68190236434 ↔ P 613712127905 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 31, value 151876262. -/
theorem cell16_meet : iter 31 68190236434 = iter 31 613712127905 := by
  decide +kernel
/-- Cell 17 at j = 903: u = 224419 + 903*262144 = 236940451, B = 136477699858, arrivals 107/145. -/
theorem cell17_arrivals :
    iter 107 136477699858 = 1 ∧ iter 145 1228299298721 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 136477699858 ↔ P 1228299298721 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 144, value 2. -/
theorem cell17_meet : iter 144 136477699858 = iter 144 1228299298721 := by
  decide +kernel
/-- Cell 18 at j = 903: u = 93347 + 903*524288 = 473525411, B = 272750636818, arrivals 138/203. -/
theorem cell18_arrivals :
    iter 138 272750636818 = 1 ∧ iter 203 2454755731361 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 272750636818 ↔ P 2454755731361 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 272750636818 ≠ iter k 2454755731361 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 903: u = 409824419 + 903*452984832 = 409455127715, B = 235846153563922, arrivals 189/243. -/
theorem cell28_arrivals :
    iter 189 235846153563922 = 1 ∧ iter 243 2122615382075297 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 235846153563922 ↔ P 2122615382075297 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 242, value 2. -/
theorem cell28_meet : iter 242 235846153563922 = iter 242 2122615382075297 := by
  decide +kernel
/-- The 8 opposite-parity cells at j = 903: [0, 1, 2, 3, 7, 8, 14, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 1040338 ≠ iter k 9363041 ∧
    iter k 2081170 ≠ iter k 18730529 ∧
    iter k 4165138 ≠ iter k 37486241 ∧
    iter k 8328466 ≠ iter k 74956193 ∧
    iter k 133173010 ≠ iter k 1198557089 ∧
    iter k 266546962 ≠ iter k 2398922657 ∧
    iter k 17050136338 ≠ iter k 153451227041 ∧
    iter k 272750636818 ≠ iter k 2454755731361 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell2_never_meet k, cell3_never_meet k, cell7_never_meet k, cell8_never_meet k, cell14_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ903
