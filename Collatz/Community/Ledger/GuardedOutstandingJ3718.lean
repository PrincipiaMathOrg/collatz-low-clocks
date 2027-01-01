set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3718.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3718, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3718 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3718.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3718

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










/-- Cell 0 at j = 3718: u = 0 + 3718*2 = 7436, B = 4283218, arrivals 111/68. -/
theorem cell0_arrivals :
    iter 111 4283218 = 1 ∧ iter 68 38548961 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4283218 ↔ P 38548961 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 4283218 ≠ iter k 38548961 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 3718: u = 1 + 3718*4 = 14873, B = 8566930, arrivals 261/85. -/
theorem cell1_arrivals :
    iter 261 8566930 = 1 ∧ iter 85 77102369 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8566930 ↔ P 77102369 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 260, value 2. -/
theorem cell1_meet : iter 260 8566930 = iter 260 77102369 := by
  decide +kernel
/-- Cell 2 at j = 3718: u = 7 + 3718*8 = 29751, B = 17136658, arrivals 94/178. -/
theorem cell2_arrivals :
    iter 94 17136658 = 1 ∧ iter 178 154229921 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17136658 ↔ P 154229921 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 177, value 2. -/
theorem cell2_meet : iter 177 17136658 = iter 177 154229921 := by
  decide +kernel
/-- Cell 3 at j = 3718: u = 11 + 3718*16 = 59499, B = 34271506, arrivals 103/103. -/
theorem cell3_arrivals :
    iter 103 34271506 = 1 ∧ iter 103 308443553 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 34271506 ↔ P 308443553 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 63, value 20657. -/
theorem cell3_meet : iter 63 34271506 = iter 63 308443553 := by
  decide +kernel
/-- Cell 4 at j = 3718: u = 19 + 3718*32 = 118995, B = 68541202, arrivals 172/142. -/
theorem cell4_arrivals :
    iter 172 68541202 = 1 ∧ iter 142 616870817 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 68541202 ↔ P 616870817 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 171, value 2. -/
theorem cell4_meet : iter 171 68541202 = iter 171 616870817 := by
  decide +kernel
/-- Cell 5 at j = 3718: u = 3 + 3718*64 = 237955, B = 137062162, arrivals 73/200. -/
theorem cell5_arrivals :
    iter 73 137062162 = 1 ∧ iter 200 1233559457 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 137062162 ↔ P 1233559457 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 137062162 ≠ iter k 1233559457 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 3718: u = 99 + 3718*128 = 476003, B = 274177810, arrivals 74/74. -/
theorem cell6_arrivals :
    iter 74 274177810 = 1 ∧ iter 74 2467600289 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 274177810 ↔ P 2467600289 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 30, value 3663965. -/
theorem cell6_meet : iter 30 274177810 = iter 30 2467600289 := by
  decide +kernel
/-- Cell 7 at j = 3718: u = 35 + 3718*256 = 951843, B = 548261650, arrivals 107/145. -/
theorem cell7_arrivals :
    iter 107 548261650 = 1 ∧ iter 145 4934354849 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 548261650 ↔ P 4934354849 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 144, value 2. -/
theorem cell7_meet : iter 144 548261650 = iter 144 4934354849 := by
  decide +kernel
/-- Cell 8 at j = 3718: u = 419 + 3718*512 = 1904035, B = 1096724242, arrivals 108/184. -/
theorem cell8_arrivals :
    iter 108 1096724242 = 1 ∧ iter 184 9870518177 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1096724242 ↔ P 9870518177 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 183, value 2. -/
theorem cell8_meet : iter 183 1096724242 = iter 183 9870518177 := by
  decide +kernel
/-- Cell 9 at j = 3718: u = 675 + 3718*1024 = 3807907, B = 2193354514, arrivals 109/131. -/
theorem cell9_arrivals :
    iter 109 2193354514 = 1 ∧ iter 131 19740190625 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2193354514 ↔ P 19740190625 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 130, value 2. -/
theorem cell9_meet : iter 130 2193354514 = iter 130 19740190625 := by
  decide +kernel
/-- Cell 10 at j = 3718: u = 163 + 3718*2048 = 7614627, B = 4386025234, arrivals 78/175. -/
theorem cell10_arrivals :
    iter 78 4386025234 = 1 ∧ iter 175 39474227105 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4386025234 ↔ P 39474227105 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 4386025234 ≠ iter k 39474227105 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 3718: u = 1187 + 3718*4096 = 15230115, B = 8772546322, arrivals 111/133. -/
theorem cell11_arrivals :
    iter 111 8772546322 = 1 ∧ iter 133 78952916897 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8772546322 ↔ P 78952916897 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 132, value 2. -/
theorem cell11_meet : iter 132 8772546322 = iter 132 78952916897 := by
  decide +kernel
/-- Cell 12 at j = 3718: u = 7331 + 3718*8192 = 30465187, B = 17547947794, arrivals 104/161. -/
theorem cell12_arrivals :
    iter 104 17547947794 = 1 ∧ iter 161 157931530145 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17547947794 ↔ P 157931530145 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 17547947794 ≠ iter k 157931530145 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 3718: u = 3235 + 3718*16384 = 60918947, B = 35089313554, arrivals 151/197. -/
theorem cell13_arrivals :
    iter 151 35089313554 = 1 ∧ iter 197 315803821985 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 35089313554 ↔ P 315803821985 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 196, value 2. -/
theorem cell13_meet : iter 196 35089313554 = iter 196 315803821985 := by
  decide +kernel
/-- Cell 14 at j = 3718: u = 11427 + 3718*32768 = 121842851, B = 70181482258, arrivals 152/201. -/
theorem cell14_arrivals :
    iter 152 70181482258 = 1 ∧ iter 201 631633340321 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 70181482258 ↔ P 631633340321 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 70181482258 ≠ iter k 631633340321 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 3718: u = 27811 + 3718*131072 = 487353507, B = 280715620114, arrivals 116/119. -/
theorem cell16_arrivals :
    iter 116 280715620114 = 1 ∧ iter 119 2526440581025 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 280715620114 ↔ P 2526440581025 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 280715620114 ≠ iter k 2526440581025 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 3718: u = 224419 + 3718*262144 = 974875811, B = 561528467218, arrivals 117/212. -/
theorem cell17_arrivals :
    iter 117 561528467218 = 1 ∧ iter 212 5053756204961 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 561528467218 ↔ P 5053756204961 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 561528467218 ≠ iter k 5053756204961 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 3718: u = 93347 + 3718*524288 = 1949396131, B = 1122852171538, arrivals 259/251. -/
theorem cell18_arrivals :
    iter 259 1122852171538 = 1 ∧ iter 251 10105669543841 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1122852171538 ↔ P 10105669543841 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 258, value 2. -/
theorem cell18_meet : iter 258 1122852171538 = iter 258 10105669543841 := by
  decide +kernel
/-- Cell 28 at j = 3718: u = 409824419 + 3718*452984832 = 1684607429795, B = 970333879562002, arrivals 188/210. -/
theorem cell28_arrivals :
    iter 188 970333879562002 = 1 ∧ iter 210 8733004916058017 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 970333879562002 ↔ P 8733004916058017 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 209, value 2. -/
theorem cell28_meet : iter 209 970333879562002 = iter 209 8733004916058017 := by
  decide +kernel
/-- The 7 opposite-parity cells at j = 3718: [0, 5, 10, 12, 14, 16, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 4283218 ≠ iter k 38548961 ∧
    iter k 137062162 ≠ iter k 1233559457 ∧
    iter k 4386025234 ≠ iter k 39474227105 ∧
    iter k 17547947794 ≠ iter k 157931530145 ∧
    iter k 70181482258 ≠ iter k 631633340321 ∧
    iter k 280715620114 ≠ iter k 2526440581025 ∧
    iter k 561528467218 ≠ iter k 5053756204961 :=
  ⟨cell0_never_meet k, cell5_never_meet k, cell10_never_meet k, cell12_never_meet k, cell14_never_meet k, cell16_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ3718
