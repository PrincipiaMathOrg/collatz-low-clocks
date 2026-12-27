set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2444.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2444, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2444 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2444.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2444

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










/-- Cell 0 at j = 2444: u = 0 + 2444*2 = 4888, B = 2815570, arrivals 104/185. -/
theorem cell0_arrivals :
    iter 104 2815570 = 1 ∧ iter 185 25340129 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2815570 ↔ P 25340129 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 2815570 ≠ iter k 25340129 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 2444: u = 1 + 2444*4 = 9777, B = 5631634, arrivals 105/75. -/
theorem cell1_arrivals :
    iter 105 5631634 = 1 ∧ iter 75 50684705 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5631634 ↔ P 50684705 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 104, value 2. -/
theorem cell1_meet : iter 104 5631634 = iter 104 50684705 := by
  decide +kernel
/-- Cell 2 at j = 2444: u = 7 + 2444*8 = 19559, B = 11266066, arrivals 76/244. -/
theorem cell2_arrivals :
    iter 76 11266066 = 1 ∧ iter 244 101394593 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11266066 ↔ P 101394593 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 243, value 2. -/
theorem cell2_meet : iter 243 11266066 = iter 243 101394593 := by
  decide +kernel
/-- Cell 3 at j = 2444: u = 11 + 2444*16 = 39115, B = 22530322, arrivals 199/180. -/
theorem cell3_arrivals :
    iter 199 22530322 = 1 ∧ iter 180 202772897 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 22530322 ↔ P 202772897 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 22530322 ≠ iter k 202772897 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 2444: u = 19 + 2444*32 = 78227, B = 45058834, arrivals 108/108. -/
theorem cell4_arrivals :
    iter 108 45058834 = 1 ∧ iter 108 405529505 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 45058834 ↔ P 405529505 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 37, value 381044. -/
theorem cell4_meet : iter 37 45058834 = iter 37 405529505 := by
  decide +kernel
/-- Cell 5 at j = 2444: u = 3 + 2444*64 = 156419, B = 90097426, arrivals 125/109. -/
theorem cell5_arrivals :
    iter 125 90097426 = 1 ∧ iter 109 810876833 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 90097426 ↔ P 810876833 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 124, value 2. -/
theorem cell5_meet : iter 124 90097426 = iter 124 810876833 := by
  decide +kernel
/-- Cell 6 at j = 2444: u = 99 + 2444*128 = 312931, B = 180248338, arrivals 156/156. -/
theorem cell6_arrivals :
    iter 156 180248338 = 1 ∧ iter 156 1622235041 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 180248338 ↔ P 1622235041 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 20, value 10150418. -/
theorem cell6_meet : iter 20 180248338 = iter 20 1622235041 := by
  decide +kernel
/-- Cell 7 at j = 2444: u = 35 + 2444*256 = 625699, B = 360402706, arrivals 127/127. -/
theorem cell7_arrivals :
    iter 127 360402706 = 1 ∧ iter 127 3243624353 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 360402706 ↔ P 3243624353 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 36080966. -/
theorem cell7_meet : iter 16 360402706 = iter 16 3243624353 := by
  decide +kernel
/-- Cell 8 at j = 2444: u = 419 + 2444*512 = 1251747, B = 721006354, arrivals 158/112. -/
theorem cell8_arrivals :
    iter 158 721006354 = 1 ∧ iter 112 6489057185 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 721006354 ↔ P 6489057185 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 157, value 2. -/
theorem cell8_meet : iter 157 721006354 = iter 157 6489057185 := by
  decide +kernel
/-- Cell 9 at j = 2444: u = 675 + 2444*1024 = 2503331, B = 1441918738, arrivals 167/97. -/
theorem cell9_arrivals :
    iter 167 1441918738 = 1 ∧ iter 97 12977268641 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1441918738 ↔ P 12977268641 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 166, value 2. -/
theorem cell9_meet : iter 166 1441918738 = iter 166 12977268641 := by
  decide +kernel
/-- Cell 10 at j = 2444: u = 163 + 2444*2048 = 5005475, B = 2883153682, arrivals 98/187. -/
theorem cell10_arrivals :
    iter 98 2883153682 = 1 ∧ iter 187 25948383137 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2883153682 ↔ P 25948383137 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 2883153682 ≠ iter k 25948383137 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 2444: u = 1187 + 2444*4096 = 10011811, B = 5766803218, arrivals 115/188. -/
theorem cell11_arrivals :
    iter 115 5766803218 = 1 ∧ iter 188 51901228961 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5766803218 ↔ P 51901228961 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 5766803218 ≠ iter k 51901228961 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 2444: u = 7331 + 2444*8192 = 20028579, B = 11536461586, arrivals 100/135. -/
theorem cell12_arrivals :
    iter 100 11536461586 = 1 ∧ iter 135 103828154273 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11536461586 ↔ P 103828154273 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 11536461586 ≠ iter k 103828154273 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 2444: u = 3235 + 2444*16384 = 40045731, B = 23066341138, arrivals 217/217. -/
theorem cell13_arrivals :
    iter 217 23066341138 = 1 ∧ iter 217 207597070241 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 23066341138 ↔ P 207597070241 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 144, value 152885. -/
theorem cell13_meet : iter 144 23066341138 = iter 144 207597070241 := by
  decide +kernel
/-- Cell 14 at j = 2444: u = 11427 + 2444*32768 = 80096419, B = 46135537426, arrivals 88/275. -/
theorem cell14_arrivals :
    iter 88 46135537426 = 1 ∧ iter 275 415219836833 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 46135537426 ↔ P 415219836833 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 46135537426 ≠ iter k 415219836833 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 2444: u = 27811 + 2444*131072 = 320367779, B = 184531840786, arrivals 193/174. -/
theorem cell16_arrivals :
    iter 193 184531840786 = 1 ∧ iter 174 1660786567073 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 184531840786 ↔ P 1660786567073 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 184531840786 ≠ iter k 1660786567073 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 2444: u = 224419 + 2444*262144 = 640904355, B = 369160908562, arrivals 105/105. -/
theorem cell17_arrivals :
    iter 105 369160908562 = 1 ∧ iter 105 3322448177057 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 369160908562 ↔ P 3322448177057 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 79, value 30557. -/
theorem cell17_meet : iter 79 369160908562 = iter 79 3322448177057 := by
  decide +kernel
/-- Cell 18 at j = 2444: u = 93347 + 2444*524288 = 1281453219, B = 738117054226, arrivals 233/233. -/
theorem cell18_arrivals :
    iter 233 738117054226 = 1 ∧ iter 233 6643053488033 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 738117054226 ↔ P 6643053488033 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 173, value 182. -/
theorem cell18_meet : iter 173 738117054226 = iter 173 6643053488033 := by
  decide +kernel
/-- Cell 28 at j = 2444: u = 409824419 + 2444*452984832 = 1107504753827, B = 637922738204434, arrivals 284/284. -/
theorem cell28_arrivals :
    iter 284 637922738204434 = 1 ∧ iter 284 5741304643839905 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 637922738204434 ↔ P 5741304643839905 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 41, value 112388233529. -/
theorem cell28_meet : iter 41 637922738204434 = iter 41 5741304643839905 := by
  decide +kernel
/-- The 7 opposite-parity cells at j = 2444: [0, 3, 10, 11, 12, 14, 16]. -/
theorem never_meet_cells (k : Nat) :
    iter k 2815570 ≠ iter k 25340129 ∧
    iter k 22530322 ≠ iter k 202772897 ∧
    iter k 2883153682 ≠ iter k 25948383137 ∧
    iter k 5766803218 ≠ iter k 51901228961 ∧
    iter k 11536461586 ≠ iter k 103828154273 ∧
    iter k 46135537426 ≠ iter k 415219836833 ∧
    iter k 184531840786 ≠ iter k 1660786567073 :=
  ⟨cell0_never_meet k, cell3_never_meet k, cell10_never_meet k, cell11_never_meet k, cell12_never_meet k, cell14_never_meet k, cell16_never_meet k⟩

end GuardedOutstandingJ2444
