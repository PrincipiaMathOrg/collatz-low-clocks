set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1364.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1364, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1364 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1364.  For the 10 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1364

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










/-- Cell 0 at j = 1364: u = 0 + 1364*2 = 2728, B = 1571410, arrivals 116/192. -/
theorem cell0_arrivals :
    iter 116 1571410 = 1 ∧ iter 192 14142689 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1571410 ↔ P 14142689 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 191, value 2. -/
theorem cell0_meet : iter 191 1571410 = iter 191 14142689 := by
  decide +kernel
/-- Cell 1 at j = 1364: u = 1 + 1364*4 = 5457, B = 3143314, arrivals 90/90. -/
theorem cell1_arrivals :
    iter 90 3143314 = 1 ∧ iter 90 28289825 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3143314 ↔ P 28289825 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 72, value 101. -/
theorem cell1_meet : iter 72 3143314 = iter 72 28289825 := by
  decide +kernel
/-- Cell 2 at j = 1364: u = 7 + 1364*8 = 10919, B = 6289426, arrivals 156/129. -/
theorem cell2_arrivals :
    iter 156 6289426 = 1 ∧ iter 129 56604833 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6289426 ↔ P 56604833 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 6289426 ≠ iter k 56604833 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 1364: u = 11 + 1364*16 = 21835, B = 12577042, arrivals 149/176. -/
theorem cell3_arrivals :
    iter 149 12577042 = 1 ∧ iter 176 113193377 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12577042 ↔ P 113193377 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 12577042 ≠ iter k 113193377 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 1364: u = 19 + 1364*32 = 43667, B = 25152274, arrivals 131/196. -/
theorem cell4_arrivals :
    iter 131 25152274 = 1 ∧ iter 196 226370465 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 25152274 ↔ P 226370465 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 25152274 ≠ iter k 226370465 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 1364: u = 3 + 1364*64 = 87299, B = 50284306, arrivals 94/243. -/
theorem cell5_arrivals :
    iter 94 50284306 = 1 ∧ iter 243 452558753 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 50284306 ↔ P 452558753 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 50284306 ≠ iter k 452558753 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 1364: u = 99 + 1364*128 = 174691, B = 100622098, arrivals 95/152. -/
theorem cell6_arrivals :
    iter 95 100622098 = 1 ∧ iter 152 905598881 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 100622098 ↔ P 905598881 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 100622098 ≠ iter k 905598881 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 1364: u = 35 + 1364*256 = 349219, B = 201150226, arrivals 180/180. -/
theorem cell7_arrivals :
    iter 180 201150226 = 1 ∧ iter 180 1810352033 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 201150226 ↔ P 1810352033 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 20137736. -/
theorem cell7_meet : iter 16 201150226 = iter 16 1810352033 := by
  decide +kernel
/-- Cell 8 at j = 1364: u = 419 + 1364*512 = 698787, B = 402501394, arrivals 143/143. -/
theorem cell8_arrivals :
    iter 143 402501394 = 1 ∧ iter 143 3622512545 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 402501394 ↔ P 3622512545 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 33, value 2017055. -/
theorem cell8_meet : iter 33 402501394 = iter 33 3622512545 := by
  decide +kernel
/-- Cell 9 at j = 1364: u = 675 + 1364*1024 = 1397411, B = 804908818, arrivals 261/247. -/
theorem cell9_arrivals :
    iter 261 804908818 = 1 ∧ iter 247 7244179361 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 804908818 ↔ P 7244179361 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 260, value 2. -/
theorem cell9_meet : iter 260 804908818 = iter 260 7244179361 := by
  decide +kernel
/-- Cell 10 at j = 1364: u = 163 + 1364*2048 = 2793635, B = 1609133842, arrivals 126/129. -/
theorem cell10_arrivals :
    iter 126 1609133842 = 1 ∧ iter 129 14482204577 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1609133842 ↔ P 14482204577 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 1609133842 ≠ iter k 14482204577 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 1364: u = 1187 + 1364*4096 = 5588131, B = 3218763538, arrivals 119/203. -/
theorem cell11_arrivals :
    iter 119 3218763538 = 1 ∧ iter 203 28968871841 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3218763538 ↔ P 28968871841 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 202, value 2. -/
theorem cell11_meet : iter 202 3218763538 = iter 202 28968871841 := by
  decide +kernel
/-- Cell 12 at j = 1364: u = 7331 + 1364*8192 = 11181219, B = 6440382226, arrivals 128/147. -/
theorem cell12_arrivals :
    iter 128 6440382226 = 1 ∧ iter 147 57963440033 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6440382226 ↔ P 57963440033 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 6440382226 ≠ iter k 57963440033 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 1364: u = 3235 + 1364*16384 = 22351011, B = 12874182418, arrivals 205/327. -/
theorem cell13_arrivals :
    iter 205 12874182418 = 1 ∧ iter 327 115867641761 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12874182418 ↔ P 115867641761 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 326, value 2. -/
theorem cell13_meet : iter 326 12874182418 = iter 326 115867641761 := by
  decide +kernel
/-- Cell 14 at j = 1364: u = 11427 + 1364*32768 = 44706979, B = 25751219986, arrivals 290/290. -/
theorem cell14_arrivals :
    iter 290 25751219986 = 1 ∧ iter 290 231760979873 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 25751219986 ↔ P 231760979873 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 120, value 5388221. -/
theorem cell14_meet : iter 120 25751219986 = iter 120 231760979873 := by
  decide +kernel
/-- Cell 16 at j = 1364: u = 27811 + 1364*131072 = 178810019, B = 102994571026, arrivals 135/254. -/
theorem cell16_arrivals :
    iter 135 102994571026 = 1 ∧ iter 254 926951139233 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 102994571026 ↔ P 926951139233 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 102994571026 ≠ iter k 926951139233 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 1364: u = 224419 + 1364*262144 = 357788835, B = 206086369042, arrivals 190/163. -/
theorem cell17_arrivals :
    iter 190 206086369042 = 1 ∧ iter 163 1854777321377 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 206086369042 ↔ P 1854777321377 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 206086369042 ≠ iter k 1854777321377 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 1364: u = 93347 + 1364*524288 = 715222179, B = 411967975186, arrivals 210/134. -/
theorem cell18_arrivals :
    iter 210 411967975186 = 1 ∧ iter 134 3707711776673 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 411967975186 ↔ P 3707711776673 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 209, value 2. -/
theorem cell18_meet : iter 209 411967975186 = iter 209 3707711776673 := by
  decide +kernel
/-- Cell 28 at j = 1364: u = 409824419 + 1364*452984832 = 618281135267, B = 356129933913874, arrivals 215/280. -/
theorem cell28_arrivals :
    iter 215 356129933913874 = 1 ∧ iter 280 3205169405224865 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 356129933913874 ↔ P 3205169405224865 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 356129933913874 ≠ iter k 3205169405224865 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 10 opposite-parity cells at j = 1364: [2, 3, 4, 5, 6, 10, 12, 16, 17, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 6289426 ≠ iter k 56604833 ∧
    iter k 12577042 ≠ iter k 113193377 ∧
    iter k 25152274 ≠ iter k 226370465 ∧
    iter k 50284306 ≠ iter k 452558753 ∧
    iter k 100622098 ≠ iter k 905598881 ∧
    iter k 1609133842 ≠ iter k 14482204577 ∧
    iter k 6440382226 ≠ iter k 57963440033 ∧
    iter k 102994571026 ≠ iter k 926951139233 ∧
    iter k 206086369042 ≠ iter k 1854777321377 ∧
    iter k 356129933913874 ≠ iter k 3205169405224865 :=
  ⟨cell2_never_meet k, cell3_never_meet k, cell4_never_meet k, cell5_never_meet k, cell6_never_meet k, cell10_never_meet k, cell12_never_meet k, cell16_never_meet k, cell17_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ1364
