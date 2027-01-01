set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1253.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1253, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1253 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1253.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1253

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










/-- Cell 0 at j = 1253: u = 0 + 1253*2 = 2506, B = 1443538, arrivals 138/138. -/
theorem cell0_arrivals :
    iter 138 1443538 = 1 ∧ iter 138 12991841 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1443538 ↔ P 12991841 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 50, value 3260. -/
theorem cell0_meet : iter 50 1443538 = iter 50 12991841 := by
  decide +kernel
/-- Cell 1 at j = 1253: u = 1 + 1253*4 = 5013, B = 2887570, arrivals 112/112. -/
theorem cell1_arrivals :
    iter 112 2887570 = 1 ∧ iter 112 25988129 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2887570 ↔ P 25988129 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 27, value 34301. -/
theorem cell1_meet : iter 27 2887570 = iter 27 25988129 := by
  decide +kernel
/-- Cell 2 at j = 1253: u = 7 + 1253*8 = 10031, B = 5777938, arrivals 140/105. -/
theorem cell2_arrivals :
    iter 140 5777938 = 1 ∧ iter 105 52001441 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5777938 ↔ P 52001441 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 5777938 ≠ iter k 52001441 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 1253: u = 11 + 1253*16 = 20059, B = 11554066, arrivals 106/106. -/
theorem cell3_arrivals :
    iter 106 11554066 = 1 ∧ iter 106 103986593 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11554066 ↔ P 103986593 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 21, value 2927927. -/
theorem cell3_meet : iter 21 11554066 = iter 21 103986593 := by
  decide +kernel
/-- Cell 4 at j = 1253: u = 19 + 1253*32 = 40115, B = 23106322, arrivals 169/104. -/
theorem cell4_arrivals :
    iter 169 23106322 = 1 ∧ iter 104 207956897 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 23106322 ↔ P 207956897 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 23106322 ≠ iter k 207956897 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 1253: u = 3 + 1253*64 = 80195, B = 46192402, arrivals 170/135. -/
theorem cell5_arrivals :
    iter 170 46192402 = 1 ∧ iter 135 415731617 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 46192402 ↔ P 415731617 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 46192402 ≠ iter k 415731617 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 1253: u = 99 + 1253*128 = 160483, B = 92438290, arrivals 144/139. -/
theorem cell6_arrivals :
    iter 144 92438290 = 1 ∧ iter 139 831944609 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 92438290 ↔ P 831944609 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 92438290 ≠ iter k 831944609 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 1253: u = 35 + 1253*256 = 320803, B = 184782610, arrivals 229/229. -/
theorem cell7_arrivals :
    iter 229 184782610 = 1 ∧ iter 229 1663043489 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 184782610 ↔ P 1663043489 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 29, value 44448041. -/
theorem cell7_meet : iter 29 184782610 = iter 29 1663043489 := by
  decide +kernel
/-- Cell 8 at j = 1253: u = 419 + 1253*512 = 641955, B = 369766162, arrivals 173/173. -/
theorem cell8_arrivals :
    iter 173 369766162 = 1 ∧ iter 173 3327895457 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 369766162 ↔ P 3327895457 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 36, value 2084636. -/
theorem cell8_meet : iter 36 369766162 = iter 36 3327895457 := by
  decide +kernel
/-- Cell 9 at j = 1253: u = 675 + 1253*1024 = 1283747, B = 739438354, arrivals 112/93. -/
theorem cell9_arrivals :
    iter 112 739438354 = 1 ∧ iter 93 6654945185 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 739438354 ↔ P 6654945185 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 739438354 ≠ iter k 6654945185 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 1253: u = 163 + 1253*2048 = 2566307, B = 1478192914, arrivals 159/159. -/
theorem cell10_arrivals :
    iter 159 1478192914 = 1 ∧ iter 159 13303736225 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1478192914 ↔ P 13303736225 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 87, value 84665. -/
theorem cell10_meet : iter 87 1478192914 = iter 87 13303736225 := by
  decide +kernel
/-- Cell 11 at j = 1253: u = 1187 + 1253*4096 = 5133475, B = 2956881682, arrivals 187/187. -/
theorem cell11_arrivals :
    iter 187 2956881682 = 1 ∧ iter 187 26611935137 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2956881682 ↔ P 26611935137 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 97, value 4466. -/
theorem cell11_meet : iter 97 2956881682 = iter 97 26611935137 := by
  decide +kernel
/-- Cell 12 at j = 1253: u = 7331 + 1253*8192 = 10271907, B = 5916618514, arrivals 150/145. -/
theorem cell12_arrivals :
    iter 150 5916618514 = 1 ∧ iter 145 53249566625 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5916618514 ↔ P 53249566625 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 5916618514 ≠ iter k 53249566625 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 1253: u = 3235 + 1253*16384 = 20532387, B = 11826654994, arrivals 97/97. -/
theorem cell13_arrivals :
    iter 97 11826654994 = 1 ∧ iter 97 106439894945 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11826654994 ↔ P 106439894945 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 76, value 2612. -/
theorem cell13_meet : iter 76 11826654994 = iter 76 106439894945 := by
  decide +kernel
/-- Cell 14 at j = 1253: u = 11427 + 1253*32768 = 41069731, B = 23656165138, arrivals 117/117. -/
theorem cell14_arrivals :
    iter 117 23656165138 = 1 ∧ iter 117 212905486241 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 23656165138 ↔ P 212905486241 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 47, value 15824261. -/
theorem cell14_meet : iter 47 23656165138 = iter 47 212905486241 := by
  decide +kernel
/-- Cell 16 at j = 1253: u = 27811 + 1253*131072 = 164261027, B = 94614351634, arrivals 165/165. -/
theorem cell16_arrivals :
    iter 165 94614351634 = 1 ∧ iter 165 851529164705 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 94614351634 ↔ P 851529164705 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 97, value 47630. -/
theorem cell16_meet : iter 97 94614351634 = iter 97 851529164705 := by
  decide +kernel
/-- Cell 17 at j = 1253: u = 224419 + 1253*262144 = 328690851, B = 189325930258, arrivals 120/342. -/
theorem cell17_arrivals :
    iter 120 189325930258 = 1 ∧ iter 342 1703933372321 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 189325930258 ↔ P 1703933372321 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 341, value 2. -/
theorem cell17_meet : iter 341 189325930258 = iter 341 1703933372321 := by
  decide +kernel
/-- Cell 18 at j = 1253: u = 93347 + 1253*524288 = 657026211, B = 378447097618, arrivals 118/151. -/
theorem cell18_arrivals :
    iter 118 378447097618 = 1 ∧ iter 151 3406023878561 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 378447097618 ↔ P 3406023878561 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 378447097618 ≠ iter k 3406023878561 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 1253: u = 409824419 + 1253*452984832 = 567999818915, B = 327167895695122, arrivals 142/256. -/
theorem cell28_arrivals :
    iter 142 327167895695122 = 1 ∧ iter 256 2944511061256097 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 327167895695122 ↔ P 2944511061256097 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 255, value 2. -/
theorem cell28_meet : iter 255 327167895695122 = iter 255 2944511061256097 := by
  decide +kernel
/-- The 7 opposite-parity cells at j = 1253: [2, 4, 5, 6, 9, 12, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 5777938 ≠ iter k 52001441 ∧
    iter k 23106322 ≠ iter k 207956897 ∧
    iter k 46192402 ≠ iter k 415731617 ∧
    iter k 92438290 ≠ iter k 831944609 ∧
    iter k 739438354 ≠ iter k 6654945185 ∧
    iter k 5916618514 ≠ iter k 53249566625 ∧
    iter k 378447097618 ≠ iter k 3406023878561 :=
  ⟨cell2_never_meet k, cell4_never_meet k, cell5_never_meet k, cell6_never_meet k, cell9_never_meet k, cell12_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ1253
