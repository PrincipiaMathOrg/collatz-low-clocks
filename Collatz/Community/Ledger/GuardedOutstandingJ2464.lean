set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2464.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2464, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2464 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2464.  For the 4 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2464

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










/-- Cell 0 at j = 2464: u = 0 + 2464*2 = 4928, B = 2838610, arrivals 131/169. -/
theorem cell0_arrivals :
    iter 131 2838610 = 1 ∧ iter 169 25547489 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2838610 ↔ P 25547489 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 168, value 2. -/
theorem cell0_meet : iter 168 2838610 = iter 168 25547489 := by
  decide +kernel
/-- Cell 1 at j = 2464: u = 1 + 2464*4 = 9857, B = 5677714, arrivals 140/132. -/
theorem cell1_arrivals :
    iter 140 5677714 = 1 ∧ iter 132 51099425 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5677714 ↔ P 51099425 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 139, value 2. -/
theorem cell1_meet : iter 139 5677714 = iter 139 51099425 := by
  decide +kernel
/-- Cell 2 at j = 2464: u = 7 + 2464*8 = 19719, B = 11358226, arrivals 76/152. -/
theorem cell2_arrivals :
    iter 76 11358226 = 1 ∧ iter 152 102224033 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11358226 ↔ P 102224033 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 151, value 2. -/
theorem cell2_meet : iter 151 11358226 = iter 151 102224033 := by
  decide +kernel
/-- Cell 3 at j = 2464: u = 11 + 2464*16 = 39435, B = 22714642, arrivals 96/161. -/
theorem cell3_arrivals :
    iter 96 22714642 = 1 ∧ iter 161 204431777 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 22714642 ↔ P 204431777 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 22714642 ≠ iter k 204431777 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 2464: u = 19 + 2464*32 = 78867, B = 45427474, arrivals 135/135. -/
theorem cell4_arrivals :
    iter 135 45427474 = 1 ∧ iter 135 408847265 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 45427474 ↔ P 408847265 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 48, value 136748. -/
theorem cell4_meet : iter 48 45427474 = iter 48 408847265 := by
  decide +kernel
/-- Cell 5 at j = 2464: u = 3 + 2464*64 = 157699, B = 90834706, arrivals 155/155. -/
theorem cell5_arrivals :
    iter 155 90834706 = 1 ∧ iter 155 817512353 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 90834706 ↔ P 817512353 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 40, value 23332556. -/
theorem cell5_meet : iter 40 90834706 = iter 40 817512353 := by
  decide +kernel
/-- Cell 6 at j = 2464: u = 99 + 2464*128 = 315491, B = 181722898, arrivals 99/137. -/
theorem cell6_arrivals :
    iter 99 181722898 = 1 ∧ iter 137 1635506081 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 181722898 ↔ P 1635506081 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 136, value 2. -/
theorem cell6_meet : iter 136 181722898 = iter 136 1635506081 := by
  decide +kernel
/-- Cell 7 at j = 2464: u = 35 + 2464*256 = 630819, B = 363351826, arrivals 100/100. -/
theorem cell7_arrivals :
    iter 100 363351826 = 1 ∧ iter 100 3270166433 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 363351826 ↔ P 3270166433 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 36376211. -/
theorem cell7_meet : iter 16 363351826 = iter 16 3270166433 := by
  decide +kernel
/-- Cell 8 at j = 2464: u = 419 + 2464*512 = 1261987, B = 726904594, arrivals 101/101. -/
theorem cell8_arrivals :
    iter 101 726904594 = 1 ∧ iter 101 6542141345 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 726904594 ↔ P 6542141345 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 18, value 54579404. -/
theorem cell8_meet : iter 18 726904594 = iter 18 6542141345 := by
  decide +kernel
/-- Cell 9 at j = 2464: u = 675 + 2464*1024 = 2523811, B = 1453715218, arrivals 78/205. -/
theorem cell9_arrivals :
    iter 78 1453715218 = 1 ∧ iter 205 13083436961 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1453715218 ↔ P 13083436961 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 1453715218 ≠ iter k 13083436961 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 2464: u = 163 + 2464*2048 = 5046435, B = 2906746642, arrivals 163/225. -/
theorem cell10_arrivals :
    iter 163 2906746642 = 1 ∧ iter 225 26160719777 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2906746642 ↔ P 26160719777 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 224, value 2. -/
theorem cell10_meet : iter 224 2906746642 = iter 224 26160719777 := by
  decide +kernel
/-- Cell 11 at j = 2464: u = 1187 + 2464*4096 = 10093731, B = 5813989138, arrivals 85/180. -/
theorem cell11_arrivals :
    iter 85 5813989138 = 1 ∧ iter 180 52325902241 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5813989138 ↔ P 52325902241 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 5813989138 ≠ iter k 52325902241 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 2464: u = 7331 + 2464*8192 = 20192419, B = 11630833426, arrivals 170/170. -/
theorem cell12_arrivals :
    iter 170 11630833426 = 1 ∧ iter 170 104677500833 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11630833426 ↔ P 104677500833 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 89, value 686. -/
theorem cell12_meet : iter 89 11630833426 = iter 89 104677500833 := by
  decide +kernel
/-- Cell 13 at j = 2464: u = 3235 + 2464*16384 = 40373411, B = 23255084818, arrivals 301/209. -/
theorem cell13_arrivals :
    iter 301 23255084818 = 1 ∧ iter 209 209295763361 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 23255084818 ↔ P 209295763361 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 300, value 2. -/
theorem cell13_meet : iter 300 23255084818 = iter 300 209295763361 := by
  decide +kernel
/-- Cell 14 at j = 2464: u = 11427 + 2464*32768 = 80751779, B = 46513024786, arrivals 210/118. -/
theorem cell14_arrivals :
    iter 210 46513024786 = 1 ∧ iter 118 418617223073 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 46513024786 ↔ P 418617223073 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 209, value 2. -/
theorem cell14_meet : iter 209 46513024786 = iter 209 418617223073 := by
  decide +kernel
/-- Cell 16 at j = 2464: u = 27811 + 2464*131072 = 322989219, B = 186041790226, arrivals 193/193. -/
theorem cell16_arrivals :
    iter 193 186041790226 = 1 ∧ iter 193 1674376112033 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 186041790226 ↔ P 1674376112033 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 37, value 524424842. -/
theorem cell16_meet : iter 37 186041790226 = iter 37 1674376112033 := by
  decide +kernel
/-- Cell 17 at j = 2464: u = 224419 + 2464*262144 = 646147235, B = 372180807442, arrivals 148/170. -/
theorem cell17_arrivals :
    iter 148 372180807442 = 1 ∧ iter 170 3349627266977 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 372180807442 ↔ P 3349627266977 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 169, value 2. -/
theorem cell17_meet : iter 169 372180807442 = iter 169 3349627266977 := by
  decide +kernel
/-- Cell 18 at j = 2464: u = 93347 + 2464*524288 = 1291938979, B = 744156851986, arrivals 195/122. -/
theorem cell18_arrivals :
    iter 195 744156851986 = 1 ∧ iter 122 6697411667873 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 744156851986 ↔ P 6697411667873 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 744156851986 ≠ iter k 6697411667873 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 2464: u = 409824419 + 2464*452984832 = 1116564450467, B = 643141123469074, arrivals 227/227. -/
theorem cell28_arrivals :
    iter 227 643141123469074 = 1 ∧ iter 227 5788270111221665 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 643141123469074 ↔ P 5788270111221665 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 44, value 382413151721. -/
theorem cell28_meet : iter 44 643141123469074 = iter 44 5788270111221665 := by
  decide +kernel
/-- The 4 opposite-parity cells at j = 2464: [3, 9, 11, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 22714642 ≠ iter k 204431777 ∧
    iter k 1453715218 ≠ iter k 13083436961 ∧
    iter k 5813989138 ≠ iter k 52325902241 ∧
    iter k 744156851986 ≠ iter k 6697411667873 :=
  ⟨cell3_never_meet k, cell9_never_meet k, cell11_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ2464
