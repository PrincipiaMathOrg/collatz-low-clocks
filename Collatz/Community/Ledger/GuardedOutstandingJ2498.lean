set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2498.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2498, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2498 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2498.  For the 11 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2498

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










/-- Cell 0 at j = 2498: u = 0 + 2498*2 = 4996, B = 2877778, arrivals 74/169. -/
theorem cell0_arrivals :
    iter 74 2877778 = 1 ∧ iter 169 25900001 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2877778 ↔ P 25900001 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 2877778 ≠ iter k 25900001 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 2498: u = 1 + 2498*4 = 9993, B = 5756050, arrivals 51/51. -/
theorem cell1_arrivals :
    iter 51 5756050 = 1 ∧ iter 51 51804449 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5756050 ↔ P 51804449 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 17, value 288128. -/
theorem cell1_meet : iter 17 5756050 = iter 17 51804449 := by
  decide +kernel
/-- Cell 2 at j = 2498: u = 7 + 2498*8 = 19991, B = 11514898, arrivals 141/136. -/
theorem cell2_arrivals :
    iter 141 11514898 = 1 ∧ iter 136 103634081 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11514898 ↔ P 103634081 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 11514898 ≠ iter k 103634081 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 2498: u = 11 + 2498*16 = 39979, B = 23027986, arrivals 142/115. -/
theorem cell3_arrivals :
    iter 142 23027986 = 1 ∧ iter 115 207251873 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 23027986 ↔ P 207251873 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 23027986 ≠ iter k 207251873 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 2498: u = 19 + 2498*32 = 79955, B = 46054162, arrivals 135/154. -/
theorem cell4_arrivals :
    iter 135 46054162 = 1 ∧ iter 154 414487457 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 46054162 ↔ P 414487457 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 46054162 ≠ iter k 414487457 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 2498: u = 3 + 2498*64 = 159875, B = 92088082, arrivals 90/79. -/
theorem cell5_arrivals :
    iter 90 92088082 = 1 ∧ iter 79 828792737 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 92088082 ↔ P 828792737 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 92088082 ≠ iter k 828792737 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 2498: u = 99 + 2498*128 = 319843, B = 184229650, arrivals 137/137. -/
theorem cell6_arrivals :
    iter 137 184229650 = 1 ∧ iter 137 1658066849 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 184229650 ↔ P 1658066849 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 53, value 155972. -/
theorem cell6_meet : iter 53 184229650 = iter 53 1658066849 := by
  decide +kernel
/-- Cell 7 at j = 2498: u = 35 + 2498*256 = 639523, B = 368365330, arrivals 146/81. -/
theorem cell7_arrivals :
    iter 146 368365330 = 1 ∧ iter 81 3315287969 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 368365330 ↔ P 3315287969 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 368365330 ≠ iter k 3315287969 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 2498: u = 419 + 2498*512 = 1279395, B = 736931602, arrivals 231/185. -/
theorem cell8_arrivals :
    iter 231 736931602 = 1 ∧ iter 185 6632384417 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 736931602 ↔ P 6632384417 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 230, value 2. -/
theorem cell8_meet : iter 230 736931602 = iter 230 6632384417 := by
  decide +kernel
/-- Cell 9 at j = 2498: u = 675 + 2498*1024 = 2558627, B = 1473769234, arrivals 140/140. -/
theorem cell9_arrivals :
    iter 140 1473769234 = 1 ∧ iter 140 13263923105 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1473769234 ↔ P 13263923105 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 27, value 52519088. -/
theorem cell9_meet : iter 27 1473769234 = iter 27 13263923105 := by
  decide +kernel
/-- Cell 10 at j = 2498: u = 163 + 2498*2048 = 5116067, B = 2946854674, arrivals 149/144. -/
theorem cell10_arrivals :
    iter 149 2946854674 = 1 ∧ iter 144 26521692065 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2946854674 ↔ P 26521692065 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 2946854674 ≠ iter k 26521692065 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 2498: u = 1187 + 2498*4096 = 10232995, B = 5894205202, arrivals 188/188. -/
theorem cell11_arrivals :
    iter 188 5894205202 = 1 ∧ iter 188 53047846817 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5894205202 ↔ P 53047846817 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 52, value 3326735. -/
theorem cell11_meet : iter 52 5894205202 = iter 52 53047846817 := by
  decide +kernel
/-- Cell 12 at j = 2498: u = 7331 + 2498*8192 = 20470947, B = 11791265554, arrivals 162/189. -/
theorem cell12_arrivals :
    iter 162 11791265554 = 1 ∧ iter 189 106121389985 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11791265554 ↔ P 106121389985 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 11791265554 ≠ iter k 106121389985 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 2498: u = 3235 + 2498*16384 = 40930467, B = 23575949074, arrivals 190/171. -/
theorem cell13_arrivals :
    iter 190 23575949074 = 1 ∧ iter 171 212183541665 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 23575949074 ↔ P 212183541665 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 23575949074 ≠ iter k 212183541665 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 2498: u = 11427 + 2498*32768 = 81865891, B = 47154753298, arrivals 191/148. -/
theorem cell14_arrivals :
    iter 191 47154753298 = 1 ∧ iter 148 424392779681 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 47154753298 ↔ P 424392779681 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 47154753298 ≠ iter k 424392779681 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 2498: u = 27811 + 2498*131072 = 327445667, B = 188608704274, arrivals 166/166. -/
theorem cell16_arrivals :
    iter 166 188608704274 = 1 ∧ iter 166 1697478338465 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 188608704274 ↔ P 1697478338465 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 37, value 59073401. -/
theorem cell16_meet : iter 37 188608704274 = iter 37 1697478338465 := by
  decide +kernel
/-- Cell 17 at j = 2498: u = 224419 + 2498*262144 = 655060131, B = 377314635538, arrivals 102/213. -/
theorem cell17_arrivals :
    iter 102 377314635538 = 1 ∧ iter 213 3395831719841 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 377314635538 ↔ P 3395831719841 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 377314635538 ≠ iter k 3395831719841 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 2498: u = 93347 + 2498*524288 = 1309764771, B = 754424508178, arrivals 168/214. -/
theorem cell18_arrivals :
    iter 168 754424508178 = 1 ∧ iter 214 6789820573601 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 754424508178 ↔ P 6789820573601 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 213, value 2. -/
theorem cell18_meet : iter 213 754424508178 = iter 213 6789820573601 := by
  decide +kernel
/-- Cell 28 at j = 2498: u = 409824419 + 2498*452984832 = 1131965934755, B = 652012378418962, arrivals 219/219. -/
theorem cell28_arrivals :
    iter 219 652012378418962 = 1 ∧ iter 219 5868111405770657 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 652012378418962 ↔ P 5868111405770657 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 149, value 2288. -/
theorem cell28_meet : iter 149 652012378418962 = iter 149 5868111405770657 := by
  decide +kernel
/-- The 11 opposite-parity cells at j = 2498: [0, 2, 3, 4, 5, 7, 10, 12, 13, 14, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 2877778 ≠ iter k 25900001 ∧
    iter k 11514898 ≠ iter k 103634081 ∧
    iter k 23027986 ≠ iter k 207251873 ∧
    iter k 46054162 ≠ iter k 414487457 ∧
    iter k 92088082 ≠ iter k 828792737 ∧
    iter k 368365330 ≠ iter k 3315287969 ∧
    iter k 2946854674 ≠ iter k 26521692065 ∧
    iter k 11791265554 ≠ iter k 106121389985 ∧
    iter k 23575949074 ≠ iter k 212183541665 ∧
    iter k 47154753298 ≠ iter k 424392779681 ∧
    iter k 377314635538 ≠ iter k 3395831719841 :=
  ⟨cell0_never_meet k, cell2_never_meet k, cell3_never_meet k, cell4_never_meet k, cell5_never_meet k, cell7_never_meet k, cell10_never_meet k, cell12_never_meet k, cell13_never_meet k, cell14_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ2498
