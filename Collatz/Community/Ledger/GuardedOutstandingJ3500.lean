set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3500.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3500, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3500 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3500.  For the 5 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3500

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










/-- Cell 0 at j = 3500: u = 0 + 3500*2 = 7000, B = 4032082, arrivals 65/168. -/
theorem cell0_arrivals :
    iter 65 4032082 = 1 ∧ iter 168 36288737 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4032082 ↔ P 36288737 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 4032082 ≠ iter k 36288737 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 3500: u = 1 + 3500*4 = 14001, B = 8064658, arrivals 93/177. -/
theorem cell1_arrivals :
    iter 93 8064658 = 1 ∧ iter 177 72581921 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8064658 ↔ P 72581921 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 176, value 2. -/
theorem cell1_meet : iter 176 8064658 = iter 176 72581921 := by
  decide +kernel
/-- Cell 2 at j = 3500: u = 7 + 3500*8 = 28007, B = 16132114, arrivals 67/151. -/
theorem cell2_arrivals :
    iter 67 16132114 = 1 ∧ iter 151 145189025 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16132114 ↔ P 145189025 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 150, value 2. -/
theorem cell2_meet : iter 150 16132114 = iter 150 145189025 := by
  decide +kernel
/-- Cell 3 at j = 3500: u = 11 + 3500*16 = 56011, B = 32262418, arrivals 182/171. -/
theorem cell3_arrivals :
    iter 182 32262418 = 1 ∧ iter 171 290361761 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 32262418 ↔ P 290361761 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 32262418 ≠ iter k 290361761 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 3500: u = 19 + 3500*32 = 112019, B = 64523026, arrivals 172/88. -/
theorem cell4_arrivals :
    iter 172 64523026 = 1 ∧ iter 88 580707233 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 64523026 ↔ P 580707233 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 171, value 2. -/
theorem cell4_meet : iter 171 64523026 = iter 171 580707233 := by
  decide +kernel
/-- Cell 5 at j = 3500: u = 3 + 3500*64 = 224003, B = 129025810, arrivals 173/173. -/
theorem cell5_arrivals :
    iter 173 129025810 = 1 ∧ iter 173 1161232289 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 129025810 ↔ P 1161232289 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 41, value 1841258. -/
theorem cell5_meet : iter 41 129025810 = iter 41 1161232289 := by
  decide +kernel
/-- Cell 6 at j = 3500: u = 99 + 3500*128 = 448099, B = 258105106, arrivals 182/128. -/
theorem cell6_arrivals :
    iter 182 258105106 = 1 ∧ iter 128 2322945953 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 258105106 ↔ P 2322945953 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 181, value 2. -/
theorem cell6_meet : iter 181 258105106 = iter 181 2322945953 := by
  decide +kernel
/-- Cell 7 at j = 3500: u = 35 + 3500*256 = 896035, B = 516116242, arrivals 156/156. -/
theorem cell7_arrivals :
    iter 156 516116242 = 1 ∧ iter 156 4645046177 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 516116242 ↔ P 4645046177 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 51669902. -/
theorem cell7_meet : iter 16 516116242 = iter 16 4645046177 := by
  decide +kernel
/-- Cell 8 at j = 3500: u = 419 + 3500*512 = 1792419, B = 1032433426, arrivals 111/111. -/
theorem cell8_arrivals :
    iter 111 1032433426 = 1 ∧ iter 111 9291900833 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1032433426 ↔ P 9291900833 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 81, value 140168. -/
theorem cell8_meet : iter 81 1032433426 = iter 81 9291900833 := by
  decide +kernel
/-- Cell 9 at j = 3500: u = 675 + 3500*1024 = 3584675, B = 2064772882, arrivals 215/177. -/
theorem cell9_arrivals :
    iter 215 2064772882 = 1 ∧ iter 177 18582955937 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2064772882 ↔ P 18582955937 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 214, value 2. -/
theorem cell9_meet : iter 214 2064772882 = iter 214 18582955937 := by
  decide +kernel
/-- Cell 10 at j = 3500: u = 163 + 3500*2048 = 7168163, B = 4128861970, arrivals 243/243. -/
theorem cell10_arrivals :
    iter 243 4128861970 = 1 ∧ iter 243 37159757729 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4128861970 ↔ P 37159757729 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 37, value 11638667. -/
theorem cell10_meet : iter 37 4128861970 = iter 37 37159757729 := by
  decide +kernel
/-- Cell 11 at j = 3500: u = 1187 + 3500*4096 = 14337187, B = 8258219794, arrivals 179/179. -/
theorem cell11_arrivals :
    iter 179 8258219794 = 1 ∧ iter 179 74323978145 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8258219794 ↔ P 74323978145 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 48, value 920693. -/
theorem cell11_meet : iter 48 8258219794 = iter 48 74323978145 := by
  decide +kernel
/-- Cell 12 at j = 3500: u = 7331 + 3500*8192 = 28679331, B = 16519294738, arrivals 161/156. -/
theorem cell12_arrivals :
    iter 161 16519294738 = 1 ∧ iter 156 148673652641 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16519294738 ↔ P 148673652641 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 16519294738 ≠ iter k 148673652641 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 3500: u = 3235 + 3500*16384 = 57347235, B = 33032007442, arrivals 219/241. -/
theorem cell13_arrivals :
    iter 219 33032007442 = 1 ∧ iter 241 297288066977 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 33032007442 ↔ P 297288066977 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 240, value 2. -/
theorem cell13_meet : iter 240 33032007442 = iter 240 297288066977 := by
  decide +kernel
/-- Cell 14 at j = 3500: u = 11427 + 3500*32768 = 114699427, B = 66066870034, arrivals 109/242. -/
theorem cell14_arrivals :
    iter 109 66066870034 = 1 ∧ iter 242 594601830305 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 66066870034 ↔ P 594601830305 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 66066870034 ≠ iter k 594601830305 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 3500: u = 27811 + 3500*131072 = 458779811, B = 264257171218, arrivals 195/222. -/
theorem cell16_arrivals :
    iter 195 264257171218 = 1 ∧ iter 222 2378314540961 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 264257171218 ↔ P 2378314540961 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 264257171218 ≠ iter k 2378314540961 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 3500: u = 224419 + 3500*262144 = 917728419, B = 528611569426, arrivals 139/177. -/
theorem cell17_arrivals :
    iter 139 528611569426 = 1 ∧ iter 177 4757504124833 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 528611569426 ↔ P 4757504124833 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 176, value 2. -/
theorem cell17_meet : iter 176 528611569426 = iter 176 4757504124833 := by
  decide +kernel
/-- Cell 18 at j = 3500: u = 93347 + 3500*524288 = 1835101347, B = 1057018375954, arrivals 289/289. -/
theorem cell18_arrivals :
    iter 289 1057018375954 = 1 ∧ iter 289 9513165383585 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1057018375954 ↔ P 9513165383585 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 166, value 32879. -/
theorem cell18_meet : iter 166 1057018375954 = iter 166 9513165383585 := by
  decide +kernel
/-- Cell 28 at j = 3500: u = 409824419 + 3500*452984832 = 1585856736419, B = 913453480177426, arrivals 340/340. -/
theorem cell28_arrivals :
    iter 340 913453480177426 = 1 ∧ iter 340 8221081321596833 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 913453480177426 ↔ P 8221081321596833 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 67, value 309685335302. -/
theorem cell28_meet : iter 67 913453480177426 = iter 67 8221081321596833 := by
  decide +kernel
/-- The 5 opposite-parity cells at j = 3500: [0, 3, 12, 14, 16]. -/
theorem never_meet_cells (k : Nat) :
    iter k 4032082 ≠ iter k 36288737 ∧
    iter k 32262418 ≠ iter k 290361761 ∧
    iter k 16519294738 ≠ iter k 148673652641 ∧
    iter k 66066870034 ≠ iter k 594601830305 ∧
    iter k 264257171218 ≠ iter k 2378314540961 :=
  ⟨cell0_never_meet k, cell3_never_meet k, cell12_never_meet k, cell14_never_meet k, cell16_never_meet k⟩

end GuardedOutstandingJ3500
