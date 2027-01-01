set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2714.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2714, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2714 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2714.  For the 10 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2714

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










/-- Cell 0 at j = 2714: u = 0 + 2714*2 = 5428, B = 3126610, arrivals 104/104. -/
theorem cell0_arrivals :
    iter 104 3126610 = 1 ∧ iter 104 28139489 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3126610 ↔ P 28139489 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 48, value 254117. -/
theorem cell0_meet : iter 48 3126610 = iter 48 28139489 := by
  decide +kernel
/-- Cell 1 at j = 2714: u = 1 + 2714*4 = 10857, B = 6253714, arrivals 75/75. -/
theorem cell1_arrivals :
    iter 75 6253714 = 1 ∧ iter 75 56283425 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6253714 ↔ P 56283425 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 58, value 497. -/
theorem cell1_meet : iter 58 6253714 = iter 58 56283425 := by
  decide +kernel
/-- Cell 2 at j = 2714: u = 7 + 2714*8 = 21719, B = 12510226, arrivals 149/176. -/
theorem cell2_arrivals :
    iter 149 12510226 = 1 ∧ iter 176 112592033 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12510226 ↔ P 112592033 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 12510226 ≠ iter k 112592033 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 2714: u = 11 + 2714*16 = 43435, B = 25018642, arrivals 123/139. -/
theorem cell3_arrivals :
    iter 123 25018642 = 1 ∧ iter 139 225167777 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 25018642 ↔ P 225167777 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 138, value 2. -/
theorem cell3_meet : iter 138 25018642 = iter 138 225167777 := by
  decide +kernel
/-- Cell 4 at j = 2714: u = 19 + 2714*32 = 86867, B = 50035474, arrivals 132/197. -/
theorem cell4_arrivals :
    iter 132 50035474 = 1 ∧ iter 197 450319265 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 50035474 ↔ P 450319265 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 50035474 ≠ iter k 450319265 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 2714: u = 3 + 2714*64 = 173699, B = 100050706, arrivals 274/79. -/
theorem cell5_arrivals :
    iter 274 100050706 = 1 ∧ iter 79 900456353 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 100050706 ↔ P 900456353 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 100050706 ≠ iter k 900456353 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 2714: u = 99 + 2714*128 = 347491, B = 200154898, arrivals 142/142. -/
theorem cell6_arrivals :
    iter 142 200154898 = 1 ∧ iter 142 1801394081 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 200154898 ↔ P 1801394081 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 120, value 173. -/
theorem cell6_meet : iter 120 200154898 = iter 120 1801394081 := by
  decide +kernel
/-- Cell 7 at j = 2714: u = 35 + 2714*256 = 694819, B = 400215826, arrivals 81/81. -/
theorem cell7_arrivals :
    iter 81 400215826 = 1 ∧ iter 81 3601942433 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 400215826 ↔ P 3601942433 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 42, value 951878. -/
theorem cell7_meet : iter 42 400215826 = iter 42 3601942433 := by
  decide +kernel
/-- Cell 8 at j = 2714: u = 419 + 2714*512 = 1389987, B = 800632594, arrivals 155/136. -/
theorem cell8_arrivals :
    iter 155 800632594 = 1 ∧ iter 136 7205693345 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 800632594 ↔ P 7205693345 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 800632594 ≠ iter k 7205693345 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 2714: u = 675 + 2714*1024 = 2779811, B = 1601171218, arrivals 137/137. -/
theorem cell9_arrivals :
    iter 137 1601171218 = 1 ∧ iter 137 14410540961 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1601171218 ↔ P 14410540961 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 92, value 25796. -/
theorem cell9_meet : iter 92 1601171218 = iter 92 14410540961 := by
  decide +kernel
/-- Cell 10 at j = 2714: u = 163 + 2714*2048 = 5558435, B = 3201658642, arrivals 146/130. -/
theorem cell10_arrivals :
    iter 146 3201658642 = 1 ∧ iter 130 28814927777 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3201658642 ↔ P 28814927777 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 145, value 2. -/
theorem cell10_meet : iter 145 3201658642 = iter 145 28814927777 := by
  decide +kernel
/-- Cell 11 at j = 2714: u = 1187 + 2714*4096 = 11117731, B = 6403813138, arrivals 147/212. -/
theorem cell11_arrivals :
    iter 147 6403813138 = 1 ∧ iter 212 57634318241 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6403813138 ↔ P 57634318241 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 6403813138 ≠ iter k 57634318241 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 2714: u = 7331 + 2714*8192 = 22240419, B = 12810481426, arrivals 86/148. -/
theorem cell12_arrivals :
    iter 86 12810481426 = 1 ∧ iter 148 115294332833 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12810481426 ↔ P 115294332833 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 147, value 2. -/
theorem cell12_meet : iter 147 12810481426 = iter 147 115294332833 := by
  decide +kernel
/-- Cell 13 at j = 2714: u = 3235 + 2714*16384 = 44469411, B = 25614380818, arrivals 214/217. -/
theorem cell13_arrivals :
    iter 214 25614380818 = 1 ∧ iter 217 230529427361 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 25614380818 ↔ P 230529427361 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 25614380818 ≠ iter k 230529427361 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 2714: u = 11427 + 2714*32768 = 88943779, B = 51231616786, arrivals 142/207. -/
theorem cell14_arrivals :
    iter 142 51231616786 = 1 ∧ iter 207 461084551073 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 51231616786 ↔ P 461084551073 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 51231616786 ≠ iter k 461084551073 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 2714: u = 27811 + 2714*131072 = 355757219, B = 204916158226, arrivals 152/163. -/
theorem cell16_arrivals :
    iter 152 204916158226 = 1 ∧ iter 163 1844245424033 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 204916158226 ↔ P 1844245424033 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 204916158226 ≠ iter k 1844245424033 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 2714: u = 224419 + 2714*262144 = 711683235, B = 409929543442, arrivals 229/229. -/
theorem cell17_arrivals :
    iter 229 409929543442 = 1 ∧ iter 229 3689365890977 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 409929543442 ↔ P 3689365890977 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 96, value 3714437. -/
theorem cell17_meet : iter 96 409929543442 = iter 96 3689365890977 := by
  decide +kernel
/-- Cell 18 at j = 2714: u = 93347 + 2714*524288 = 1423010979, B = 819654323986, arrivals 173/154. -/
theorem cell18_arrivals :
    iter 173 819654323986 = 1 ∧ iter 154 7376888915873 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 819654323986 ↔ P 7376888915873 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 819654323986 ≠ iter k 7376888915873 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 2714: u = 409824419 + 2714*452984832 = 1229810658467, B = 708370939277074, arrivals 254/197. -/
theorem cell28_arrivals :
    iter 254 708370939277074 = 1 ∧ iter 197 6375338453493665 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 708370939277074 ↔ P 6375338453493665 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 708370939277074 ≠ iter k 6375338453493665 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 10 opposite-parity cells at j = 2714: [2, 4, 5, 8, 11, 13, 14, 16, 18, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 12510226 ≠ iter k 112592033 ∧
    iter k 50035474 ≠ iter k 450319265 ∧
    iter k 100050706 ≠ iter k 900456353 ∧
    iter k 800632594 ≠ iter k 7205693345 ∧
    iter k 6403813138 ≠ iter k 57634318241 ∧
    iter k 25614380818 ≠ iter k 230529427361 ∧
    iter k 51231616786 ≠ iter k 461084551073 ∧
    iter k 204916158226 ≠ iter k 1844245424033 ∧
    iter k 819654323986 ≠ iter k 7376888915873 ∧
    iter k 708370939277074 ≠ iter k 6375338453493665 :=
  ⟨cell2_never_meet k, cell4_never_meet k, cell5_never_meet k, cell8_never_meet k, cell11_never_meet k, cell13_never_meet k, cell14_never_meet k, cell16_never_meet k, cell18_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ2714
