set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1851.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1851, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1851 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1851.  For the 4 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1851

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










/-- Cell 0 at j = 1851: u = 0 + 1851*2 = 3702, B = 2132434, arrivals 67/167. -/
theorem cell0_arrivals :
    iter 67 2132434 = 1 ∧ iter 167 19191905 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2132434 ↔ P 19191905 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 166, value 2. -/
theorem cell0_meet : iter 166 2132434 = iter 166 19191905 := by
  decide +kernel
/-- Cell 1 at j = 1851: u = 1 + 1851*4 = 7405, B = 4265362, arrivals 130/100. -/
theorem cell1_arrivals :
    iter 130 4265362 = 1 ∧ iter 100 38388257 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4265362 ↔ P 38388257 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 129, value 2. -/
theorem cell1_meet : iter 129 4265362 = iter 129 38388257 := by
  decide +kernel
/-- Cell 2 at j = 1851: u = 7 + 1851*8 = 14815, B = 8533522, arrivals 131/131. -/
theorem cell2_arrivals :
    iter 131 8533522 = 1 ∧ iter 131 76801697 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8533522 ↔ P 76801697 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 48, value 25688. -/
theorem cell2_meet : iter 48 8533522 = iter 48 76801697 := by
  decide +kernel
/-- Cell 3 at j = 1851: u = 11 + 1851*16 = 29627, B = 17065234, arrivals 70/70. -/
theorem cell3_arrivals :
    iter 70 17065234 = 1 ∧ iter 70 153587105 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17065234 ↔ P 153587105 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 24, value 1621694. -/
theorem cell3_meet : iter 24 17065234 = iter 24 153587105 := by
  decide +kernel
/-- Cell 4 at j = 1851: u = 19 + 1851*32 = 59251, B = 34128658, arrivals 71/144. -/
theorem cell4_arrivals :
    iter 71 34128658 = 1 ∧ iter 144 307157921 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 34128658 ↔ P 307157921 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 34128658 ≠ iter k 307157921 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 1851: u = 3 + 1851*64 = 118467, B = 68237074, arrivals 123/115. -/
theorem cell5_arrivals :
    iter 123 68237074 = 1 ∧ iter 115 614133665 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 68237074 ↔ P 614133665 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 122, value 2. -/
theorem cell5_meet : iter 122 68237074 = iter 122 614133665 := by
  decide +kernel
/-- Cell 6 at j = 1851: u = 99 + 1851*128 = 237027, B = 136527634, arrivals 143/105. -/
theorem cell6_arrivals :
    iter 143 136527634 = 1 ∧ iter 105 1228748705 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 136527634 ↔ P 1228748705 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 142, value 2. -/
theorem cell6_meet : iter 142 136527634 = iter 142 1228748705 := by
  decide +kernel
/-- Cell 7 at j = 1851: u = 35 + 1851*256 = 473891, B = 272961298, arrivals 155/155. -/
theorem cell7_arrivals :
    iter 155 272961298 = 1 ∧ iter 155 2456651681 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 272961298 ↔ P 2456651681 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 45, value 2191097. -/
theorem cell7_meet : iter 45 272961298 = iter 45 2456651681 := by
  decide +kernel
/-- Cell 8 at j = 1851: u = 419 + 1851*512 = 948131, B = 546123538, arrivals 99/99. -/
theorem cell8_arrivals :
    iter 99 546123538 = 1 ∧ iter 99 4915111841 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 546123538 ↔ P 4915111841 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 53, value 51374. -/
theorem cell8_meet : iter 53 546123538 = iter 53 4915111841 := by
  decide +kernel
/-- Cell 9 at j = 1851: u = 675 + 1851*1024 = 1896099, B = 1092153106, arrivals 146/157. -/
theorem cell9_arrivals :
    iter 146 1092153106 = 1 ∧ iter 157 9829377953 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1092153106 ↔ P 9829377953 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 1092153106 ≠ iter k 9829377953 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 1851: u = 163 + 1851*2048 = 3791011, B = 2183622418, arrivals 82/215. -/
theorem cell10_arrivals :
    iter 82 2183622418 = 1 ∧ iter 215 19652601761 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2183622418 ↔ P 19652601761 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 2183622418 ≠ iter k 19652601761 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 1851: u = 1187 + 1851*4096 = 7582883, B = 4367740690, arrivals 129/186. -/
theorem cell11_arrivals :
    iter 129 4367740690 = 1 ∧ iter 186 39309666209 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4367740690 ↔ P 39309666209 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 4367740690 ≠ iter k 39309666209 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 1851: u = 7331 + 1851*8192 = 15170723, B = 8738336530, arrivals 179/187. -/
theorem cell12_arrivals :
    iter 179 8738336530 = 1 ∧ iter 187 78645028769 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8738336530 ↔ P 78645028769 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 186, value 2. -/
theorem cell12_meet : iter 186 8738336530 = iter 186 78645028769 := by
  decide +kernel
/-- Cell 13 at j = 1851: u = 3235 + 1851*16384 = 30330019, B = 17470091026, arrivals 115/115. -/
theorem cell13_arrivals :
    iter 115 17470091026 = 1 ∧ iter 115 157230819233 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17470091026 ↔ P 157230819233 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 42, value 41551022. -/
theorem cell13_meet : iter 42 17470091026 = iter 42 157230819233 := by
  decide +kernel
/-- Cell 14 at j = 1851: u = 11427 + 1851*32768 = 60664995, B = 34943037202, arrivals 116/154. -/
theorem cell14_arrivals :
    iter 116 34943037202 = 1 ∧ iter 154 314487334817 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 34943037202 ↔ P 314487334817 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 153, value 2. -/
theorem cell14_meet : iter 153 34943037202 = iter 153 314487334817 := by
  decide +kernel
/-- Cell 16 at j = 1851: u = 27811 + 1851*131072 = 242642083, B = 139761839890, arrivals 115/115. -/
theorem cell16_arrivals :
    iter 115 139761839890 = 1 ∧ iter 115 1257856559009 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 139761839890 ↔ P 1257856559009 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 28, value 276696578. -/
theorem cell16_meet : iter 28 139761839890 = iter 28 1257856559009 := by
  decide +kernel
/-- Cell 17 at j = 1851: u = 224419 + 1851*262144 = 485452963, B = 279620906770, arrivals 257/135. -/
theorem cell17_arrivals :
    iter 257 279620906770 = 1 ∧ iter 135 2516588160929 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 279620906770 ↔ P 2516588160929 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 256, value 2. -/
theorem cell17_meet : iter 256 279620906770 = iter 256 2516588160929 := by
  decide +kernel
/-- Cell 18 at j = 1851: u = 93347 + 1851*524288 = 970550435, B = 559037050642, arrivals 136/120. -/
theorem cell18_arrivals :
    iter 136 559037050642 = 1 ∧ iter 120 5031333455777 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 559037050642 ↔ P 5031333455777 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 135, value 2. -/
theorem cell18_meet : iter 135 559037050642 = iter 135 5031333455777 := by
  decide +kernel
/-- Cell 28 at j = 1851: u = 409824419 + 1851*452984832 = 838884748451, B = 483197615107858, arrivals 301/301. -/
theorem cell28_arrivals :
    iter 301 483197615107858 = 1 ∧ iter 301 4348778535970721 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 483197615107858 ↔ P 4348778535970721 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 165, value 123698. -/
theorem cell28_meet : iter 165 483197615107858 = iter 165 4348778535970721 := by
  decide +kernel
/-- The 4 opposite-parity cells at j = 1851: [4, 9, 10, 11]. -/
theorem never_meet_cells (k : Nat) :
    iter k 34128658 ≠ iter k 307157921 ∧
    iter k 1092153106 ≠ iter k 9829377953 ∧
    iter k 2183622418 ≠ iter k 19652601761 ∧
    iter k 4367740690 ≠ iter k 39309666209 :=
  ⟨cell4_never_meet k, cell9_never_meet k, cell10_never_meet k, cell11_never_meet k⟩

end GuardedOutstandingJ1851
