set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1241.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1241, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1241 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1241.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1241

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










/-- Cell 0 at j = 1241: u = 0 + 1241*2 = 2482, B = 1429714, arrivals 100/157. -/
theorem cell0_arrivals :
    iter 100 1429714 = 1 ∧ iter 157 12867425 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1429714 ↔ P 12867425 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 1429714 ≠ iter k 12867425 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 1241: u = 1 + 1241*4 = 4965, B = 2859922, arrivals 101/55. -/
theorem cell1_arrivals :
    iter 101 2859922 = 1 ∧ iter 55 25739297 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2859922 ↔ P 25739297 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 100, value 2. -/
theorem cell1_meet : iter 100 2859922 = iter 100 25739297 := by
  decide +kernel
/-- Cell 2 at j = 1241: u = 7 + 1241*8 = 9935, B = 5722642, arrivals 86/151. -/
theorem cell2_arrivals :
    iter 86 5722642 = 1 ∧ iter 151 51503777 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5722642 ↔ P 51503777 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 5722642 ≠ iter k 51503777 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 1241: u = 11 + 1241*16 = 19867, B = 11443474, arrivals 179/103. -/
theorem cell3_arrivals :
    iter 179 11443474 = 1 ∧ iter 103 102991265 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11443474 ↔ P 102991265 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 178, value 2. -/
theorem cell3_meet : iter 178 11443474 = iter 178 102991265 := by
  decide +kernel
/-- Cell 4 at j = 1241: u = 19 + 1241*32 = 39731, B = 22885138, arrivals 161/123. -/
theorem cell4_arrivals :
    iter 161 22885138 = 1 ∧ iter 123 205966241 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 22885138 ↔ P 205966241 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 160, value 2. -/
theorem cell4_meet : iter 160 22885138 = iter 160 205966241 := by
  decide +kernel
/-- Cell 5 at j = 1241: u = 3 + 1241*64 = 79427, B = 45750034, arrivals 162/105. -/
theorem cell5_arrivals :
    iter 162 45750034 = 1 ∧ iter 105 411750305 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 45750034 ↔ P 411750305 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 45750034 ≠ iter k 411750305 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 1241: u = 99 + 1241*128 = 158947, B = 91553554, arrivals 90/106. -/
theorem cell6_arrivals :
    iter 90 91553554 = 1 ∧ iter 106 823981985 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 91553554 ↔ P 823981985 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 105, value 2. -/
theorem cell6_meet : iter 105 91553554 = iter 105 823981985 := by
  decide +kernel
/-- Cell 7 at j = 1241: u = 35 + 1241*256 = 317731, B = 183013138, arrivals 145/145. -/
theorem cell7_arrivals :
    iter 145 183013138 = 1 ∧ iter 145 1647118241 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 183013138 ↔ P 1647118241 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 17, value 27482969. -/
theorem cell7_meet : iter 17 183013138 = iter 17 1647118241 := by
  decide +kernel
/-- Cell 8 at j = 1241: u = 419 + 1241*512 = 635811, B = 366227218, arrivals 157/108. -/
theorem cell8_arrivals :
    iter 157 366227218 = 1 ∧ iter 108 3296044961 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 366227218 ↔ P 3296044961 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 366227218 ≠ iter k 3296044961 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 1241: u = 675 + 1241*1024 = 1271459, B = 732360466, arrivals 166/109. -/
theorem cell9_arrivals :
    iter 166 732360466 = 1 ∧ iter 109 6591244193 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 732360466 ↔ P 6591244193 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 732360466 ≠ iter k 6591244193 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 1241: u = 163 + 1241*2048 = 2541731, B = 1464037138, arrivals 110/148. -/
theorem cell10_arrivals :
    iter 110 1464037138 = 1 ∧ iter 148 13176334241 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1464037138 ↔ P 13176334241 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 147, value 2. -/
theorem cell10_meet : iter 147 1464037138 = iter 147 13176334241 := by
  decide +kernel
/-- Cell 11 at j = 1241: u = 1187 + 1241*4096 = 5084323, B = 2928570130, arrivals 111/168. -/
theorem cell11_arrivals :
    iter 111 2928570130 = 1 ∧ iter 168 26357131169 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2928570130 ↔ P 26357131169 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 2928570130 ≠ iter k 26357131169 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 1241: u = 7331 + 1241*8192 = 10173603, B = 5859995410, arrivals 150/150. -/
theorem cell12_arrivals :
    iter 150 5859995410 = 1 ∧ iter 150 52739958689 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5859995410 ↔ P 52739958689 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 135, value 38. -/
theorem cell12_meet : iter 135 5859995410 = iter 135 52739958689 := by
  decide +kernel
/-- Cell 13 at j = 1241: u = 3235 + 1241*16384 = 20335779, B = 11713408786, arrivals 170/170. -/
theorem cell13_arrivals :
    iter 170 11713408786 = 1 ∧ iter 170 105420679073 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11713408786 ↔ P 105420679073 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 42, value 9286427. -/
theorem cell13_meet : iter 42 11713408786 = iter 42 105420679073 := by
  decide +kernel
/-- Cell 14 at j = 1241: u = 11427 + 1241*32768 = 40676515, B = 23429672722, arrivals 171/293. -/
theorem cell14_arrivals :
    iter 171 23429672722 = 1 ∧ iter 293 210867054497 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 23429672722 ↔ P 210867054497 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 292, value 2. -/
theorem cell14_meet : iter 292 23429672722 = iter 292 210867054497 := by
  decide +kernel
/-- Cell 16 at j = 1241: u = 27811 + 1241*131072 = 162688163, B = 93708381970, arrivals 173/173. -/
theorem cell16_arrivals :
    iter 173 93708381970 = 1 ∧ iter 173 843375437729 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 93708381970 ↔ P 843375437729 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 52, value 652961. -/
theorem cell16_meet : iter 52 93708381970 = iter 52 843375437729 := by
  decide +kernel
/-- Cell 17 at j = 1241: u = 224419 + 1241*262144 = 325545123, B = 187513990930, arrivals 117/155. -/
theorem cell17_arrivals :
    iter 117 187513990930 = 1 ∧ iter 155 1687625918369 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 187513990930 ↔ P 1687625918369 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 154, value 2. -/
theorem cell17_meet : iter 154 187513990930 = iter 154 1687625918369 := by
  decide +kernel
/-- Cell 18 at j = 1241: u = 93347 + 1241*524288 = 650734755, B = 374823218962, arrivals 137/240. -/
theorem cell18_arrivals :
    iter 137 374823218962 = 1 ∧ iter 240 3373408970657 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 374823218962 ↔ P 3373408970657 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 374823218962 ≠ iter k 3373408970657 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 1241: u = 409824419 + 1241*452984832 = 562564000931, B = 324036864536338, arrivals 237/237. -/
theorem cell28_arrivals :
    iter 237 324036864536338 = 1 ∧ iter 237 2916331780827041 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 324036864536338 ↔ P 2916331780827041 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 36, value 67660218830. -/
theorem cell28_meet : iter 36 324036864536338 = iter 36 2916331780827041 := by
  decide +kernel
/-- The 7 opposite-parity cells at j = 1241: [0, 2, 5, 8, 9, 11, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 1429714 ≠ iter k 12867425 ∧
    iter k 5722642 ≠ iter k 51503777 ∧
    iter k 45750034 ≠ iter k 411750305 ∧
    iter k 366227218 ≠ iter k 3296044961 ∧
    iter k 732360466 ≠ iter k 6591244193 ∧
    iter k 2928570130 ≠ iter k 26357131169 ∧
    iter k 374823218962 ≠ iter k 3373408970657 :=
  ⟨cell0_never_meet k, cell2_never_meet k, cell5_never_meet k, cell8_never_meet k, cell9_never_meet k, cell11_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ1241
