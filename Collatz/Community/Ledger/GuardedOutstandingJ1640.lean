set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1640.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1640, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1640 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1640.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1640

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










/-- Cell 0 at j = 1640: u = 0 + 1640*2 = 3280, B = 1889362, arrivals 178/94. -/
theorem cell0_arrivals :
    iter 178 1889362 = 1 ∧ iter 94 17004257 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1889362 ↔ P 17004257 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 177, value 2. -/
theorem cell0_meet : iter 177 1889362 = iter 177 17004257 := by
  decide +kernel
/-- Cell 1 at j = 1640: u = 1 + 1640*4 = 6561, B = 3779218, arrivals 95/114. -/
theorem cell1_arrivals :
    iter 95 3779218 = 1 ∧ iter 114 34012961 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3779218 ↔ P 34012961 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 3779218 ≠ iter k 34012961 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 1640: u = 7 + 1640*8 = 13127, B = 7561234, arrivals 180/180. -/
theorem cell2_arrivals :
    iter 180 7561234 = 1 ∧ iter 180 68051105 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7561234 ↔ P 68051105 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 95, value 1235. -/
theorem cell2_meet : iter 95 7561234 = iter 95 68051105 := by
  decide +kernel
/-- Cell 3 at j = 1640: u = 11 + 1640*16 = 26251, B = 15120658, arrivals 227/162. -/
theorem cell3_arrivals :
    iter 227 15120658 = 1 ∧ iter 162 136085921 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15120658 ↔ P 136085921 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 15120658 ≠ iter k 136085921 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 1640: u = 19 + 1640*32 = 52499, B = 30239506, arrivals 163/144. -/
theorem cell4_arrivals :
    iter 163 30239506 = 1 ∧ iter 144 272155553 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 30239506 ↔ P 272155553 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 30239506 ≠ iter k 272155553 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 1640: u = 3 + 1640*64 = 104963, B = 60458770, arrivals 107/145. -/
theorem cell5_arrivals :
    iter 107 60458770 = 1 ∧ iter 145 544128929 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 60458770 ↔ P 544128929 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 144, value 2. -/
theorem cell5_meet : iter 144 60458770 = iter 144 544128929 := by
  decide +kernel
/-- Cell 6 at j = 1640: u = 99 + 1640*128 = 210019, B = 120971026, arrivals 81/184. -/
theorem cell6_arrivals :
    iter 81 120971026 = 1 ∧ iter 184 1088739233 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 120971026 ↔ P 1088739233 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 120971026 ≠ iter k 1088739233 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 1640: u = 35 + 1640*256 = 419875, B = 241848082, arrivals 158/158. -/
theorem cell7_arrivals :
    iter 158 241848082 = 1 ∧ iter 158 2176632737 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 241848082 ↔ P 2176632737 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 24212117. -/
theorem cell7_meet : iter 16 241848082 = iter 16 2176632737 := by
  decide +kernel
/-- Cell 8 at j = 1640: u = 419 + 1640*512 = 840099, B = 483897106, arrivals 110/110. -/
theorem cell8_arrivals :
    iter 110 483897106 = 1 ∧ iter 110 4355073953 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 483897106 ↔ P 4355073953 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 18, value 36333263. -/
theorem cell8_meet : iter 18 483897106 = iter 18 4355073953 := by
  decide +kernel
/-- Cell 9 at j = 1640: u = 675 + 1640*1024 = 1680035, B = 967700242, arrivals 141/187. -/
theorem cell9_arrivals :
    iter 141 967700242 = 1 ∧ iter 187 8709302177 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 967700242 ↔ P 8709302177 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 186, value 2. -/
theorem cell9_meet : iter 186 967700242 = iter 186 8709302177 := by
  decide +kernel
/-- Cell 10 at j = 1640: u = 163 + 1640*2048 = 3358883, B = 1934716690, arrivals 112/142. -/
theorem cell10_arrivals :
    iter 112 1934716690 = 1 ∧ iter 142 17412450209 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1934716690 ↔ P 17412450209 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 141, value 2. -/
theorem cell10_meet : iter 141 1934716690 = iter 141 17412450209 := by
  decide +kernel
/-- Cell 11 at j = 1640: u = 1187 + 1640*4096 = 6718627, B = 3869929234, arrivals 170/181. -/
theorem cell11_arrivals :
    iter 170 3869929234 = 1 ∧ iter 181 34829363105 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3869929234 ↔ P 34829363105 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 3869929234 ≠ iter k 34829363105 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 1640: u = 7331 + 1640*8192 = 13442211, B = 7742713618, arrivals 87/166. -/
theorem cell12_arrivals :
    iter 87 7742713618 = 1 ∧ iter 166 69684422561 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7742713618 ↔ P 69684422561 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 7742713618 ≠ iter k 69684422561 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 1640: u = 3235 + 1640*16384 = 26872995, B = 15478845202, arrivals 153/167. -/
theorem cell13_arrivals :
    iter 153 15478845202 = 1 ∧ iter 167 139309606817 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15478845202 ↔ P 139309606817 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 166, value 2. -/
theorem cell13_meet : iter 166 15478845202 = iter 166 139309606817 := by
  decide +kernel
/-- Cell 14 at j = 1640: u = 11427 + 1640*32768 = 53750947, B = 30960545554, arrivals 89/184. -/
theorem cell14_arrivals :
    iter 89 30960545554 = 1 ∧ iter 184 278644909985 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 30960545554 ↔ P 278644909985 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 30960545554 ≠ iter k 278644909985 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 1640: u = 27811 + 1640*131072 = 214985891, B = 123831873298, arrivals 118/167. -/
theorem cell16_arrivals :
    iter 118 123831873298 = 1 ∧ iter 167 1114486859681 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 123831873298 ↔ P 1114486859681 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 123831873298 ≠ iter k 1114486859681 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 1640: u = 224419 + 1640*262144 = 430140579, B = 247760973586, arrivals 157/171. -/
theorem cell17_arrivals :
    iter 157 247760973586 = 1 ∧ iter 171 2229848762273 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 247760973586 ↔ P 2229848762273 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 170, value 2. -/
theorem cell17_meet : iter 170 247760973586 = iter 170 2229848762273 := by
  decide +kernel
/-- Cell 18 at j = 1640: u = 93347 + 1640*524288 = 859925667, B = 495317184274, arrivals 177/177. -/
theorem cell18_arrivals :
    iter 177 495317184274 = 1 ∧ iter 177 4457854658465 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 495317184274 ↔ P 4457854658465 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 36, value 103424249. -/
theorem cell18_meet : iter 36 495317184274 = iter 36 4457854658465 := by
  decide +kernel
/-- Cell 28 at j = 1640: u = 409824419 + 1640*452984832 = 743304948899, B = 428143650565906, arrivals 239/239. -/
theorem cell28_arrivals :
    iter 239 428143650565906 = 1 ∧ iter 239 3853292855093153 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 428143650565906 ↔ P 3853292855093153 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 56, value 15102970472. -/
theorem cell28_meet : iter 56 428143650565906 = iter 56 3853292855093153 := by
  decide +kernel
/-- The 8 opposite-parity cells at j = 1640: [1, 3, 4, 6, 11, 12, 14, 16]. -/
theorem never_meet_cells (k : Nat) :
    iter k 3779218 ≠ iter k 34012961 ∧
    iter k 15120658 ≠ iter k 136085921 ∧
    iter k 30239506 ≠ iter k 272155553 ∧
    iter k 120971026 ≠ iter k 1088739233 ∧
    iter k 3869929234 ≠ iter k 34829363105 ∧
    iter k 7742713618 ≠ iter k 69684422561 ∧
    iter k 30960545554 ≠ iter k 278644909985 ∧
    iter k 123831873298 ≠ iter k 1114486859681 :=
  ⟨cell1_never_meet k, cell3_never_meet k, cell4_never_meet k, cell6_never_meet k, cell11_never_meet k, cell12_never_meet k, cell14_never_meet k, cell16_never_meet k⟩

end GuardedOutstandingJ1640
