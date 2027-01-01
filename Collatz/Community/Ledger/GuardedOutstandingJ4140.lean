set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 4140.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 4140, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 4140 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 4140.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ4140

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










/-- Cell 0 at j = 4140: u = 0 + 4140*2 = 8280, B = 4769362, arrivals 97/173. -/
theorem cell0_arrivals :
    iter 97 4769362 = 1 ∧ iter 173 42924257 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4769362 ↔ P 42924257 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 172, value 2. -/
theorem cell0_meet : iter 172 4769362 = iter 172 42924257 := by
  decide +kernel
/-- Cell 1 at j = 4140: u = 1 + 4140*4 = 16561, B = 9539218, arrivals 98/155. -/
theorem cell1_arrivals :
    iter 98 9539218 = 1 ∧ iter 155 85852961 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9539218 ↔ P 85852961 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 9539218 ≠ iter k 85852961 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 4140: u = 7 + 4140*8 = 33127, B = 19081234, arrivals 72/175. -/
theorem cell2_arrivals :
    iter 72 19081234 = 1 ∧ iter 175 171731105 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19081234 ↔ P 171731105 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 19081234 ≠ iter k 171731105 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 4140: u = 11 + 4140*16 = 66251, B = 38160658, arrivals 100/176. -/
theorem cell3_arrivals :
    iter 100 38160658 = 1 ∧ iter 176 343445921 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 38160658 ↔ P 343445921 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 175, value 2. -/
theorem cell3_meet : iter 175 38160658 = iter 175 343445921 := by
  decide +kernel
/-- Cell 4 at j = 4140: u = 19 + 4140*32 = 132499, B = 76319506, arrivals 131/131. -/
theorem cell4_arrivals :
    iter 131 76319506 = 1 ∧ iter 131 686875553 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 76319506 ↔ P 686875553 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 52, value 43076. -/
theorem cell4_meet : iter 52 76319506 = iter 52 686875553 := by
  decide +kernel
/-- Cell 5 at j = 4140: u = 3 + 4140*64 = 264963, B = 152618770, arrivals 121/102. -/
theorem cell5_arrivals :
    iter 121 152618770 = 1 ∧ iter 102 1373568929 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 152618770 ↔ P 1373568929 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 152618770 ≠ iter k 1373568929 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 4140: u = 99 + 4140*128 = 530019, B = 305291026, arrivals 76/76. -/
theorem cell6_arrivals :
    iter 76 305291026 = 1 ∧ iter 76 2747619233 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 305291026 ↔ P 2747619233 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 21, value 25788017. -/
theorem cell6_meet : iter 21 305291026 = iter 21 2747619233 := by
  decide +kernel
/-- Cell 7 at j = 4140: u = 35 + 4140*256 = 1059875, B = 610488082, arrivals 123/123. -/
theorem cell7_arrivals :
    iter 123 610488082 = 1 ∧ iter 123 5494392737 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 610488082 ↔ P 5494392737 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 61117742. -/
theorem cell7_meet : iter 16 610488082 = iter 16 5494392737 := by
  decide +kernel
/-- Cell 8 at j = 4140: u = 419 + 4140*512 = 2120099, B = 1221177106, arrivals 108/108. -/
theorem cell8_arrivals :
    iter 108 1221177106 = 1 ∧ iter 108 10990593953 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1221177106 ↔ P 10990593953 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 45, value 1089173. -/
theorem cell8_meet : iter 45 1221177106 = iter 45 10990593953 := by
  decide +kernel
/-- Cell 9 at j = 4140: u = 675 + 4140*1024 = 4240035, B = 2442260242, arrivals 106/163. -/
theorem cell9_arrivals :
    iter 106 2442260242 = 1 ∧ iter 163 21980342177 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2442260242 ↔ P 21980342177 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 2442260242 ≠ iter k 21980342177 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 4140: u = 163 + 4140*2048 = 8478883, B = 4883836690, arrivals 110/110. -/
theorem cell10_arrivals :
    iter 110 4883836690 = 1 ∧ iter 110 43954530209 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4883836690 ↔ P 43954530209 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 67, value 61325. -/
theorem cell10_meet : iter 67 4883836690 = iter 67 43954530209 := by
  decide +kernel
/-- Cell 11 at j = 4140: u = 1187 + 4140*4096 = 16958627, B = 9768169234, arrivals 127/127. -/
theorem cell11_arrivals :
    iter 127 9768169234 = 1 ∧ iter 127 87913523105 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9768169234 ↔ P 87913523105 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 39, value 20651294. -/
theorem cell11_meet : iter 39 9768169234 = iter 39 87913523105 := by
  decide +kernel
/-- Cell 12 at j = 4140: u = 7331 + 4140*8192 = 33922211, B = 19539193618, arrivals 166/166. -/
theorem cell12_arrivals :
    iter 166 19539193618 = 1 ∧ iter 166 175852742561 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19539193618 ↔ P 175852742561 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 70, value 276014. -/
theorem cell12_meet : iter 70 19539193618 = iter 70 175852742561 := by
  decide +kernel
/-- Cell 13 at j = 4140: u = 3235 + 4140*16384 = 67832995, B = 39071805202, arrivals 113/186. -/
theorem cell13_arrivals :
    iter 113 39071805202 = 1 ∧ iter 186 351646246817 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 39071805202 ↔ P 351646246817 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 39071805202 ≠ iter k 351646246817 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 4140: u = 11427 + 4140*32768 = 135670947, B = 78146465554, arrivals 247/187. -/
theorem cell14_arrivals :
    iter 247 78146465554 = 1 ∧ iter 187 703318189985 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 78146465554 ↔ P 703318189985 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 246, value 2. -/
theorem cell14_meet : iter 246 78146465554 = iter 246 703318189985 := by
  decide +kernel
/-- Cell 16 at j = 4140: u = 27811 + 4140*131072 = 542665891, B = 312575553298, arrivals 181/181. -/
theorem cell16_arrivals :
    iter 181 312575553298 = 1 ∧ iter 181 2813179979681 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 312575553298 ↔ P 2813179979681 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 44, value 557574374. -/
theorem cell16_meet : iter 44 312575553298 = iter 44 2813179979681 := by
  decide +kernel
/-- Cell 17 at j = 4140: u = 224419 + 4140*262144 = 1085500579, B = 625248333586, arrivals 117/274. -/
theorem cell17_arrivals :
    iter 117 625248333586 = 1 ∧ iter 274 5627235002273 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 625248333586 ↔ P 5627235002273 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 625248333586 ≠ iter k 5627235002273 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 4140: u = 93347 + 4140*524288 = 2170645667, B = 1250291904274, arrivals 256/256. -/
theorem cell18_arrivals :
    iter 256 1250291904274 = 1 ∧ iter 256 11252627138465 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1250291904274 ↔ P 11252627138465 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 83, value 42436127. -/
theorem cell18_meet : iter 83 1250291904274 = iter 83 11252627138465 := by
  decide +kernel
/-- Cell 28 at j = 4140: u = 409824419 + 4140*452984832 = 1875767028899, B = 1080441808645906, arrivals 261/291. -/
theorem cell28_arrivals :
    iter 261 1080441808645906 = 1 ∧ iter 291 9723976277813153 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1080441808645906 ↔ P 9723976277813153 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 290, value 2. -/
theorem cell28_meet : iter 290 1080441808645906 = iter 290 9723976277813153 := by
  decide +kernel
/-- The 6 opposite-parity cells at j = 4140: [1, 2, 5, 9, 13, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 9539218 ≠ iter k 85852961 ∧
    iter k 19081234 ≠ iter k 171731105 ∧
    iter k 152618770 ≠ iter k 1373568929 ∧
    iter k 2442260242 ≠ iter k 21980342177 ∧
    iter k 39071805202 ≠ iter k 351646246817 ∧
    iter k 625248333586 ≠ iter k 5627235002273 :=
  ⟨cell1_never_meet k, cell2_never_meet k, cell5_never_meet k, cell9_never_meet k, cell13_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ4140
