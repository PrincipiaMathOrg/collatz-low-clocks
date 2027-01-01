set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3363.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3363, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3363 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3363.  For the 4 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3363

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










/-- Cell 0 at j = 3363: u = 0 + 3363*2 = 6726, B = 3874258, arrivals 206/76. -/
theorem cell0_arrivals :
    iter 206 3874258 = 1 ∧ iter 76 34868321 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3874258 ↔ P 34868321 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 205, value 2. -/
theorem cell0_meet : iter 205 3874258 = iter 205 34868321 := by
  decide +kernel
/-- Cell 1 at j = 3363: u = 1 + 3363*4 = 13453, B = 7749010, arrivals 115/115. -/
theorem cell1_arrivals :
    iter 115 7749010 = 1 ∧ iter 115 69741089 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7749010 ↔ P 69741089 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 52, value 1460. -/
theorem cell1_meet : iter 52 7749010 = iter 52 69741089 := by
  decide +kernel
/-- Cell 2 at j = 3363: u = 7 + 3363*8 = 26911, B = 15500818, arrivals 116/105. -/
theorem cell2_arrivals :
    iter 116 15500818 = 1 ∧ iter 105 139507361 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15500818 ↔ P 139507361 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 15500818 ≠ iter k 139507361 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 3363: u = 11 + 3363*16 = 53819, B = 30999826, arrivals 106/106. -/
theorem cell3_arrivals :
    iter 106 30999826 = 1 ∧ iter 106 278998433 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 30999826 ↔ P 278998433 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 58, value 7382. -/
theorem cell3_meet : iter 58 30999826 = iter 58 278998433 := by
  decide +kernel
/-- Cell 4 at j = 3363: u = 19 + 3363*32 = 107635, B = 61997842, arrivals 107/107. -/
theorem cell4_arrivals :
    iter 107 61997842 = 1 ∧ iter 107 557980577 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 61997842 ↔ P 557980577 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 37, value 174764. -/
theorem cell4_meet : iter 37 61997842 = iter 37 557980577 := by
  decide +kernel
/-- Cell 5 at j = 3363: u = 3 + 3363*64 = 215235, B = 123975442, arrivals 146/146. -/
theorem cell5_arrivals :
    iter 146 123975442 = 1 ∧ iter 146 1115778977 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 123975442 ↔ P 1115778977 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 69, value 31529. -/
theorem cell5_meet : iter 69 123975442 = iter 69 1115778977 := by
  decide +kernel
/-- Cell 6 at j = 3363: u = 99 + 3363*128 = 430563, B = 248004370, arrivals 185/109. -/
theorem cell6_arrivals :
    iter 185 248004370 = 1 ∧ iter 109 2232039329 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 248004370 ↔ P 2232039329 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 184, value 2. -/
theorem cell6_meet : iter 184 248004370 = iter 184 2232039329 := by
  decide +kernel
/-- Cell 7 at j = 3363: u = 35 + 3363*256 = 860963, B = 495914770, arrivals 186/148. -/
theorem cell7_arrivals :
    iter 186 495914770 = 1 ∧ iter 148 4463232929 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 495914770 ↔ P 4463232929 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 185, value 2. -/
theorem cell7_meet : iter 185 495914770 = iter 185 4463232929 := by
  decide +kernel
/-- Cell 8 at j = 3363: u = 419 + 3363*512 = 1722275, B = 992030482, arrivals 187/187. -/
theorem cell8_arrivals :
    iter 187 992030482 = 1 ∧ iter 187 8928274337 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 992030482 ↔ P 8928274337 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 181, value 20. -/
theorem cell8_meet : iter 181 992030482 = iter 181 8928274337 := by
  decide +kernel
/-- Cell 9 at j = 3363: u = 675 + 3363*1024 = 3444387, B = 1983966994, arrivals 85/188. -/
theorem cell9_arrivals :
    iter 85 1983966994 = 1 ∧ iter 188 17855702945 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1983966994 ↔ P 17855702945 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 1983966994 ≠ iter k 17855702945 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 3363: u = 163 + 3363*2048 = 6887587, B = 3967250194, arrivals 162/216. -/
theorem cell10_arrivals :
    iter 162 3967250194 = 1 ∧ iter 216 35705251745 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3967250194 ↔ P 35705251745 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 215, value 2. -/
theorem cell10_meet : iter 215 3967250194 = iter 215 35705251745 := by
  decide +kernel
/-- Cell 11 at j = 3363: u = 1187 + 3363*4096 = 13776035, B = 7934996242, arrivals 160/209. -/
theorem cell11_arrivals :
    iter 160 7934996242 = 1 ∧ iter 209 71414966177 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7934996242 ↔ P 71414966177 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 7934996242 ≠ iter k 71414966177 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 3363: u = 7331 + 3363*8192 = 27557027, B = 15872847634, arrivals 153/313. -/
theorem cell12_arrivals :
    iter 153 15872847634 = 1 ∧ iter 313 142855628705 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15872847634 ↔ P 142855628705 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 312, value 2. -/
theorem cell12_meet : iter 312 15872847634 = iter 312 142855628705 := by
  decide +kernel
/-- Cell 13 at j = 3363: u = 3235 + 3363*16384 = 55102627, B = 31739113234, arrivals 135/219. -/
theorem cell13_arrivals :
    iter 135 31739113234 = 1 ∧ iter 219 285652019105 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 31739113234 ↔ P 285652019105 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 218, value 2. -/
theorem cell13_meet : iter 218 31739113234 = iter 218 285652019105 := by
  decide +kernel
/-- Cell 14 at j = 3363: u = 11427 + 3363*32768 = 110210211, B = 63481081618, arrivals 136/166. -/
theorem cell14_arrivals :
    iter 136 63481081618 = 1 ∧ iter 166 571329734561 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 63481081618 ↔ P 571329734561 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 165, value 2. -/
theorem cell14_meet : iter 165 63481081618 = iter 165 571329734561 := by
  decide +kernel
/-- Cell 16 at j = 3363: u = 27811 + 3363*131072 = 440822947, B = 253914017554, arrivals 157/157. -/
theorem cell16_arrivals :
    iter 157 253914017554 = 1 ∧ iter 157 2285226157985 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 253914017554 ↔ P 2285226157985 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 29, value 754037795. -/
theorem cell16_meet : iter 29 253914017554 = iter 29 2285226157985 := by
  decide +kernel
/-- Cell 17 at j = 3363: u = 224419 + 3363*262144 = 881814691, B = 507925262098, arrivals 120/204. -/
theorem cell17_arrivals :
    iter 120 507925262098 = 1 ∧ iter 204 4571327358881 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 507925262098 ↔ P 4571327358881 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 203, value 2. -/
theorem cell17_meet : iter 203 507925262098 = iter 203 4571327358881 := by
  decide +kernel
/-- Cell 18 at j = 3363: u = 93347 + 3363*524288 = 1763273891, B = 1015645761298, arrivals 140/167. -/
theorem cell18_arrivals :
    iter 140 1015645761298 = 1 ∧ iter 167 9140811851681 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1015645761298 ↔ P 9140811851681 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 1015645761298 ≠ iter k 9140811851681 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 3363: u = 409824419 + 3363*452984832 = 1523797814435, B = 877707541114642, arrivals 172/210. -/
theorem cell28_arrivals :
    iter 172 877707541114642 = 1 ∧ iter 210 7899367870031777 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 877707541114642 ↔ P 7899367870031777 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 209, value 2. -/
theorem cell28_meet : iter 209 877707541114642 = iter 209 7899367870031777 := by
  decide +kernel
/-- The 4 opposite-parity cells at j = 3363: [2, 9, 11, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 15500818 ≠ iter k 139507361 ∧
    iter k 1983966994 ≠ iter k 17855702945 ∧
    iter k 7934996242 ≠ iter k 71414966177 ∧
    iter k 1015645761298 ≠ iter k 9140811851681 :=
  ⟨cell2_never_meet k, cell9_never_meet k, cell11_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ3363
