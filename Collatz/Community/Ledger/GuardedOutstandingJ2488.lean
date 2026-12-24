set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2488.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2488, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2488 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2488.  For the 5 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2488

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










/-- Cell 0 at j = 2488: u = 0 + 2488*2 = 4976, B = 2866258, arrivals 158/166. -/
theorem cell0_arrivals :
    iter 158 2866258 = 1 ∧ iter 166 25796321 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2866258 ↔ P 25796321 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 165, value 2. -/
theorem cell0_meet : iter 165 2866258 = iter 165 25796321 := by
  decide +kernel
/-- Cell 1 at j = 2488: u = 1 + 2488*4 = 9953, B = 5733010, arrivals 132/102. -/
theorem cell1_arrivals :
    iter 132 5733010 = 1 ∧ iter 102 51597089 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5733010 ↔ P 51597089 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 131, value 2. -/
theorem cell1_meet : iter 131 5733010 = iter 131 51597089 := by
  decide +kernel
/-- Cell 2 at j = 2488: u = 7 + 2488*8 = 19911, B = 11468818, arrivals 60/160. -/
theorem cell2_arrivals :
    iter 60 11468818 = 1 ∧ iter 160 103219361 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11468818 ↔ P 103219361 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 159, value 2. -/
theorem cell2_meet : iter 159 11468818 = iter 159 103219361 := by
  decide +kernel
/-- Cell 3 at j = 2488: u = 11 + 2488*16 = 39819, B = 22935826, arrivals 142/348. -/
theorem cell3_arrivals :
    iter 142 22935826 = 1 ∧ iter 348 206422433 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 22935826 ↔ P 206422433 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 347, value 2. -/
theorem cell3_meet : iter 347 22935826 = iter 347 206422433 := by
  decide +kernel
/-- Cell 4 at j = 2488: u = 19 + 2488*32 = 79635, B = 45869842, arrivals 73/162. -/
theorem cell4_arrivals :
    iter 73 45869842 = 1 ∧ iter 162 412828577 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 45869842 ↔ P 412828577 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 45869842 ≠ iter k 412828577 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 2488: u = 3 + 2488*64 = 159235, B = 91719442, arrivals 182/163. -/
theorem cell5_arrivals :
    iter 182 91719442 = 1 ∧ iter 163 825474977 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 91719442 ↔ P 825474977 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 91719442 ≠ iter k 825474977 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 2488: u = 99 + 2488*128 = 318563, B = 183492370, arrivals 137/137. -/
theorem cell6_arrivals :
    iter 137 183492370 = 1 ∧ iter 137 1651431329 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 183492370 ↔ P 1651431329 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 25, value 8718554. -/
theorem cell6_meet : iter 25 183492370 = iter 25 1651431329 := by
  decide +kernel
/-- Cell 7 at j = 2488: u = 35 + 2488*256 = 636963, B = 366890770, arrivals 165/165. -/
theorem cell7_arrivals :
    iter 165 366890770 = 1 ∧ iter 165 3302016929 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 366890770 ↔ P 3302016929 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 36730505. -/
theorem cell7_meet : iter 16 366890770 = iter 16 3302016929 := by
  decide +kernel
/-- Cell 8 at j = 2488: u = 419 + 2488*512 = 1274275, B = 733982482, arrivals 166/166. -/
theorem cell8_arrivals :
    iter 166 733982482 = 1 ∧ iter 166 6605842337 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 733982482 ↔ P 6605842337 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 18, value 55110845. -/
theorem cell8_meet : iter 18 733982482 = iter 18 6605842337 := by
  decide +kernel
/-- Cell 9 at j = 2488: u = 675 + 2488*1024 = 2548387, B = 1467870994, arrivals 113/148. -/
theorem cell9_arrivals :
    iter 113 1467870994 = 1 ∧ iter 148 13210838945 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1467870994 ↔ P 13210838945 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 1467870994 ≠ iter k 13210838945 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 2488: u = 163 + 2488*2048 = 5095587, B = 2935058194, arrivals 168/187. -/
theorem cell10_arrivals :
    iter 168 2935058194 = 1 ∧ iter 187 26415523745 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2935058194 ↔ P 26415523745 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 2935058194 ≠ iter k 26415523745 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 2488: u = 1187 + 2488*4096 = 10192035, B = 5870612242, arrivals 177/177. -/
theorem cell11_arrivals :
    iter 177 5870612242 = 1 ∧ iter 177 52835510177 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5870612242 ↔ P 52835510177 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 72, value 15113810. -/
theorem cell11_meet : iter 72 5870612242 = iter 72 52835510177 := by
  decide +kernel
/-- Cell 12 at j = 2488: u = 7331 + 2488*8192 = 20389027, B = 11744079634, arrivals 132/105. -/
theorem cell12_arrivals :
    iter 132 11744079634 = 1 ∧ iter 105 105696716705 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11744079634 ↔ P 105696716705 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 11744079634 ≠ iter k 105696716705 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 2488: u = 3235 + 2488*16384 = 40766627, B = 23481577234, arrivals 217/179. -/
theorem cell13_arrivals :
    iter 217 23481577234 = 1 ∧ iter 179 211334195105 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 23481577234 ↔ P 211334195105 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 216, value 2. -/
theorem cell13_meet : iter 216 23481577234 = iter 216 211334195105 := by
  decide +kernel
/-- Cell 14 at j = 2488: u = 11427 + 2488*32768 = 81538211, B = 46966009618, arrivals 237/153. -/
theorem cell14_arrivals :
    iter 237 46966009618 = 1 ∧ iter 153 422694086561 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 46966009618 ↔ P 422694086561 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 236, value 2. -/
theorem cell14_meet : iter 236 46966009618 = iter 236 422694086561 := by
  decide +kernel
/-- Cell 16 at j = 2488: u = 27811 + 2488*131072 = 326134947, B = 187853729554, arrivals 182/234. -/
theorem cell16_arrivals :
    iter 182 187853729554 = 1 ∧ iter 234 1690683565985 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 187853729554 ↔ P 1690683565985 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 233, value 2. -/
theorem cell16_meet : iter 233 187853729554 = iter 233 1690683565985 := by
  decide +kernel
/-- Cell 17 at j = 2488: u = 224419 + 2488*262144 = 652438691, B = 375804686098, arrivals 148/240. -/
theorem cell17_arrivals :
    iter 148 375804686098 = 1 ∧ iter 240 3382242174881 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 375804686098 ↔ P 3382242174881 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 239, value 2. -/
theorem cell17_meet : iter 239 375804686098 = iter 239 3382242174881 := by
  decide +kernel
/-- Cell 18 at j = 2488: u = 93347 + 2488*524288 = 1304521891, B = 751404609298, arrivals 184/184. -/
theorem cell18_arrivals :
    iter 184 751404609298 = 1 ∧ iter 184 6762641483681 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 751404609298 ↔ P 6762641483681 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 161, value 344. -/
theorem cell18_meet : iter 161 751404609298 = iter 161 6762641483681 := by
  decide +kernel
/-- Cell 28 at j = 2488: u = 409824419 + 2488*452984832 = 1127436086435, B = 649403185786642, arrivals 127/127. -/
theorem cell28_arrivals :
    iter 127 649403185786642 = 1 ∧ iter 127 5844628672079777 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 649403185786642 ↔ P 5844628672079777 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 51, value 81450686531. -/
theorem cell28_meet : iter 51 649403185786642 = iter 51 5844628672079777 := by
  decide +kernel
/-- The 5 opposite-parity cells at j = 2488: [4, 5, 9, 10, 12]. -/
theorem never_meet_cells (k : Nat) :
    iter k 45869842 ≠ iter k 412828577 ∧
    iter k 91719442 ≠ iter k 825474977 ∧
    iter k 1467870994 ≠ iter k 13210838945 ∧
    iter k 2935058194 ≠ iter k 26415523745 ∧
    iter k 11744079634 ≠ iter k 105696716705 :=
  ⟨cell4_never_meet k, cell5_never_meet k, cell9_never_meet k, cell10_never_meet k, cell12_never_meet k⟩

end GuardedOutstandingJ2488
