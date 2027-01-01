set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3863.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3863, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3863 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3863.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3863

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










/-- Cell 0 at j = 3863: u = 0 + 3863*2 = 7726, B = 4450258, arrivals 157/222. -/
theorem cell0_arrivals :
    iter 157 4450258 = 1 ∧ iter 222 40052321 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4450258 ↔ P 40052321 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 4450258 ≠ iter k 40052321 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 3863: u = 1 + 3863*4 = 15453, B = 8901010, arrivals 63/158. -/
theorem cell1_arrivals :
    iter 63 8901010 = 1 ∧ iter 158 80109089 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8901010 ↔ P 80109089 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 8901010 ≠ iter k 80109089 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 3863: u = 7 + 3863*8 = 30911, B = 17804818, arrivals 97/140. -/
theorem cell2_arrivals :
    iter 97 17804818 = 1 ∧ iter 140 160243361 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17804818 ↔ P 160243361 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 17804818 ≠ iter k 160243361 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 3863: u = 11 + 3863*16 = 61819, B = 35607826, arrivals 84/84. -/
theorem cell3_arrivals :
    iter 84 35607826 = 1 ∧ iter 84 320470433 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 35607826 ↔ P 320470433 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 44, value 7058. -/
theorem cell3_meet : iter 44 35607826 = iter 44 320470433 := by
  decide +kernel
/-- Cell 4 at j = 3863: u = 19 + 3863*32 = 123635, B = 71213842, arrivals 131/207. -/
theorem cell4_arrivals :
    iter 131 71213842 = 1 ∧ iter 207 640924577 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 71213842 ↔ P 640924577 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 206, value 2. -/
theorem cell4_meet : iter 206 71213842 = iter 206 640924577 := by
  decide +kernel
/-- Cell 5 at j = 3863: u = 3 + 3863*64 = 247235, B = 142407442, arrivals 100/100. -/
theorem cell5_arrivals :
    iter 100 142407442 = 1 ∧ iter 100 1281666977 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 142407442 ↔ P 1281666977 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 87, value 2720. -/
theorem cell5_meet : iter 87 142407442 = iter 87 1281666977 := by
  decide +kernel
/-- Cell 6 at j = 3863: u = 99 + 3863*128 = 494563, B = 284868370, arrivals 87/144. -/
theorem cell6_arrivals :
    iter 87 284868370 = 1 ∧ iter 144 2563815329 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 284868370 ↔ P 2563815329 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 284868370 ≠ iter k 2563815329 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 3863: u = 35 + 3863*256 = 988963, B = 569642770, arrivals 118/102. -/
theorem cell7_arrivals :
    iter 118 569642770 = 1 ∧ iter 102 5126784929 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 569642770 ↔ P 5126784929 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 117, value 2. -/
theorem cell7_meet : iter 117 569642770 = iter 117 5126784929 := by
  decide +kernel
/-- Cell 8 at j = 3863: u = 419 + 3863*512 = 1978275, B = 1139486482, arrivals 119/103. -/
theorem cell8_arrivals :
    iter 119 1139486482 = 1 ∧ iter 103 10255378337 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1139486482 ↔ P 10255378337 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 118, value 2. -/
theorem cell8_meet : iter 118 1139486482 = iter 118 10255378337 := by
  decide +kernel
/-- Cell 9 at j = 3863: u = 675 + 3863*1024 = 3956387, B = 2278878994, arrivals 212/204. -/
theorem cell9_arrivals :
    iter 212 2278878994 = 1 ∧ iter 204 20509910945 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2278878994 ↔ P 20509910945 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 211, value 2. -/
theorem cell9_meet : iter 211 2278878994 = iter 211 20509910945 := by
  decide +kernel
/-- Cell 10 at j = 3863: u = 163 + 3863*2048 = 7911587, B = 4557074194, arrivals 232/167. -/
theorem cell10_arrivals :
    iter 232 4557074194 = 1 ∧ iter 167 41013667745 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4557074194 ↔ P 41013667745 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 4557074194 ≠ iter k 41013667745 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 3863: u = 1187 + 3863*4096 = 15824035, B = 9114644242, arrivals 214/138. -/
theorem cell11_arrivals :
    iter 214 9114644242 = 1 ∧ iter 138 82031798177 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9114644242 ↔ P 82031798177 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 213, value 2. -/
theorem cell11_meet : iter 213 9114644242 = iter 213 82031798177 := by
  decide +kernel
/-- Cell 12 at j = 3863: u = 7331 + 3863*8192 = 31653027, B = 18232143634, arrivals 204/177. -/
theorem cell12_arrivals :
    iter 204 18232143634 = 1 ∧ iter 177 164089292705 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18232143634 ↔ P 164089292705 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 18232143634 ≠ iter k 164089292705 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 3863: u = 3235 + 3863*16384 = 63294627, B = 36457705234, arrivals 205/178. -/
theorem cell13_arrivals :
    iter 205 36457705234 = 1 ∧ iter 178 328119347105 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 36457705234 ↔ P 328119347105 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 36457705234 ≠ iter k 328119347105 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 3863: u = 11427 + 3863*32768 = 126594211, B = 72918265618, arrivals 206/144. -/
theorem cell14_arrivals :
    iter 206 72918265618 = 1 ∧ iter 144 656264390561 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 72918265618 ↔ P 656264390561 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 205, value 2. -/
theorem cell14_meet : iter 205 72918265618 = iter 205 656264390561 := by
  decide +kernel
/-- Cell 16 at j = 3863: u = 27811 + 3863*131072 = 506358947, B = 291662753554, arrivals 154/200. -/
theorem cell16_arrivals :
    iter 154 291662753554 = 1 ∧ iter 200 2624964781985 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 291662753554 ↔ P 2624964781985 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 199, value 2. -/
theorem cell16_meet : iter 199 291662753554 = iter 199 2624964781985 := by
  decide +kernel
/-- Cell 17 at j = 3863: u = 224419 + 3863*262144 = 1012886691, B = 583422734098, arrivals 212/128. -/
theorem cell17_arrivals :
    iter 212 583422734098 = 1 ∧ iter 128 5250804606881 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 583422734098 ↔ P 5250804606881 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 211, value 2. -/
theorem cell17_meet : iter 211 583422734098 = iter 211 5250804606881 := by
  decide +kernel
/-- Cell 18 at j = 3863: u = 93347 + 3863*524288 = 2025417891, B = 1166640705298, arrivals 113/113. -/
theorem cell18_arrivals :
    iter 113 1166640705298 = 1 ∧ iter 113 10499766347681 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1166640705298 ↔ P 10499766347681 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 100, value 2720. -/
theorem cell18_meet : iter 100 1166640705298 = iter 100 10499766347681 := by
  decide +kernel
/-- Cell 28 at j = 3863: u = 409824419 + 3863*452984832 = 1750290230435, B = 1008167172730642, arrivals 118/118. -/
theorem cell28_arrivals :
    iter 118 1008167172730642 = 1 ∧ iter 118 9073504554575777 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1008167172730642 ↔ P 9073504554575777 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 38, value 157882062944. -/
theorem cell28_meet : iter 38 1008167172730642 = iter 38 9073504554575777 := by
  decide +kernel
/-- The 7 opposite-parity cells at j = 3863: [0, 1, 2, 6, 10, 12, 13]. -/
theorem never_meet_cells (k : Nat) :
    iter k 4450258 ≠ iter k 40052321 ∧
    iter k 8901010 ≠ iter k 80109089 ∧
    iter k 17804818 ≠ iter k 160243361 ∧
    iter k 284868370 ≠ iter k 2563815329 ∧
    iter k 4557074194 ≠ iter k 41013667745 ∧
    iter k 18232143634 ≠ iter k 164089292705 ∧
    iter k 36457705234 ≠ iter k 328119347105 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell2_never_meet k, cell6_never_meet k, cell10_never_meet k, cell12_never_meet k, cell13_never_meet k⟩

end GuardedOutstandingJ3863
