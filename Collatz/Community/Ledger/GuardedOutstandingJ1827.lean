set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1827.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1827, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1827 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1827.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1827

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










/-- Cell 0 at j = 1827: u = 0 + 1827*2 = 3654, B = 2104786, arrivals 221/175. -/
theorem cell0_arrivals :
    iter 221 2104786 = 1 ∧ iter 175 18943073 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2104786 ↔ P 18943073 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 220, value 2. -/
theorem cell0_meet : iter 220 2104786 = iter 220 18943073 := by
  decide +kernel
/-- Cell 1 at j = 1827: u = 1 + 1827*4 = 7309, B = 4210066, arrivals 87/103. -/
theorem cell1_arrivals :
    iter 87 4210066 = 1 ∧ iter 103 37890593 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4210066 ↔ P 37890593 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 102, value 2. -/
theorem cell1_meet : iter 102 4210066 = iter 102 37890593 := by
  decide +kernel
/-- Cell 2 at j = 1827: u = 7 + 1827*8 = 14623, B = 8422930, arrivals 177/188. -/
theorem cell2_arrivals :
    iter 177 8422930 = 1 ∧ iter 188 75806369 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8422930 ↔ P 75806369 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 8422930 ≠ iter k 75806369 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 1827: u = 11 + 1827*16 = 29243, B = 16844050, arrivals 151/159. -/
theorem cell3_arrivals :
    iter 151 16844050 = 1 ∧ iter 159 151596449 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16844050 ↔ P 151596449 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 158, value 2. -/
theorem cell3_meet : iter 158 16844050 = iter 158 151596449 := by
  decide +kernel
/-- Cell 4 at j = 1827: u = 19 + 1827*32 = 58483, B = 33686290, arrivals 133/160. -/
theorem cell4_arrivals :
    iter 133 33686290 = 1 ∧ iter 160 303176609 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 33686290 ↔ P 303176609 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 33686290 ≠ iter k 303176609 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 1827: u = 3 + 1827*64 = 116931, B = 67352338, arrivals 91/264. -/
theorem cell5_arrivals :
    iter 91 67352338 = 1 ∧ iter 264 606171041 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 67352338 ↔ P 606171041 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 67352338 ≠ iter k 606171041 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 1827: u = 99 + 1827*128 = 233955, B = 134758162, arrivals 154/92. -/
theorem cell6_arrivals :
    iter 154 134758162 = 1 ∧ iter 92 1212823457 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 134758162 ↔ P 1212823457 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 153, value 2. -/
theorem cell6_meet : iter 153 134758162 = iter 153 1212823457 := by
  decide +kernel
/-- Cell 7 at j = 1827: u = 35 + 1827*256 = 467747, B = 269422354, arrivals 128/136. -/
theorem cell7_arrivals :
    iter 128 269422354 = 1 ∧ iter 136 2424801185 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 269422354 ↔ P 2424801185 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 135, value 2. -/
theorem cell7_meet : iter 135 269422354 = iter 135 2424801185 := by
  decide +kernel
/-- Cell 8 at j = 1827: u = 419 + 1827*512 = 935843, B = 539045650, arrivals 94/194. -/
theorem cell8_arrivals :
    iter 94 539045650 = 1 ∧ iter 194 4851410849 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 539045650 ↔ P 4851410849 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 193, value 2. -/
theorem cell8_meet : iter 193 539045650 = iter 193 4851410849 := by
  decide +kernel
/-- Cell 9 at j = 1827: u = 675 + 1827*1024 = 1871523, B = 1077997330, arrivals 138/203. -/
theorem cell9_arrivals :
    iter 138 1077997330 = 1 ∧ iter 203 9701975969 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1077997330 ↔ P 9701975969 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 1077997330 ≠ iter k 9701975969 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 1827: u = 163 + 1827*2048 = 3741859, B = 2155310866, arrivals 185/112. -/
theorem cell10_arrivals :
    iter 185 2155310866 = 1 ∧ iter 112 19397797793 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2155310866 ↔ P 19397797793 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 2155310866 ≠ iter k 19397797793 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 1827: u = 1187 + 1827*4096 = 7484579, B = 4311117586, arrivals 167/167. -/
theorem cell11_arrivals :
    iter 167 4311117586 = 1 ∧ iter 167 38800058273 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4311117586 ↔ P 38800058273 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 51, value 131394287. -/
theorem cell11_meet : iter 51 4311117586 = iter 51 38800058273 := by
  decide +kernel
/-- Cell 12 at j = 1827: u = 7331 + 1827*8192 = 14974115, B = 8625090322, arrivals 198/206. -/
theorem cell12_arrivals :
    iter 198 8625090322 = 1 ∧ iter 206 77625812897 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8625090322 ↔ P 77625812897 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 205, value 2. -/
theorem cell12_meet : iter 205 8625090322 = iter 205 77625812897 := by
  decide +kernel
/-- Cell 13 at j = 1827: u = 3235 + 1827*16384 = 29936803, B = 17243598610, arrivals 142/207. -/
theorem cell13_arrivals :
    iter 142 17243598610 = 1 ∧ iter 207 155192387489 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17243598610 ↔ P 155192387489 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 17243598610 ≠ iter k 155192387489 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 1827: u = 11427 + 1827*32768 = 59878563, B = 34490052370, arrivals 151/116. -/
theorem cell14_arrivals :
    iter 151 34490052370 = 1 ∧ iter 116 310410471329 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 34490052370 ↔ P 310410471329 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 34490052370 ≠ iter k 310410471329 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 1827: u = 27811 + 1827*131072 = 239496355, B = 137949900562, arrivals 210/210. -/
theorem cell16_arrivals :
    iter 210 137949900562 = 1 ∧ iter 210 1241549105057 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 137949900562 ↔ P 1241549105057 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 29, value 409664027. -/
theorem cell16_meet : iter 29 137949900562 = iter 29 1241549105057 := by
  decide +kernel
/-- Cell 17 at j = 1827: u = 224419 + 1827*262144 = 479161507, B = 275997028114, arrivals 165/119. -/
theorem cell17_arrivals :
    iter 165 275997028114 = 1 ∧ iter 119 2483973253025 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 275997028114 ↔ P 2483973253025 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 164, value 2. -/
theorem cell17_meet : iter 164 275997028114 = iter 164 2483973253025 := by
  decide +kernel
/-- Cell 18 at j = 1827: u = 93347 + 1827*524288 = 957967523, B = 551789293330, arrivals 212/120. -/
theorem cell18_arrivals :
    iter 212 551789293330 = 1 ∧ iter 120 4966103639969 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 551789293330 ↔ P 4966103639969 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 211, value 2. -/
theorem cell18_meet : iter 211 551789293330 = iter 211 4966103639969 := by
  decide +kernel
/-- Cell 28 at j = 1827: u = 409824419 + 1827*452984832 = 828013112483, B = 476935552790290, arrivals 209/209. -/
theorem cell28_arrivals :
    iter 209 476935552790290 = 1 ∧ iter 209 4292419975112609 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 476935552790290 ↔ P 4292419975112609 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 139, value 190343. -/
theorem cell28_meet : iter 139 476935552790290 = iter 139 4292419975112609 := by
  decide +kernel
/-- The 7 opposite-parity cells at j = 1827: [2, 4, 5, 9, 10, 13, 14]. -/
theorem never_meet_cells (k : Nat) :
    iter k 8422930 ≠ iter k 75806369 ∧
    iter k 33686290 ≠ iter k 303176609 ∧
    iter k 67352338 ≠ iter k 606171041 ∧
    iter k 1077997330 ≠ iter k 9701975969 ∧
    iter k 2155310866 ≠ iter k 19397797793 ∧
    iter k 17243598610 ≠ iter k 155192387489 ∧
    iter k 34490052370 ≠ iter k 310410471329 :=
  ⟨cell2_never_meet k, cell4_never_meet k, cell5_never_meet k, cell9_never_meet k, cell10_never_meet k, cell13_never_meet k, cell14_never_meet k⟩

end GuardedOutstandingJ1827
