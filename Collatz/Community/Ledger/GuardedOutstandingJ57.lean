set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 57.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 57, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 57 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 57.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ57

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










/-- Cell 0 at j = 57: u = 0 + 57*2 = 114, B = 65746, arrivals 105/105. -/
theorem cell0_arrivals :
    iter 105 65746 = 1 ∧ iter 105 591713 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 65746 ↔ P 591713 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 28, value 1172. -/
theorem cell0_meet : iter 28 65746 = iter 28 591713 := by
  decide +kernel
/-- Cell 1 at j = 57: u = 1 + 57*4 = 229, B = 131986, arrivals 79/49. -/
theorem cell1_arrivals :
    iter 79 131986 = 1 ∧ iter 49 1187873 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 131986 ↔ P 1187873 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 78, value 2. -/
theorem cell1_meet : iter 78 131986 = iter 78 1187873 := by
  decide +kernel
/-- Cell 2 at j = 57: u = 7 + 57*8 = 463, B = 266770, arrivals 80/80. -/
theorem cell2_arrivals :
    iter 80 266770 = 1 ∧ iter 80 2400929 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 266770 ↔ P 2400929 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 74, value 20. -/
theorem cell2_meet : iter 74 266770 = iter 74 2400929 := by
  decide +kernel
/-- Cell 3 at j = 57: u = 11 + 57*16 = 923, B = 531730, arrivals 154/154. -/
theorem cell3_arrivals :
    iter 154 531730 = 1 ∧ iter 154 4785569 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 531730 ↔ P 4785569 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 25, value 227387. -/
theorem cell3_meet : iter 25 531730 = iter 25 4785569 := by
  decide +kernel
/-- Cell 4 at j = 57: u = 19 + 57*32 = 1843, B = 1061650, arrivals 98/98. -/
theorem cell4_arrivals :
    iter 98 1061650 = 1 ∧ iter 98 9554849 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1061650 ↔ P 9554849 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 63, value 641. -/
theorem cell4_meet : iter 63 1061650 = iter 63 9554849 := by
  decide +kernel
/-- Cell 5 at j = 57: u = 3 + 57*64 = 3651, B = 2103058, arrivals 148/148. -/
theorem cell5_arrivals :
    iter 148 2103058 = 1 ∧ iter 148 18927521 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2103058 ↔ P 18927521 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 36, value 35570. -/
theorem cell5_meet : iter 36 2103058 = iter 36 18927521 := by
  decide +kernel
/-- Cell 6 at j = 57: u = 99 + 57*128 = 7395, B = 4259602, arrivals 73/73. -/
theorem cell6_arrivals :
    iter 73 4259602 = 1 ∧ iter 73 38336417 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4259602 ↔ P 38336417 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 19, value 479747. -/
theorem cell6_meet : iter 19 4259602 = iter 19 38336417 := by
  decide +kernel
/-- Cell 7 at j = 57: u = 35 + 57*256 = 14627, B = 8425234, arrivals 88/88. -/
theorem cell7_arrivals :
    iter 88 8425234 = 1 ∧ iter 88 75827105 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8425234 ↔ P 75827105 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 17, value 1265213. -/
theorem cell7_meet : iter 17 8425234 = iter 17 75827105 := by
  decide +kernel
/-- Cell 8 at j = 57: u = 419 + 57*512 = 29603, B = 17051410, arrivals 170/86. -/
theorem cell8_arrivals :
    iter 170 17051410 = 1 ∧ iter 86 153462689 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17051410 ↔ P 153462689 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 169, value 2. -/
theorem cell8_meet : iter 169 17051410 = iter 169 153462689 := by
  decide +kernel
/-- Cell 9 at j = 57: u = 675 + 57*1024 = 59043, B = 34008850, arrivals 103/76. -/
theorem cell9_arrivals :
    iter 103 34008850 = 1 ∧ iter 76 306079649 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 34008850 ↔ P 306079649 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 34008850 ≠ iter k 306079649 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 57: u = 163 + 57*2048 = 116899, B = 67333906, arrivals 134/153. -/
theorem cell10_arrivals :
    iter 134 67333906 = 1 ∧ iter 153 606005153 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 67333906 ↔ P 606005153 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 67333906 ≠ iter k 606005153 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 57: u = 1187 + 57*4096 = 234659, B = 135163666, arrivals 92/92. -/
theorem cell11_arrivals :
    iter 92 135163666 = 1 ∧ iter 92 1216472993 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 135163666 ↔ P 1216472993 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 31, value 301043. -/
theorem cell11_meet : iter 31 135163666 = iter 31 1216472993 := by
  decide +kernel
/-- Cell 12 at j = 57: u = 7331 + 57*8192 = 474275, B = 273182482, arrivals 74/125. -/
theorem cell12_arrivals :
    iter 74 273182482 = 1 ∧ iter 125 2458642337 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 273182482 ↔ P 2458642337 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 273182482 ≠ iter k 2458642337 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 57: u = 3235 + 57*16384 = 937123, B = 539782930, arrivals 126/126. -/
theorem cell13_arrivals :
    iter 126 539782930 = 1 ∧ iter 126 4858046369 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 539782930 ↔ P 4858046369 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 65, value 9038. -/
theorem cell13_meet : iter 65 539782930 = iter 65 4858046369 := by
  decide +kernel
/-- Cell 14 at j = 57: u = 11427 + 57*32768 = 1879203, B = 1082421010, arrivals 184/111. -/
theorem cell14_arrivals :
    iter 184 1082421010 = 1 ∧ iter 111 9741789089 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1082421010 ↔ P 9741789089 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 1082421010 ≠ iter k 9741789089 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 57: u = 27811 + 57*131072 = 7498915, B = 4319375122, arrivals 186/186. -/
theorem cell16_arrivals :
    iter 186 4319375122 = 1 ∧ iter 186 38874376097 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4319375122 ↔ P 38874376097 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 32, value 4810151. -/
theorem cell16_meet : iter 32 4319375122 = iter 32 38874376097 := by
  decide +kernel
/-- Cell 17 at j = 57: u = 224419 + 57*262144 = 15166627, B = 8735977234, arrivals 163/111. -/
theorem cell17_arrivals :
    iter 163 8735977234 = 1 ∧ iter 111 78623795105 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8735977234 ↔ P 78623795105 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 162, value 2. -/
theorem cell17_meet : iter 162 8735977234 = iter 162 78623795105 := by
  decide +kernel
/-- Cell 18 at j = 57: u = 93347 + 57*524288 = 29977763, B = 17267191570, arrivals 134/153. -/
theorem cell18_arrivals :
    iter 134 17267191570 = 1 ∧ iter 153 155404724129 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17267191570 ↔ P 155404724129 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 17267191570 ≠ iter k 155404724129 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 57: u = 409824419 + 57*452984832 = 26229959843, B = 15108456869650, arrivals 296/117. -/
theorem cell28_arrivals :
    iter 296 15108456869650 = 1 ∧ iter 117 135976111826849 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15108456869650 ↔ P 135976111826849 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 15108456869650 ≠ iter k 135976111826849 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 6 opposite-parity cells at j = 57: [9, 10, 12, 14, 18, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 34008850 ≠ iter k 306079649 ∧
    iter k 67333906 ≠ iter k 606005153 ∧
    iter k 273182482 ≠ iter k 2458642337 ∧
    iter k 1082421010 ≠ iter k 9741789089 ∧
    iter k 17267191570 ≠ iter k 155404724129 ∧
    iter k 15108456869650 ≠ iter k 135976111826849 :=
  ⟨cell9_never_meet k, cell10_never_meet k, cell12_never_meet k, cell14_never_meet k, cell18_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ57
