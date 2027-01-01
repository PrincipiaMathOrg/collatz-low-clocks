set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3153.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3153, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3153 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3153.  For the 9 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3153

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










/-- Cell 0 at j = 3153: u = 0 + 3153*2 = 6306, B = 3632338, arrivals 76/144. -/
theorem cell0_arrivals :
    iter 76 3632338 = 1 ∧ iter 144 32691041 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3632338 ↔ P 32691041 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 143, value 2. -/
theorem cell0_meet : iter 143 3632338 = iter 143 32691041 := by
  decide +kernel
/-- Cell 1 at j = 3153: u = 1 + 3153*4 = 12613, B = 7265170, arrivals 218/77. -/
theorem cell1_arrivals :
    iter 218 7265170 = 1 ∧ iter 77 65386529 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7265170 ↔ P 65386529 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 7265170 ≠ iter k 65386529 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 3153: u = 7 + 3153*8 = 25231, B = 14533138, arrivals 78/238. -/
theorem cell2_arrivals :
    iter 78 14533138 = 1 ∧ iter 238 130798241 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14533138 ↔ P 130798241 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 237, value 2. -/
theorem cell2_meet : iter 237 14533138 = iter 237 130798241 := by
  decide +kernel
/-- Cell 3 at j = 3153: u = 11 + 3153*16 = 50459, B = 29064466, arrivals 155/193. -/
theorem cell3_arrivals :
    iter 155 29064466 = 1 ∧ iter 193 261580193 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 29064466 ↔ P 261580193 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 192, value 2. -/
theorem cell3_meet : iter 192 29064466 = iter 192 261580193 := by
  decide +kernel
/-- Cell 4 at j = 3153: u = 19 + 3153*32 = 100915, B = 58127122, arrivals 156/202. -/
theorem cell4_arrivals :
    iter 156 58127122 = 1 ∧ iter 202 523144097 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 58127122 ↔ P 523144097 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 201, value 2. -/
theorem cell4_meet : iter 201 58127122 = iter 201 523144097 := by
  decide +kernel
/-- Cell 5 at j = 3153: u = 3 + 3153*64 = 201795, B = 116234002, arrivals 57/92. -/
theorem cell5_arrivals :
    iter 57 116234002 = 1 ∧ iter 92 1046106017 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 116234002 ↔ P 1046106017 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 116234002 ≠ iter k 1046106017 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 3153: u = 99 + 3153*128 = 403683, B = 232521490, arrivals 169/166. -/
theorem cell6_arrivals :
    iter 169 232521490 = 1 ∧ iter 166 2092693409 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 232521490 ↔ P 2092693409 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 232521490 ≠ iter k 2092693409 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 3153: u = 35 + 3153*256 = 807203, B = 464949010, arrivals 159/159. -/
theorem cell7_arrivals :
    iter 159 464949010 = 1 ∧ iter 159 4184541089 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 464949010 ↔ P 4184541089 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 17, value 69821102. -/
theorem cell7_meet : iter 17 464949010 = iter 17 4184541089 := by
  decide +kernel
/-- Cell 8 at j = 3153: u = 419 + 3153*512 = 1614755, B = 930098962, arrivals 179/198. -/
theorem cell8_arrivals :
    iter 179 930098962 = 1 ∧ iter 198 8370890657 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 930098962 ↔ P 8370890657 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 930098962 ≠ iter k 8370890657 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 3153: u = 675 + 3153*1024 = 3229347, B = 1860103954, arrivals 199/134. -/
theorem cell9_arrivals :
    iter 199 1860103954 = 1 ∧ iter 134 16740935585 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1860103954 ↔ P 16740935585 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 1860103954 ≠ iter k 16740935585 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 3153: u = 163 + 3153*2048 = 6457507, B = 3719524114, arrivals 200/173. -/
theorem cell10_arrivals :
    iter 200 3719524114 = 1 ∧ iter 173 33475717025 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3719524114 ↔ P 33475717025 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 3719524114 ≠ iter k 33475717025 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 3153: u = 1187 + 3153*4096 = 12915875, B = 7439544082, arrivals 155/155. -/
theorem cell11_arrivals :
    iter 155 7439544082 = 1 ∧ iter 155 66955896737 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7439544082 ↔ P 66955896737 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 109, value 668. -/
theorem cell11_meet : iter 109 7439544082 = iter 109 66955896737 := by
  decide +kernel
/-- Cell 12 at j = 3153: u = 7331 + 3153*8192 = 25836707, B = 14881943314, arrivals 202/267. -/
theorem cell12_arrivals :
    iter 202 14881943314 = 1 ∧ iter 267 133937489825 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14881943314 ↔ P 133937489825 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 14881943314 ≠ iter k 133937489825 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 3153: u = 3235 + 3153*16384 = 51661987, B = 29757304594, arrivals 157/249. -/
theorem cell13_arrivals :
    iter 157 29757304594 = 1 ∧ iter 249 267815741345 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 29757304594 ↔ P 267815741345 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 248, value 2. -/
theorem cell13_meet : iter 248 29757304594 = iter 248 267815741345 := by
  decide +kernel
/-- Cell 14 at j = 3153: u = 11427 + 3153*32768 = 103328931, B = 59517464338, arrivals 204/231. -/
theorem cell14_arrivals :
    iter 204 59517464338 = 1 ∧ iter 231 535657179041 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 59517464338 ↔ P 535657179041 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 59517464338 ≠ iter k 535657179041 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 3153: u = 27811 + 3153*131072 = 413297827, B = 238059548434, arrivals 130/130. -/
theorem cell16_arrivals :
    iter 130 238059548434 = 1 ∧ iter 130 2142535935905 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 238059548434 ↔ P 2142535935905 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 55, value 5598443. -/
theorem cell16_meet : iter 55 238059548434 = iter 55 2142535935905 := by
  decide +kernel
/-- Cell 17 at j = 3153: u = 224419 + 3153*262144 = 826764451, B = 476216323858, arrivals 169/207. -/
theorem cell17_arrivals :
    iter 169 476216323858 = 1 ∧ iter 207 4285946914721 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 476216323858 ↔ P 4285946914721 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 206, value 2. -/
theorem cell17_meet : iter 206 476216323858 = iter 206 4285946914721 := by
  decide +kernel
/-- Cell 18 at j = 3153: u = 93347 + 3153*524288 = 1653173411, B = 952227884818, arrivals 151/208. -/
theorem cell18_arrivals :
    iter 151 952227884818 = 1 ∧ iter 208 8570050963361 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 952227884818 ↔ P 8570050963361 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 952227884818 ≠ iter k 8570050963361 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 3153: u = 409824419 + 3153*452984832 = 1428670999715, B = 822914495835922, arrivals 213/213. -/
theorem cell28_arrivals :
    iter 213 822914495835922 = 1 ∧ iter 213 7406230462523297 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 822914495835922 ↔ P 7406230462523297 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 84, value 19156736. -/
theorem cell28_meet : iter 84 822914495835922 = iter 84 7406230462523297 := by
  decide +kernel
/-- The 9 opposite-parity cells at j = 3153: [1, 5, 6, 8, 9, 10, 12, 14, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 7265170 ≠ iter k 65386529 ∧
    iter k 116234002 ≠ iter k 1046106017 ∧
    iter k 232521490 ≠ iter k 2092693409 ∧
    iter k 930098962 ≠ iter k 8370890657 ∧
    iter k 1860103954 ≠ iter k 16740935585 ∧
    iter k 3719524114 ≠ iter k 33475717025 ∧
    iter k 14881943314 ≠ iter k 133937489825 ∧
    iter k 59517464338 ≠ iter k 535657179041 ∧
    iter k 952227884818 ≠ iter k 8570050963361 :=
  ⟨cell1_never_meet k, cell5_never_meet k, cell6_never_meet k, cell8_never_meet k, cell9_never_meet k, cell10_never_meet k, cell12_never_meet k, cell14_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ3153
