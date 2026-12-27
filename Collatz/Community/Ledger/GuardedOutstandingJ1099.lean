set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1099.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1099, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1099 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1099.  For the 2 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1099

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










/-- Cell 0 at j = 1099: u = 0 + 1099*2 = 2198, B = 1266130, arrivals 95/125. -/
theorem cell0_arrivals :
    iter 95 1266130 = 1 ∧ iter 125 11395169 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1266130 ↔ P 11395169 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 124, value 2. -/
theorem cell0_meet : iter 124 1266130 = iter 124 11395169 := by
  decide +kernel
/-- Cell 1 at j = 1099: u = 1 + 1099*4 = 4397, B = 2532754, arrivals 104/104. -/
theorem cell1_arrivals :
    iter 104 2532754 = 1 ∧ iter 104 22794785 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2532754 ↔ P 22794785 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 35, value 28559. -/
theorem cell1_meet : iter 35 2532754 = iter 35 22794785 := by
  decide +kernel
/-- Cell 2 at j = 1099: u = 7 + 1099*8 = 8799, B = 5068306, arrivals 124/162. -/
theorem cell2_arrivals :
    iter 124 5068306 = 1 ∧ iter 162 45614753 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5068306 ↔ P 45614753 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 161, value 2. -/
theorem cell2_meet : iter 161 5068306 = iter 161 45614753 := by
  decide +kernel
/-- Cell 3 at j = 1099: u = 11 + 1099*16 = 17595, B = 10134802, arrivals 106/106. -/
theorem cell3_arrivals :
    iter 106 10134802 = 1 ∧ iter 106 91213217 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10134802 ↔ P 91213217 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 40, value 867773. -/
theorem cell3_meet : iter 40 10134802 = iter 40 91213217 := by
  decide +kernel
/-- Cell 4 at j = 1099: u = 19 + 1099*32 = 35187, B = 20267794, arrivals 107/183. -/
theorem cell4_arrivals :
    iter 107 20267794 = 1 ∧ iter 183 182410145 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 20267794 ↔ P 182410145 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 182, value 2. -/
theorem cell4_meet : iter 182 20267794 = iter 182 182410145 := by
  decide +kernel
/-- Cell 5 at j = 1099: u = 3 + 1099*64 = 70339, B = 40515346, arrivals 130/92. -/
theorem cell5_arrivals :
    iter 130 40515346 = 1 ∧ iter 92 364638113 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 40515346 ↔ P 364638113 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 129, value 2. -/
theorem cell5_meet : iter 129 40515346 = iter 129 364638113 := by
  decide +kernel
/-- Cell 6 at j = 1099: u = 99 + 1099*128 = 140771, B = 81084178, arrivals 66/66. -/
theorem cell6_arrivals :
    iter 66 81084178 = 1 ∧ iter 66 729757601 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 81084178 ↔ P 729757601 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 36, value 457130. -/
theorem cell6_meet : iter 36 81084178 = iter 36 729757601 := by
  decide +kernel
/-- Cell 7 at j = 1099: u = 35 + 1099*256 = 281379, B = 162074386, arrivals 148/102. -/
theorem cell7_arrivals :
    iter 148 162074386 = 1 ∧ iter 102 1458669473 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 162074386 ↔ P 1458669473 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 147, value 2. -/
theorem cell7_meet : iter 147 162074386 = iter 147 1458669473 := by
  decide +kernel
/-- Cell 8 at j = 1099: u = 419 + 1099*512 = 563107, B = 324349714, arrivals 111/111. -/
theorem cell8_arrivals :
    iter 111 324349714 = 1 ∧ iter 111 2919147425 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 324349714 ↔ P 2919147425 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 28, value 1926416. -/
theorem cell8_meet : iter 28 324349714 = iter 28 2919147425 := by
  decide +kernel
/-- Cell 9 at j = 1099: u = 675 + 1099*1024 = 1126051, B = 648605458, arrivals 207/207. -/
theorem cell9_arrivals :
    iter 207 648605458 = 1 ∧ iter 207 5837449121 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 648605458 ↔ P 5837449121 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 29, value 1926137. -/
theorem cell9_meet : iter 29 648605458 = iter 29 5837449121 := by
  decide +kernel
/-- Cell 10 at j = 1099: u = 163 + 1099*2048 = 2250915, B = 1296527122, arrivals 135/135. -/
theorem cell10_arrivals :
    iter 135 1296527122 = 1 ∧ iter 135 11668744097 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1296527122 ↔ P 11668744097 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 104, value 11153. -/
theorem cell10_meet : iter 104 1296527122 = iter 104 11668744097 := by
  decide +kernel
/-- Cell 11 at j = 1099: u = 1187 + 1099*4096 = 4502691, B = 2593550098, arrivals 114/198. -/
theorem cell11_arrivals :
    iter 114 2593550098 = 1 ∧ iter 198 23341950881 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2593550098 ↔ P 23341950881 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 197, value 2. -/
theorem cell11_meet : iter 197 2593550098 = iter 197 23341950881 := by
  decide +kernel
/-- Cell 12 at j = 1099: u = 7331 + 1099*8192 = 9010339, B = 5189955346, arrivals 99/115. -/
theorem cell12_arrivals :
    iter 99 5189955346 = 1 ∧ iter 115 46709598113 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5189955346 ↔ P 46709598113 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 114, value 2. -/
theorem cell12_meet : iter 114 5189955346 = iter 114 46709598113 := by
  decide +kernel
/-- Cell 13 at j = 1099: u = 3235 + 1099*16384 = 18009251, B = 10373328658, arrivals 154/168. -/
theorem cell13_arrivals :
    iter 154 10373328658 = 1 ∧ iter 168 93359957921 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10373328658 ↔ P 93359957921 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 167, value 2. -/
theorem cell13_meet : iter 167 10373328658 = iter 167 93359957921 := by
  decide +kernel
/-- Cell 14 at j = 1099: u = 11427 + 1099*32768 = 36023459, B = 20749512466, arrivals 117/139. -/
theorem cell14_arrivals :
    iter 117 20749512466 = 1 ∧ iter 139 186745612193 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 20749512466 ↔ P 186745612193 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 138, value 2. -/
theorem cell14_meet : iter 138 20749512466 = iter 138 186745612193 := by
  decide +kernel
/-- Cell 16 at j = 1099: u = 27811 + 1099*131072 = 144075939, B = 82987740946, arrivals 176/111. -/
theorem cell16_arrivals :
    iter 176 82987740946 = 1 ∧ iter 111 746889668513 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 82987740946 ↔ P 746889668513 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 82987740946 ≠ iter k 746889668513 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 1099: u = 224419 + 1099*262144 = 288320675, B = 166072708882, arrivals 169/272. -/
theorem cell17_arrivals :
    iter 169 166072708882 = 1 ∧ iter 272 1494654379937 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 166072708882 ↔ P 1494654379937 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 166072708882 ≠ iter k 1494654379937 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 1099: u = 93347 + 1099*524288 = 576285859, B = 331940654866, arrivals 216/216. -/
theorem cell18_arrivals :
    iter 216 331940654866 = 1 ∧ iter 216 2987465893793 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 331940654866 ↔ P 2987465893793 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 126, value 40196. -/
theorem cell18_meet : iter 126 331940654866 = iter 126 2987465893793 := by
  decide +kernel
/-- Cell 28 at j = 1099: u = 409824419 + 1099*452984832 = 498240154787, B = 286986329157394, arrivals 194/248. -/
theorem cell28_arrivals :
    iter 194 286986329157394 = 1 ∧ iter 248 2582876962416545 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 286986329157394 ↔ P 2582876962416545 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 247, value 2. -/
theorem cell28_meet : iter 247 286986329157394 = iter 247 2582876962416545 := by
  decide +kernel
/-- The 2 opposite-parity cells at j = 1099: [16, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 82987740946 ≠ iter k 746889668513 ∧
    iter k 166072708882 ≠ iter k 1494654379937 :=
  ⟨cell16_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ1099
