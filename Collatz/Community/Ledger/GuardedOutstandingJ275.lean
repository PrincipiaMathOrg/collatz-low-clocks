set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 275.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 275, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 275 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 275.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ275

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










/-- Cell 0 at j = 275: u = 0 + 275*2 = 550, B = 316882, arrivals 85/69. -/
theorem cell0_arrivals :
    iter 85 316882 = 1 ∧ iter 69 2851937 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 316882 ↔ P 2851937 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 84, value 2. -/
theorem cell0_meet : iter 84 316882 = iter 84 2851937 := by
  decide +kernel
/-- Cell 1 at j = 275: u = 1 + 275*4 = 1101, B = 634258, arrivals 86/56. -/
theorem cell1_arrivals :
    iter 86 634258 = 1 ∧ iter 56 5708321 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 634258 ↔ P 5708321 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 85, value 2. -/
theorem cell1_meet : iter 85 634258 = iter 85 5708321 := by
  decide +kernel
/-- Cell 2 at j = 275: u = 7 + 275*8 = 2207, B = 1271314, arrivals 160/160. -/
theorem cell2_arrivals :
    iter 160 1271314 = 1 ∧ iter 160 11441825 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1271314 ↔ P 11441825 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 48, value 310007. -/
theorem cell2_meet : iter 48 1271314 = iter 48 11441825 := by
  decide +kernel
/-- Cell 3 at j = 275: u = 11 + 275*16 = 4411, B = 2540818, arrivals 72/142. -/
theorem cell3_arrivals :
    iter 72 2540818 = 1 ∧ iter 142 22867361 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2540818 ↔ P 22867361 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 141, value 2. -/
theorem cell3_meet : iter 141 2540818 = iter 141 22867361 := by
  decide +kernel
/-- Cell 4 at j = 275: u = 19 + 275*32 = 8819, B = 5079826, arrivals 162/181. -/
theorem cell4_arrivals :
    iter 162 5079826 = 1 ∧ iter 181 45718433 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5079826 ↔ P 45718433 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 5079826 ≠ iter k 45718433 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 275: u = 3 + 275*64 = 17603, B = 10139410, arrivals 98/125. -/
theorem cell5_arrivals :
    iter 98 10139410 = 1 ∧ iter 125 91254689 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10139410 ↔ P 91254689 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 10139410 ≠ iter k 91254689 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 275: u = 99 + 275*128 = 35299, B = 20332306, arrivals 175/107. -/
theorem cell6_arrivals :
    iter 175 20332306 = 1 ∧ iter 107 182990753 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 20332306 ↔ P 182990753 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 174, value 2. -/
theorem cell6_meet : iter 174 20332306 = iter 174 182990753 := by
  decide +kernel
/-- Cell 7 at j = 275: u = 35 + 275*256 = 70435, B = 40570642, arrivals 138/138. -/
theorem cell7_arrivals :
    iter 138 40570642 = 1 ∧ iter 138 365135777 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 40570642 ↔ P 365135777 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 19, value 13708055. -/
theorem cell7_meet : iter 19 40570642 = iter 19 365135777 := by
  decide +kernel
/-- Cell 8 at j = 275: u = 419 + 275*512 = 141219, B = 81342226, arrivals 93/166. -/
theorem cell8_arrivals :
    iter 93 81342226 = 1 ∧ iter 166 732080033 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 81342226 ↔ P 732080033 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 81342226 ≠ iter k 732080033 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 275: u = 675 + 275*1024 = 282275, B = 162590482, arrivals 129/140. -/
theorem cell9_arrivals :
    iter 129 162590482 = 1 ∧ iter 140 1463314337 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 162590482 ↔ P 1463314337 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 162590482 ≠ iter k 1463314337 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 275: u = 163 + 275*2048 = 563363, B = 324497170, arrivals 130/133. -/
theorem cell10_arrivals :
    iter 130 324497170 = 1 ∧ iter 133 2920474529 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 324497170 ↔ P 2920474529 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 324497170 ≠ iter k 2920474529 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 275: u = 1187 + 275*4096 = 1127587, B = 649490194, arrivals 112/112. -/
theorem cell11_arrivals :
    iter 112 649490194 = 1 ∧ iter 112 5845411745 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 649490194 ↔ P 5845411745 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 90, value 173. -/
theorem cell11_meet : iter 90 649490194 = iter 90 5845411745 := by
  decide +kernel
/-- Cell 12 at j = 275: u = 7331 + 275*8192 = 2260131, B = 1301835538, arrivals 170/151. -/
theorem cell12_arrivals :
    iter 170 1301835538 = 1 ∧ iter 151 11716519841 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1301835538 ↔ P 11716519841 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 1301835538 ≠ iter k 11716519841 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 275: u = 3235 + 275*16384 = 4508835, B = 2597089042, arrivals 144/114. -/
theorem cell13_arrivals :
    iter 144 2597089042 = 1 ∧ iter 114 23373801377 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2597089042 ↔ P 23373801377 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 143, value 2. -/
theorem cell13_meet : iter 143 2597089042 = iter 143 23373801377 := by
  decide +kernel
/-- Cell 14 at j = 275: u = 11427 + 275*32768 = 9022627, B = 5197033234, arrivals 99/145. -/
theorem cell14_arrivals :
    iter 99 5197033234 = 1 ∧ iter 145 46773299105 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5197033234 ↔ P 46773299105 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 144, value 2. -/
theorem cell14_meet : iter 144 5197033234 = iter 144 46773299105 := by
  decide +kernel
/-- Cell 16 at j = 275: u = 27811 + 275*131072 = 36072611, B = 20777824018, arrivals 212/174. -/
theorem cell16_arrivals :
    iter 212 20777824018 = 1 ∧ iter 174 187000416161 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 20777824018 ↔ P 187000416161 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 211, value 2. -/
theorem cell16_meet : iter 211 20777824018 = iter 211 187000416161 := by
  decide +kernel
/-- Cell 17 at j = 275: u = 224419 + 275*262144 = 72314019, B = 41652875026, arrivals 118/156. -/
theorem cell17_arrivals :
    iter 118 41652875026 = 1 ∧ iter 156 374875875233 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 41652875026 ↔ P 374875875233 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 155, value 2. -/
theorem cell17_meet : iter 155 41652875026 = iter 155 374875875233 := by
  decide +kernel
/-- Cell 18 at j = 275: u = 93347 + 275*524288 = 144272547, B = 83100987154, arrivals 149/195. -/
theorem cell18_arrivals :
    iter 149 83100987154 = 1 ∧ iter 195 747908884385 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 83100987154 ↔ P 747908884385 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 194, value 2. -/
theorem cell18_meet : iter 194 83100987154 = iter 194 747908884385 := by
  decide +kernel
/-- Cell 28 at j = 275: u = 409824419 + 275*452984832 = 124980653219, B = 71988856254226, arrivals 143/143. -/
theorem cell28_arrivals :
    iter 143 71988856254226 = 1 ∧ iter 143 647899706288033 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 71988856254226 ↔ P 647899706288033 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 57, value 141080060. -/
theorem cell28_meet : iter 57 71988856254226 = iter 57 647899706288033 := by
  decide +kernel
/-- The 6 opposite-parity cells at j = 275: [4, 5, 8, 9, 10, 12]. -/
theorem never_meet_cells (k : Nat) :
    iter k 5079826 ≠ iter k 45718433 ∧
    iter k 10139410 ≠ iter k 91254689 ∧
    iter k 81342226 ≠ iter k 732080033 ∧
    iter k 162590482 ≠ iter k 1463314337 ∧
    iter k 324497170 ≠ iter k 2920474529 ∧
    iter k 1301835538 ≠ iter k 11716519841 :=
  ⟨cell4_never_meet k, cell5_never_meet k, cell8_never_meet k, cell9_never_meet k, cell10_never_meet k, cell12_never_meet k⟩

end GuardedOutstandingJ275
