set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3287.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3287, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3287 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3287.  For the 9 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3287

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










/-- Cell 0 at j = 3287: u = 0 + 3287*2 = 6574, B = 3786706, arrivals 71/71. -/
theorem cell0_arrivals :
    iter 71 3786706 = 1 ∧ iter 71 34080353 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3786706 ↔ P 34080353 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 29, value 910865. -/
theorem cell0_meet : iter 29 3786706 = iter 29 34080353 := by
  decide +kernel
/-- Cell 1 at j = 3287: u = 1 + 3287*4 = 13149, B = 7573906, arrivals 50/107. -/
theorem cell1_arrivals :
    iter 50 7573906 = 1 ∧ iter 107 68165153 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7573906 ↔ P 68165153 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 7573906 ≠ iter k 68165153 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 3287: u = 7 + 3287*8 = 26303, B = 15150610, arrivals 105/162. -/
theorem cell2_arrivals :
    iter 105 15150610 = 1 ∧ iter 162 136355489 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15150610 ↔ P 136355489 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 15150610 ≠ iter k 136355489 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 3287: u = 11 + 3287*16 = 52603, B = 30299410, arrivals 74/106. -/
theorem cell3_arrivals :
    iter 74 30299410 = 1 ∧ iter 106 272694689 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 30299410 ↔ P 272694689 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 105, value 2. -/
theorem cell3_meet : iter 105 30299410 = iter 105 272694689 := by
  decide +kernel
/-- Cell 4 at j = 3287: u = 19 + 3287*32 = 105203, B = 60597010, arrivals 107/183. -/
theorem cell4_arrivals :
    iter 107 60597010 = 1 ∧ iter 183 545373089 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 60597010 ↔ P 545373089 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 182, value 2. -/
theorem cell4_meet : iter 182 60597010 = iter 182 545373089 := by
  decide +kernel
/-- Cell 5 at j = 3287: u = 3 + 3287*64 = 210371, B = 121173778, arrivals 111/76. -/
theorem cell5_arrivals :
    iter 111 121173778 = 1 ∧ iter 76 1090564001 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 121173778 ↔ P 1090564001 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 121173778 ≠ iter k 1090564001 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 3287: u = 99 + 3287*128 = 420835, B = 242401042, arrivals 250/166. -/
theorem cell6_arrivals :
    iter 250 242401042 = 1 ∧ iter 166 2181609377 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 242401042 ↔ P 2181609377 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 249, value 2. -/
theorem cell6_meet : iter 249 242401042 = iter 249 2181609377 := by
  decide +kernel
/-- Cell 7 at j = 3287: u = 35 + 3287*256 = 841507, B = 484708114, arrivals 94/78. -/
theorem cell7_arrivals :
    iter 94 484708114 = 1 ∧ iter 78 4362373025 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 484708114 ↔ P 4362373025 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 93, value 2. -/
theorem cell7_meet : iter 93 484708114 = iter 93 4362373025 := by
  decide +kernel
/-- Cell 8 at j = 3287: u = 419 + 3287*512 = 1683363, B = 969617170, arrivals 168/79. -/
theorem cell8_arrivals :
    iter 168 969617170 = 1 ∧ iter 79 8726554529 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 969617170 ↔ P 8726554529 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 969617170 ≠ iter k 8726554529 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 3287: u = 675 + 3287*1024 = 3366563, B = 1939140370, arrivals 80/207. -/
theorem cell9_arrivals :
    iter 80 1939140370 = 1 ∧ iter 207 17452263329 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1939140370 ↔ P 17452263329 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 1939140370 ≠ iter k 17452263329 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 3287: u = 163 + 3287*2048 = 6731939, B = 3877596946, arrivals 170/81. -/
theorem cell10_arrivals :
    iter 170 3877596946 = 1 ∧ iter 81 34898372513 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3877596946 ↔ P 34898372513 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 3877596946 ≠ iter k 34898372513 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 3287: u = 1187 + 3287*4096 = 13464739, B = 7755689746, arrivals 117/182. -/
theorem cell11_arrivals :
    iter 117 7755689746 = 1 ∧ iter 182 69801207713 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7755689746 ↔ P 69801207713 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 7755689746 ≠ iter k 69801207713 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 3287: u = 7331 + 3287*8192 = 26934435, B = 15514234642, arrivals 183/210. -/
theorem cell12_arrivals :
    iter 183 15514234642 = 1 ∧ iter 210 139628111777 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15514234642 ↔ P 139628111777 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 15514234642 ≠ iter k 139628111777 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 3287: u = 3235 + 3287*16384 = 53857443, B = 31021887250, arrivals 238/184. -/
theorem cell13_arrivals :
    iter 238 31021887250 = 1 ∧ iter 184 279196985249 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 31021887250 ↔ P 279196985249 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 237, value 2. -/
theorem cell13_meet : iter 237 31021887250 = iter 237 279196985249 := by
  decide +kernel
/-- Cell 14 at j = 3287: u = 11427 + 3287*32768 = 107719843, B = 62046629650, arrivals 166/212. -/
theorem cell14_arrivals :
    iter 166 62046629650 = 1 ∧ iter 212 558419666849 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 62046629650 ↔ P 558419666849 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 211, value 2. -/
theorem cell14_meet : iter 211 62046629650 = iter 211 558419666849 := by
  decide +kernel
/-- Cell 16 at j = 3287: u = 27811 + 3287*131072 = 430861475, B = 248176209682, arrivals 203/195. -/
theorem cell16_arrivals :
    iter 203 248176209682 = 1 ∧ iter 195 2233585887137 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 248176209682 ↔ P 2233585887137 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 202, value 2. -/
theorem cell16_meet : iter 202 248176209682 = iter 202 2233585887137 := by
  decide +kernel
/-- Cell 17 at j = 3287: u = 224419 + 3287*262144 = 861891747, B = 496449646354, arrivals 188/172. -/
theorem cell17_arrivals :
    iter 188 496449646354 = 1 ∧ iter 172 4468046817185 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 496449646354 ↔ P 4468046817185 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 187, value 2. -/
theorem cell17_meet : iter 187 496449646354 = iter 187 4468046817185 := by
  decide +kernel
/-- Cell 18 at j = 3287: u = 93347 + 3287*524288 = 1723428003, B = 992694529810, arrivals 124/189. -/
theorem cell18_arrivals :
    iter 124 992694529810 = 1 ∧ iter 189 8934250768289 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 992694529810 ↔ P 8934250768289 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 992694529810 ≠ iter k 8934250768289 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 3287: u = 409824419 + 3287*452984832 = 1489370967203, B = 857877677109010, arrivals 240/240. -/
theorem cell28_arrivals :
    iter 240 857877677109010 = 1 ∧ iter 240 7720899093981089 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 857877677109010 ↔ P 7720899093981089 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 39, value 201519402356. -/
theorem cell28_meet : iter 39 857877677109010 = iter 39 7720899093981089 := by
  decide +kernel
/-- The 9 opposite-parity cells at j = 3287: [1, 2, 5, 8, 9, 10, 11, 12, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 7573906 ≠ iter k 68165153 ∧
    iter k 15150610 ≠ iter k 136355489 ∧
    iter k 121173778 ≠ iter k 1090564001 ∧
    iter k 969617170 ≠ iter k 8726554529 ∧
    iter k 1939140370 ≠ iter k 17452263329 ∧
    iter k 3877596946 ≠ iter k 34898372513 ∧
    iter k 7755689746 ≠ iter k 69801207713 ∧
    iter k 15514234642 ≠ iter k 139628111777 ∧
    iter k 992694529810 ≠ iter k 8934250768289 :=
  ⟨cell1_never_meet k, cell2_never_meet k, cell5_never_meet k, cell8_never_meet k, cell9_never_meet k, cell10_never_meet k, cell11_never_meet k, cell12_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ3287
