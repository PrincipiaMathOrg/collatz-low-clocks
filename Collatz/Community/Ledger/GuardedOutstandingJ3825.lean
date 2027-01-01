set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3825.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3825, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3825 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3825.  For the 4 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3825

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










/-- Cell 0 at j = 3825: u = 0 + 3825*2 = 7650, B = 4406482, arrivals 100/100. -/
theorem cell0_arrivals :
    iter 100 4406482 = 1 ∧ iter 100 39658337 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4406482 ↔ P 39658337 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 22, value 558326. -/
theorem cell0_meet : iter 22 4406482 = iter 22 39658337 := by
  decide +kernel
/-- Cell 1 at j = 3825: u = 1 + 3825*4 = 15301, B = 8813458, arrivals 101/139. -/
theorem cell1_arrivals :
    iter 101 8813458 = 1 ∧ iter 139 79321121 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8813458 ↔ P 79321121 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 138, value 2. -/
theorem cell1_meet : iter 138 8813458 = iter 138 79321121 := by
  decide +kernel
/-- Cell 2 at j = 3825: u = 7 + 3825*8 = 30607, B = 17629714, arrivals 102/186. -/
theorem cell2_arrivals :
    iter 102 17629714 = 1 ∧ iter 186 158667425 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17629714 ↔ P 158667425 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 185, value 2. -/
theorem cell2_meet : iter 185 17629714 = iter 185 158667425 := by
  decide +kernel
/-- Cell 3 at j = 3825: u = 11 + 3825*16 = 61211, B = 35257618, arrivals 103/103. -/
theorem cell3_arrivals :
    iter 103 35257618 = 1 ∧ iter 103 317318561 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 35257618 ↔ P 317318561 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 67, value 11954. -/
theorem cell3_meet : iter 67 35257618 = iter 67 317318561 := by
  decide +kernel
/-- Cell 4 at j = 3825: u = 19 + 3825*32 = 122419, B = 70513426, arrivals 207/104. -/
theorem cell4_arrivals :
    iter 207 70513426 = 1 ∧ iter 104 634620833 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 70513426 ↔ P 634620833 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 70513426 ≠ iter k 634620833 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 3825: u = 3 + 3825*64 = 244803, B = 141006610, arrivals 189/105. -/
theorem cell5_arrivals :
    iter 189 141006610 = 1 ∧ iter 105 1269059489 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 141006610 ↔ P 1269059489 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 188, value 2. -/
theorem cell5_meet : iter 188 141006610 = iter 188 1269059489 := by
  decide +kernel
/-- Cell 6 at j = 3825: u = 99 + 3825*128 = 489699, B = 282066706, arrivals 125/182. -/
theorem cell6_arrivals :
    iter 125 282066706 = 1 ∧ iter 182 2538600353 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 282066706 ↔ P 2538600353 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 282066706 ≠ iter k 2538600353 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 3825: u = 35 + 3825*256 = 979235, B = 564039442, arrivals 107/107. -/
theorem cell7_arrivals :
    iter 107 564039442 = 1 ∧ iter 107 5076354977 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 564039442 ↔ P 5076354977 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 17, value 84701450. -/
theorem cell7_meet : iter 17 564039442 = iter 17 5076354977 := by
  decide +kernel
/-- Cell 8 at j = 3825: u = 419 + 3825*512 = 1958819, B = 1128279826, arrivals 192/192. -/
theorem cell8_arrivals :
    iter 192 1128279826 = 1 ∧ iter 192 10154518433 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1128279826 ↔ P 10154518433 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 21, value 95306105. -/
theorem cell8_meet : iter 21 1128279826 = iter 21 10154518433 := by
  decide +kernel
/-- Cell 9 at j = 3825: u = 675 + 3825*1024 = 3917475, B = 2256465682, arrivals 109/109. -/
theorem cell9_arrivals :
    iter 109 2256465682 = 1 ∧ iter 109 20308191137 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2256465682 ↔ P 20308191137 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 22, value 95302136. -/
theorem cell9_meet : iter 22 2256465682 = iter 22 20308191137 := by
  decide +kernel
/-- Cell 10 at j = 3825: u = 163 + 3825*2048 = 7833763, B = 4512247570, arrivals 110/194. -/
theorem cell10_arrivals :
    iter 110 4512247570 = 1 ∧ iter 194 40610228129 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4512247570 ↔ P 40610228129 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 193, value 2. -/
theorem cell10_meet : iter 193 4512247570 = iter 193 40610228129 := by
  decide +kernel
/-- Cell 11 at j = 3825: u = 1187 + 3825*4096 = 15668387, B = 9024990994, arrivals 168/138. -/
theorem cell11_arrivals :
    iter 168 9024990994 = 1 ∧ iter 138 81224918945 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9024990994 ↔ P 81224918945 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 167, value 2. -/
theorem cell11_meet : iter 167 9024990994 = iter 167 81224918945 := by
  decide +kernel
/-- Cell 12 at j = 3825: u = 7331 + 3825*8192 = 31341731, B = 18052837138, arrivals 112/158. -/
theorem cell12_arrivals :
    iter 112 18052837138 = 1 ∧ iter 158 162475534241 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18052837138 ↔ P 162475534241 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 157, value 2. -/
theorem cell12_meet : iter 157 18052837138 = iter 157 162475534241 := by
  decide +kernel
/-- Cell 13 at j = 3825: u = 3235 + 3825*16384 = 62672035, B = 36099092242, arrivals 113/170. -/
theorem cell13_arrivals :
    iter 113 36099092242 = 1 ∧ iter 170 324891830177 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 36099092242 ↔ P 324891830177 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 36099092242 ≠ iter k 324891830177 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 3825: u = 11427 + 3825*32768 = 125349027, B = 72201039634, arrivals 141/141. -/
theorem cell14_arrivals :
    iter 141 72201039634 = 1 ∧ iter 141 649809356705 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 72201039634 ↔ P 649809356705 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 50, value 489009782. -/
theorem cell14_meet : iter 50 72201039634 = iter 50 649809356705 := by
  decide +kernel
/-- Cell 16 at j = 3825: u = 27811 + 3825*131072 = 501378211, B = 288793849618, arrivals 116/146. -/
theorem cell16_arrivals :
    iter 116 288793849618 = 1 ∧ iter 146 2599144646561 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 288793849618 ↔ P 2599144646561 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 145, value 2. -/
theorem cell16_meet : iter 145 288793849618 = iter 145 2599144646561 := by
  decide +kernel
/-- Cell 17 at j = 3825: u = 224419 + 3825*262144 = 1002925219, B = 577684926226, arrivals 201/239. -/
theorem cell17_arrivals :
    iter 201 577684926226 = 1 ∧ iter 239 5199164336033 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 577684926226 ↔ P 5199164336033 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 238, value 2. -/
theorem cell17_meet : iter 238 577684926226 = iter 238 5199164336033 := by
  decide +kernel
/-- Cell 18 at j = 3825: u = 93347 + 3825*524288 = 2005494947, B = 1155165089554, arrivals 156/156. -/
theorem cell18_arrivals :
    iter 156 1155165089554 = 1 ∧ iter 156 10396485805985 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1155165089554 ↔ P 10396485805985 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 49, value 193180430. -/
theorem cell18_meet : iter 49 1155165089554 = iter 49 10396485805985 := by
  decide +kernel
/-- Cell 28 at j = 3825: u = 409824419 + 3825*452984832 = 1733076806819, B = 998252240727826, arrivals 172/123. -/
theorem cell28_arrivals :
    iter 172 998252240727826 = 1 ∧ iter 123 8984270166550433 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 998252240727826 ↔ P 8984270166550433 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 998252240727826 ≠ iter k 8984270166550433 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 4 opposite-parity cells at j = 3825: [4, 6, 13, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 70513426 ≠ iter k 634620833 ∧
    iter k 282066706 ≠ iter k 2538600353 ∧
    iter k 36099092242 ≠ iter k 324891830177 ∧
    iter k 998252240727826 ≠ iter k 8984270166550433 :=
  ⟨cell4_never_meet k, cell6_never_meet k, cell13_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ3825
