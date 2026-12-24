set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2099.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2099, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2099 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2099.  For the 1 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2099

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










/-- Cell 0 at j = 2099: u = 0 + 2099*2 = 4198, B = 2418130, arrivals 134/126. -/
theorem cell0_arrivals :
    iter 134 2418130 = 1 ∧ iter 126 21763169 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2418130 ↔ P 21763169 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 133, value 2. -/
theorem cell0_meet : iter 133 2418130 = iter 133 21763169 := by
  decide +kernel
/-- Cell 1 at j = 2099: u = 1 + 2099*4 = 8397, B = 4836754, arrivals 51/173. -/
theorem cell1_arrivals :
    iter 51 4836754 = 1 ∧ iter 173 43530785 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4836754 ↔ P 43530785 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 172, value 2. -/
theorem cell1_meet : iter 172 4836754 = iter 172 43530785 := by
  decide +kernel
/-- Cell 2 at j = 2099: u = 7 + 2099*8 = 16799, B = 9676306, arrivals 117/231. -/
theorem cell2_arrivals :
    iter 117 9676306 = 1 ∧ iter 231 87086753 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9676306 ↔ P 87086753 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 230, value 2. -/
theorem cell2_meet : iter 230 9676306 = iter 230 87086753 := by
  decide +kernel
/-- Cell 3 at j = 2099: u = 11 + 2099*16 = 33595, B = 19350802, arrivals 129/67. -/
theorem cell3_arrivals :
    iter 129 19350802 = 1 ∧ iter 67 174157217 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19350802 ↔ P 174157217 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 128, value 2. -/
theorem cell3_meet : iter 128 19350802 = iter 128 174157217 := by
  decide +kernel
/-- Cell 4 at j = 2099: u = 19 + 2099*32 = 67187, B = 38699794, arrivals 84/100. -/
theorem cell4_arrivals :
    iter 84 38699794 = 1 ∧ iter 100 348298145 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 38699794 ↔ P 348298145 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 99, value 2. -/
theorem cell4_meet : iter 99 38699794 = iter 99 348298145 := by
  decide +kernel
/-- Cell 5 at j = 2099: u = 3 + 2099*64 = 134339, B = 77379346, arrivals 177/177. -/
theorem cell5_arrivals :
    iter 177 77379346 = 1 ∧ iter 177 696414113 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 77379346 ↔ P 696414113 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 84, value 11819. -/
theorem cell5_meet : iter 84 77379346 = iter 84 696414113 := by
  decide +kernel
/-- Cell 6 at j = 2099: u = 99 + 2099*128 = 268771, B = 154812178, arrivals 132/132. -/
theorem cell6_arrivals :
    iter 132 154812178 = 1 ∧ iter 132 1393309601 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 154812178 ↔ P 1393309601 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 69, value 1460. -/
theorem cell6_meet : iter 69 154812178 = iter 69 1393309601 := by
  decide +kernel
/-- Cell 7 at j = 2099: u = 35 + 2099*256 = 537379, B = 309530386, arrivals 225/225. -/
theorem cell7_arrivals :
    iter 225 309530386 = 1 ∧ iter 225 2785773473 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 309530386 ↔ P 2785773473 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 19, value 104584466. -/
theorem cell7_meet : iter 19 309530386 = iter 19 2785773473 := by
  decide +kernel
/-- Cell 8 at j = 2099: u = 419 + 2099*512 = 1075107, B = 619261714, arrivals 96/142. -/
theorem cell8_arrivals :
    iter 96 619261714 = 1 ∧ iter 142 5573355425 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 619261714 ↔ P 5573355425 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 141, value 2. -/
theorem cell8_meet : iter 141 619261714 = iter 141 5573355425 := by
  decide +kernel
/-- Cell 9 at j = 2099: u = 675 + 2099*1024 = 2150051, B = 1238429458, arrivals 162/200. -/
theorem cell9_arrivals :
    iter 162 1238429458 = 1 ∧ iter 200 11145865121 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1238429458 ↔ P 11145865121 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 199, value 2. -/
theorem cell9_meet : iter 199 1238429458 = iter 199 11145865121 := by
  decide +kernel
/-- Cell 10 at j = 2099: u = 163 + 2099*2048 = 4298915, B = 2476175122, arrivals 163/163. -/
theorem cell10_arrivals :
    iter 163 2476175122 = 1 ∧ iter 163 22285576097 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2476175122 ↔ P 22285576097 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 36, value 1551107. -/
theorem cell10_meet : iter 36 2476175122 = iter 36 22285576097 := by
  decide +kernel
/-- Cell 11 at j = 2099: u = 1187 + 2099*4096 = 8598691, B = 4952846098, arrivals 183/145. -/
theorem cell11_arrivals :
    iter 183 4952846098 = 1 ∧ iter 145 44575614881 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4952846098 ↔ P 44575614881 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 182, value 2. -/
theorem cell11_meet : iter 182 4952846098 = iter 182 44575614881 := by
  decide +kernel
/-- Cell 12 at j = 2099: u = 7331 + 2099*8192 = 17202339, B = 9908547346, arrivals 138/165. -/
theorem cell12_arrivals :
    iter 138 9908547346 = 1 ∧ iter 165 89176926113 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9908547346 ↔ P 89176926113 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 9908547346 ≠ iter k 89176926113 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 2099: u = 3235 + 2099*16384 = 34393251, B = 19810512658, arrivals 174/174. -/
theorem cell13_arrivals :
    iter 174 19810512658 = 1 ∧ iter 174 178294613921 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19810512658 ↔ P 178294613921 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 151, value 344. -/
theorem cell13_meet : iter 151 19810512658 = iter 151 178294613921 := by
  decide +kernel
/-- Cell 14 at j = 2099: u = 11427 + 2099*32768 = 68791459, B = 39623880466, arrivals 205/205. -/
theorem cell14_arrivals :
    iter 205 39623880466 = 1 ∧ iter 205 356614924193 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 39623880466 ↔ P 356614924193 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 67, value 13433564. -/
theorem cell14_meet : iter 67 39623880466 = iter 67 356614924193 := by
  decide +kernel
/-- Cell 16 at j = 2099: u = 27811 + 2099*131072 = 275147939, B = 158485212946, arrivals 169/169. -/
theorem cell16_arrivals :
    iter 169 158485212946 = 1 ∧ iter 169 1426366916513 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 158485212946 ↔ P 1426366916513 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 38, value 223373423. -/
theorem cell16_meet : iter 38 158485212946 = iter 38 1426366916513 := by
  decide +kernel
/-- Cell 17 at j = 2099: u = 224419 + 2099*262144 = 550464675, B = 317067652882, arrivals 178/170. -/
theorem cell17_arrivals :
    iter 178 317067652882 = 1 ∧ iter 170 2853608875937 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 317067652882 ↔ P 2853608875937 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 177, value 2. -/
theorem cell17_meet : iter 177 317067652882 = iter 177 2853608875937 := by
  decide +kernel
/-- Cell 18 at j = 2099: u = 93347 + 2099*524288 = 1100573859, B = 633930542866, arrivals 209/117. -/
theorem cell18_arrivals :
    iter 209 633930542866 = 1 ∧ iter 117 5705374885793 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 633930542866 ↔ P 5705374885793 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 208, value 2. -/
theorem cell18_meet : iter 208 633930542866 = iter 208 5705374885793 := by
  decide +kernel
/-- Cell 28 at j = 2099: u = 409824419 + 2099*452984832 = 951224986787, B = 547905592389394, arrivals 236/176. -/
theorem cell28_arrivals :
    iter 236 547905592389394 = 1 ∧ iter 176 4931150331504545 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 547905592389394 ↔ P 4931150331504545 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 235, value 2. -/
theorem cell28_meet : iter 235 547905592389394 = iter 235 4931150331504545 := by
  decide +kernel
/-- The 1 opposite-parity cells at j = 2099: [12]. -/
theorem never_meet_cells (k : Nat) :
    iter k 9908547346 ≠ iter k 89176926113 :=
  cell12_never_meet k

end GuardedOutstandingJ2099
