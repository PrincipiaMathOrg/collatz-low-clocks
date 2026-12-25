set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 635.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 635, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 635 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 635.  For the 5 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ635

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










/-- Cell 0 at j = 635: u = 0 + 635*2 = 1270, B = 731602, arrivals 118/110. -/
theorem cell0_arrivals :
    iter 118 731602 = 1 ∧ iter 110 6584417 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 731602 ↔ P 6584417 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 117, value 2. -/
theorem cell0_meet : iter 117 731602 = iter 117 6584417 := by
  decide +kernel
/-- Cell 1 at j = 635: u = 1 + 635*4 = 2541, B = 1463698, arrivals 119/65. -/
theorem cell1_arrivals :
    iter 119 1463698 = 1 ∧ iter 65 13173281 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1463698 ↔ P 13173281 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 118, value 2. -/
theorem cell1_meet : iter 118 1463698 = iter 118 13173281 := by
  decide +kernel
/-- Cell 2 at j = 635: u = 7 + 635*8 = 5087, B = 2930194, arrivals 139/82. -/
theorem cell2_arrivals :
    iter 139 2930194 = 1 ∧ iter 82 26371745 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2930194 ↔ P 26371745 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 2930194 ≠ iter k 26371745 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 635: u = 11 + 635*16 = 10171, B = 5858578, arrivals 148/132. -/
theorem cell3_arrivals :
    iter 148 5858578 = 1 ∧ iter 132 52727201 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5858578 ↔ P 52727201 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 147, value 2. -/
theorem cell3_meet : iter 147 5858578 = iter 147 52727201 := by
  decide +kernel
/-- Cell 4 at j = 635: u = 19 + 635*32 = 20339, B = 11715346, arrivals 103/133. -/
theorem cell4_arrivals :
    iter 103 11715346 = 1 ∧ iter 133 105438113 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11715346 ↔ P 105438113 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 132, value 2. -/
theorem cell4_meet : iter 132 11715346 = iter 132 105438113 := by
  decide +kernel
/-- Cell 5 at j = 635: u = 3 + 635*64 = 40643, B = 23410450, arrivals 85/188. -/
theorem cell5_arrivals :
    iter 85 23410450 = 1 ∧ iter 188 210694049 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 23410450 ↔ P 210694049 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 23410450 ≠ iter k 210694049 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 635: u = 99 + 635*128 = 81379, B = 46874386, arrivals 89/132. -/
theorem cell6_arrivals :
    iter 89 46874386 = 1 ∧ iter 132 421869473 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 46874386 ↔ P 421869473 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 46874386 ≠ iter k 421869473 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 635: u = 35 + 635*256 = 162595, B = 93654802, arrivals 209/209. -/
theorem cell7_arrivals :
    iter 209 93654802 = 1 ∧ iter 209 842893217 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 93654802 ↔ P 842893217 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 21, value 71199425. -/
theorem cell7_meet : iter 21 93654802 = iter 21 842893217 := by
  decide +kernel
/-- Cell 8 at j = 635: u = 419 + 635*512 = 325539, B = 187510546, arrivals 72/153. -/
theorem cell8_arrivals :
    iter 72 187510546 = 1 ∧ iter 153 1687594913 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 187510546 ↔ P 1687594913 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 187510546 ≠ iter k 1687594913 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 635: u = 675 + 635*1024 = 650915, B = 374927122, arrivals 154/122. -/
theorem cell9_arrivals :
    iter 154 374927122 = 1 ∧ iter 122 3374344097 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 374927122 ↔ P 3374344097 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 153, value 2. -/
theorem cell9_meet : iter 153 374927122 = iter 153 3374344097 := by
  decide +kernel
/-- Cell 10 at j = 635: u = 163 + 635*2048 = 1300643, B = 749170450, arrivals 193/109. -/
theorem cell10_arrivals :
    iter 193 749170450 = 1 ∧ iter 109 6742534049 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 749170450 ↔ P 6742534049 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 192, value 2. -/
theorem cell10_meet : iter 192 749170450 = iter 192 6742534049 := by
  decide +kernel
/-- Cell 11 at j = 635: u = 1187 + 635*4096 = 2602147, B = 1498836754, arrivals 94/124. -/
theorem cell11_arrivals :
    iter 94 1498836754 = 1 ∧ iter 124 13489530785 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1498836754 ↔ P 13489530785 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 123, value 2. -/
theorem cell11_meet : iter 123 1498836754 = iter 123 13489530785 := by
  decide +kernel
/-- Cell 12 at j = 635: u = 7331 + 635*8192 = 5209251, B = 3000528658, arrivals 111/111. -/
theorem cell12_arrivals :
    iter 111 3000528658 = 1 ∧ iter 111 27004757921 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3000528658 ↔ P 27004757921 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 55, value 1905212. -/
theorem cell12_meet : iter 55 3000528658 = iter 55 27004757921 := by
  decide +kernel
/-- Cell 13 at j = 635: u = 3235 + 635*16384 = 10407075, B = 5994475282, arrivals 126/126. -/
theorem cell13_arrivals :
    iter 126 5994475282 = 1 ∧ iter 126 53950277537 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5994475282 ↔ P 53950277537 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 119, value 128. -/
theorem cell13_meet : iter 119 5994475282 = iter 119 53950277537 := by
  decide +kernel
/-- Cell 14 at j = 635: u = 11427 + 635*32768 = 20819107, B = 11991805714, arrivals 143/127. -/
theorem cell14_arrivals :
    iter 143 11991805714 = 1 ∧ iter 127 107926251425 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11991805714 ↔ P 107926251425 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 142, value 2. -/
theorem cell14_meet : iter 142 11991805714 = iter 142 107926251425 := by
  decide +kernel
/-- Cell 16 at j = 635: u = 27811 + 635*131072 = 83258531, B = 47956913938, arrivals 96/96. -/
theorem cell16_arrivals :
    iter 96 47956913938 = 1 ∧ iter 96 431612225441 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 47956913938 ↔ P 431612225441 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 28, value 94943756. -/
theorem cell16_meet : iter 28 47956913938 = iter 28 431612225441 := by
  decide +kernel
/-- Cell 17 at j = 635: u = 224419 + 635*262144 = 166685859, B = 96011054866, arrivals 200/154. -/
theorem cell17_arrivals :
    iter 200 96011054866 = 1 ∧ iter 154 864099493793 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 96011054866 ↔ P 864099493793 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 199, value 2. -/
theorem cell17_meet : iter 199 96011054866 = iter 199 864099493793 := by
  decide +kernel
/-- Cell 18 at j = 635: u = 93347 + 635*524288 = 333016227, B = 191817346834, arrivals 174/174. -/
theorem cell18_arrivals :
    iter 174 191817346834 = 1 ∧ iter 174 1726356121505 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 191817346834 ↔ P 1726356121505 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 81, value 11909. -/
theorem cell18_meet : iter 81 191817346834 = iter 81 1726356121505 := by
  decide +kernel
/-- Cell 28 at j = 635: u = 409824419 + 635*452984832 = 288055192739, B = 165919791017746, arrivals 225/328. -/
theorem cell28_arrivals :
    iter 225 165919791017746 = 1 ∧ iter 328 1493278119159713 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 165919791017746 ↔ P 1493278119159713 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 165919791017746 ≠ iter k 1493278119159713 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 5 opposite-parity cells at j = 635: [2, 5, 6, 8, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 2930194 ≠ iter k 26371745 ∧
    iter k 23410450 ≠ iter k 210694049 ∧
    iter k 46874386 ≠ iter k 421869473 ∧
    iter k 187510546 ≠ iter k 1687594913 ∧
    iter k 165919791017746 ≠ iter k 1493278119159713 :=
  ⟨cell2_never_meet k, cell5_never_meet k, cell6_never_meet k, cell8_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ635
