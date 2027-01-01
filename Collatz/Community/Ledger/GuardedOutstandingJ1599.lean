set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1599.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1599, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1599 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1599.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1599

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










/-- Cell 0 at j = 1599: u = 0 + 1599*2 = 3198, B = 1842130, arrivals 94/124. -/
theorem cell0_arrivals :
    iter 94 1842130 = 1 ∧ iter 124 16579169 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1842130 ↔ P 16579169 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 123, value 2. -/
theorem cell0_meet : iter 123 1842130 = iter 123 16579169 := by
  decide +kernel
/-- Cell 1 at j = 1599: u = 1 + 1599*4 = 6397, B = 3684754, arrivals 95/114. -/
theorem cell1_arrivals :
    iter 95 3684754 = 1 ∧ iter 114 33162785 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3684754 ↔ P 33162785 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 3684754 ≠ iter k 33162785 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 1599: u = 7 + 1599*8 = 12799, B = 7372306, arrivals 96/96. -/
theorem cell2_arrivals :
    iter 96 7372306 = 1 ∧ iter 96 66350753 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7372306 ↔ P 66350753 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 55, value 4682. -/
theorem cell2_meet : iter 55 7372306 = iter 55 66350753 := by
  decide +kernel
/-- Cell 3 at j = 1599: u = 11 + 1599*16 = 25595, B = 14742802, arrivals 97/89. -/
theorem cell3_arrivals :
    iter 97 14742802 = 1 ∧ iter 89 132685217 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14742802 ↔ P 132685217 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 96, value 2. -/
theorem cell3_meet : iter 96 14742802 = iter 96 132685217 := by
  decide +kernel
/-- Cell 4 at j = 1599: u = 19 + 1599*32 = 51187, B = 29483794, arrivals 109/90. -/
theorem cell4_arrivals :
    iter 109 29483794 = 1 ∧ iter 90 265354145 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 29483794 ↔ P 265354145 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 29483794 ≠ iter k 265354145 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 1599: u = 3 + 1599*64 = 102339, B = 58947346, arrivals 137/194. -/
theorem cell5_arrivals :
    iter 137 58947346 = 1 ∧ iter 194 530526113 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 58947346 ↔ P 530526113 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 58947346 ≠ iter k 530526113 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 1599: u = 99 + 1599*128 = 204771, B = 117948178, arrivals 176/138. -/
theorem cell6_arrivals :
    iter 176 117948178 = 1 ∧ iter 138 1061533601 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 117948178 ↔ P 1061533601 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 175, value 2. -/
theorem cell6_meet : iter 175 117948178 = iter 175 1061533601 := by
  decide +kernel
/-- Cell 7 at j = 1599: u = 35 + 1599*256 = 409379, B = 235802386, arrivals 177/177. -/
theorem cell7_arrivals :
    iter 177 235802386 = 1 ∧ iter 177 2122221473 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 235802386 ↔ P 2122221473 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 18, value 53115446. -/
theorem cell7_meet : iter 18 235802386 = iter 18 2122221473 := by
  decide +kernel
/-- Cell 8 at j = 1599: u = 419 + 1599*512 = 819107, B = 471805714, arrivals 178/178. -/
theorem cell8_arrivals :
    iter 178 471805714 = 1 ∧ iter 178 4246251425 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 471805714 ↔ P 4246251425 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 118, value 182. -/
theorem cell8_meet : iter 118 471805714 = iter 118 4246251425 := by
  decide +kernel
/-- Cell 9 at j = 1599: u = 675 + 1599*1024 = 1638051, B = 943517458, arrivals 117/122. -/
theorem cell9_arrivals :
    iter 117 943517458 = 1 ∧ iter 122 8491657121 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 943517458 ↔ P 8491657121 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 943517458 ≠ iter k 8491657121 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 1599: u = 163 + 1599*2048 = 3274915, B = 1886351122, arrivals 202/142. -/
theorem cell10_arrivals :
    iter 202 1886351122 = 1 ∧ iter 142 16977160097 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1886351122 ↔ P 16977160097 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 201, value 2. -/
theorem cell10_meet : iter 201 1886351122 = iter 201 16977160097 := by
  decide +kernel
/-- Cell 11 at j = 1599: u = 1187 + 1599*4096 = 6550691, B = 3773198098, arrivals 86/189. -/
theorem cell11_arrivals :
    iter 86 3773198098 = 1 ∧ iter 189 33958782881 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3773198098 ↔ P 33958782881 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 3773198098 ≠ iter k 33958782881 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 1599: u = 7331 + 1599*8192 = 13106339, B = 7549251346, arrivals 98/209. -/
theorem cell12_arrivals :
    iter 98 7549251346 = 1 ∧ iter 209 67943262113 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7549251346 ↔ P 67943262113 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 7549251346 ≠ iter k 67943262113 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 1599: u = 3235 + 1599*16384 = 26201251, B = 15091920658, arrivals 99/145. -/
theorem cell13_arrivals :
    iter 99 15091920658 = 1 ∧ iter 145 135827285921 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15091920658 ↔ P 135827285921 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 144, value 2. -/
theorem cell13_meet : iter 144 15091920658 = iter 144 135827285921 := by
  decide +kernel
/-- Cell 14 at j = 1599: u = 11427 + 1599*32768 = 52407459, B = 30186696466, arrivals 122/184. -/
theorem cell14_arrivals :
    iter 122 30186696466 = 1 ∧ iter 184 271680268193 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 30186696466 ↔ P 271680268193 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 183, value 2. -/
theorem cell14_meet : iter 183 30186696466 = iter 183 271680268193 := by
  decide +kernel
/-- Cell 16 at j = 1599: u = 27811 + 1599*131072 = 209611939, B = 120736476946, arrivals 91/251. -/
theorem cell16_arrivals :
    iter 91 120736476946 = 1 ∧ iter 251 1086628292513 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 120736476946 ↔ P 1086628292513 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 250, value 2. -/
theorem cell16_meet : iter 250 120736476946 = iter 250 1086628292513 := by
  decide +kernel
/-- Cell 17 at j = 1599: u = 224419 + 1599*262144 = 419392675, B = 241570180882, arrivals 141/157. -/
theorem cell17_arrivals :
    iter 141 241570180882 = 1 ∧ iter 157 2174131627937 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 241570180882 ↔ P 2174131627937 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 156, value 2. -/
theorem cell17_meet : iter 156 241570180882 = iter 156 2174131627937 := by
  decide +kernel
/-- Cell 18 at j = 1599: u = 93347 + 1599*524288 = 838429859, B = 482935598866, arrivals 131/318. -/
theorem cell18_arrivals :
    iter 131 482935598866 = 1 ∧ iter 318 4346420389793 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 482935598866 ↔ P 4346420389793 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 482935598866 ≠ iter k 4346420389793 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 1599: u = 409824419 + 1599*452984832 = 724732570787, B = 417445960773394, arrivals 212/239. -/
theorem cell28_arrivals :
    iter 212 417445960773394 = 1 ∧ iter 239 3757013646960545 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 417445960773394 ↔ P 3757013646960545 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 417445960773394 ≠ iter k 3757013646960545 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 8 opposite-parity cells at j = 1599: [1, 4, 5, 9, 11, 12, 18, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 3684754 ≠ iter k 33162785 ∧
    iter k 29483794 ≠ iter k 265354145 ∧
    iter k 58947346 ≠ iter k 530526113 ∧
    iter k 943517458 ≠ iter k 8491657121 ∧
    iter k 3773198098 ≠ iter k 33958782881 ∧
    iter k 7549251346 ≠ iter k 67943262113 ∧
    iter k 482935598866 ≠ iter k 4346420389793 ∧
    iter k 417445960773394 ≠ iter k 3757013646960545 :=
  ⟨cell1_never_meet k, cell4_never_meet k, cell5_never_meet k, cell9_never_meet k, cell11_never_meet k, cell12_never_meet k, cell18_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ1599
