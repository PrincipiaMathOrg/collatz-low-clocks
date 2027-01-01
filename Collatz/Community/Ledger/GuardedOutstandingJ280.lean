set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 280.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 280, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 280 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 280.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ280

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










/-- Cell 0 at j = 280: u = 0 + 280*2 = 560, B = 322642, arrivals 120/85. -/
theorem cell0_arrivals :
    iter 120 322642 = 1 ∧ iter 85 2903777 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 322642 ↔ P 2903777 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 322642 ≠ iter k 2903777 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 280: u = 1 + 280*4 = 1121, B = 645778, arrivals 121/113. -/
theorem cell1_arrivals :
    iter 121 645778 = 1 ∧ iter 113 5812001 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 645778 ↔ P 5812001 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 120, value 2. -/
theorem cell1_meet : iter 120 645778 = iter 120 5812001 := by
  decide +kernel
/-- Cell 2 at j = 280: u = 7 + 280*8 = 2247, B = 1294354, arrivals 122/114. -/
theorem cell2_arrivals :
    iter 122 1294354 = 1 ∧ iter 114 11649185 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1294354 ↔ P 11649185 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 121, value 2. -/
theorem cell2_meet : iter 121 1294354 = iter 121 11649185 := by
  decide +kernel
/-- Cell 3 at j = 280: u = 11 + 280*16 = 4491, B = 2586898, arrivals 77/180. -/
theorem cell3_arrivals :
    iter 77 2586898 = 1 ∧ iter 180 23282081 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2586898 ↔ P 23282081 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 2586898 ≠ iter k 23282081 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 280: u = 19 + 280*32 = 8979, B = 5171986, arrivals 181/181. -/
theorem cell4_arrivals :
    iter 181 5171986 = 1 ∧ iter 181 46547873 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5171986 ↔ P 46547873 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 21, value 436880. -/
theorem cell4_meet : iter 21 5171986 = iter 21 46547873 := by
  decide +kernel
/-- Cell 5 at j = 280: u = 3 + 280*64 = 17923, B = 10323730, arrivals 90/90. -/
theorem cell5_arrivals :
    iter 90 10323730 = 1 ∧ iter 90 92913569 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10323730 ↔ P 92913569 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 23, value 1962110. -/
theorem cell5_meet : iter 23 10323730 = iter 23 92913569 := by
  decide +kernel
/-- Cell 6 at j = 280: u = 99 + 280*128 = 35939, B = 20700946, arrivals 145/126. -/
theorem cell6_arrivals :
    iter 145 20700946 = 1 ∧ iter 126 186308513 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 20700946 ↔ P 186308513 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 20700946 ≠ iter k 186308513 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 280: u = 35 + 280*256 = 71715, B = 41307922, arrivals 73/73. -/
theorem cell7_arrivals :
    iter 73 41307922 = 1 ∧ iter 73 371771297 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 41307922 ↔ P 371771297 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 4135457. -/
theorem cell7_meet : iter 16 41307922 = iter 16 371771297 := by
  decide +kernel
/-- Cell 8 at j = 280: u = 419 + 280*512 = 143779, B = 82816786, arrivals 101/101. -/
theorem cell8_arrivals :
    iter 101 82816786 = 1 ∧ iter 101 745351073 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 82816786 ↔ P 745351073 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 18, value 6218273. -/
theorem cell8_meet : iter 18 82816786 = iter 18 745351073 := by
  decide +kernel
/-- Cell 9 at j = 280: u = 675 + 280*1024 = 287395, B = 165539602, arrivals 75/75. -/
theorem cell9_arrivals :
    iter 75 165539602 = 1 ∧ iter 75 1489856417 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 165539602 ↔ P 1489856417 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 25, value 2621846. -/
theorem cell9_meet : iter 25 165539602 = iter 25 1489856417 := by
  decide +kernel
/-- Cell 10 at j = 280: u = 163 + 280*2048 = 573603, B = 330395410, arrivals 92/187. -/
theorem cell10_arrivals :
    iter 92 330395410 = 1 ∧ iter 187 2973558689 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 330395410 ↔ P 2973558689 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 330395410 ≠ iter k 2973558689 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 280: u = 1187 + 280*4096 = 1148067, B = 661286674, arrivals 131/131. -/
theorem cell11_arrivals :
    iter 131 661286674 = 1 ∧ iter 131 5951580065 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 661286674 ↔ P 5951580065 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 51, value 248825. -/
theorem cell11_meet : iter 51 661286674 = iter 51 5951580065 := by
  decide +kernel
/-- Cell 12 at j = 280: u = 7331 + 280*8192 = 2301091, B = 1325428498, arrivals 78/105. -/
theorem cell12_arrivals :
    iter 78 1325428498 = 1 ∧ iter 105 11928856481 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1325428498 ↔ P 11928856481 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 1325428498 ≠ iter k 11928856481 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 280: u = 3235 + 280*16384 = 4590755, B = 2644274962, arrivals 98/179. -/
theorem cell13_arrivals :
    iter 98 2644274962 = 1 ∧ iter 179 23798474657 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2644274962 ↔ P 23798474657 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 2644274962 ≠ iter k 23798474657 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 280: u = 11427 + 280*32768 = 9186467, B = 5291405074, arrivals 80/134. -/
theorem cell14_arrivals :
    iter 80 5291405074 = 1 ∧ iter 134 47622645665 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5291405074 ↔ P 47622645665 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 133, value 2. -/
theorem cell14_meet : iter 133 5291405074 = iter 133 47622645665 := by
  decide +kernel
/-- Cell 16 at j = 280: u = 27811 + 280*131072 = 36727971, B = 21155311378, arrivals 201/193. -/
theorem cell16_arrivals :
    iter 201 21155311378 = 1 ∧ iter 193 190397802401 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 21155311378 ↔ P 190397802401 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 200, value 2. -/
theorem cell16_meet : iter 200 21155311378 = iter 200 190397802401 := by
  decide +kernel
/-- Cell 17 at j = 280: u = 224419 + 280*262144 = 73624739, B = 42407849746, arrivals 129/132. -/
theorem cell17_arrivals :
    iter 129 42407849746 = 1 ∧ iter 132 381670647713 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 42407849746 ↔ P 381670647713 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 42407849746 ≠ iter k 381670647713 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 280: u = 93347 + 280*524288 = 146893987, B = 84610936594, arrivals 138/138. -/
theorem cell18_arrivals :
    iter 138 84610936594 = 1 ∧ iter 138 761498429345 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 84610936594 ↔ P 761498429345 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 120, value 101. -/
theorem cell18_meet : iter 120 84610936594 = iter 120 761498429345 := by
  decide +kernel
/-- Cell 28 at j = 280: u = 409824419 + 280*452984832 = 127245577379, B = 73293452570386, arrivals 154/265. -/
theorem cell28_arrivals :
    iter 154 73293452570386 = 1 ∧ iter 265 659641073133473 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 73293452570386 ↔ P 659641073133473 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 73293452570386 ≠ iter k 659641073133473 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 8 opposite-parity cells at j = 280: [0, 3, 6, 10, 12, 13, 17, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 322642 ≠ iter k 2903777 ∧
    iter k 2586898 ≠ iter k 23282081 ∧
    iter k 20700946 ≠ iter k 186308513 ∧
    iter k 330395410 ≠ iter k 2973558689 ∧
    iter k 1325428498 ≠ iter k 11928856481 ∧
    iter k 2644274962 ≠ iter k 23798474657 ∧
    iter k 42407849746 ≠ iter k 381670647713 ∧
    iter k 73293452570386 ≠ iter k 659641073133473 :=
  ⟨cell0_never_meet k, cell3_never_meet k, cell6_never_meet k, cell10_never_meet k, cell12_never_meet k, cell13_never_meet k, cell17_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ280
