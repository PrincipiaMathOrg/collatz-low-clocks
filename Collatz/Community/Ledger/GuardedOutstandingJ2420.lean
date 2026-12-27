set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2420.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2420, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2420 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2420.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2420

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










/-- Cell 0 at j = 2420: u = 0 + 2420*2 = 4840, B = 2787922, arrivals 120/131. -/
theorem cell0_arrivals :
    iter 120 2787922 = 1 ∧ iter 131 25091297 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2787922 ↔ P 25091297 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 2787922 ≠ iter k 25091297 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 2420: u = 1 + 2420*4 = 9681, B = 5576338, arrivals 94/94. -/
theorem cell1_arrivals :
    iter 94 5576338 = 1 ∧ iter 94 50187041 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5576338 ↔ P 50187041 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 44, value 805727. -/
theorem cell1_meet : iter 44 5576338 = iter 44 50187041 := by
  decide +kernel
/-- Cell 2 at j = 2420: u = 7 + 2420*8 = 19367, B = 11155474, arrivals 114/122. -/
theorem cell2_arrivals :
    iter 114 11155474 = 1 ∧ iter 122 100399265 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11155474 ↔ P 100399265 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 121, value 2. -/
theorem cell2_meet : iter 121 11155474 = iter 121 100399265 := by
  decide +kernel
/-- Cell 3 at j = 2420: u = 11 + 2420*16 = 38731, B = 22309138, arrivals 180/123. -/
theorem cell3_arrivals :
    iter 180 22309138 = 1 ∧ iter 123 200782241 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 22309138 ↔ P 200782241 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 22309138 ≠ iter k 200782241 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 2420: u = 19 + 2420*32 = 77459, B = 44616466, arrivals 200/97. -/
theorem cell4_arrivals :
    iter 200 44616466 = 1 ∧ iter 97 401548193 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 44616466 ↔ P 401548193 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 44616466 ≠ iter k 401548193 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 2420: u = 3 + 2420*64 = 154883, B = 89212690, arrivals 209/136. -/
theorem cell5_arrivals :
    iter 209 89212690 = 1 ∧ iter 136 802914209 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 89212690 ↔ P 802914209 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 89212690 ≠ iter k 802914209 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 2420: u = 99 + 2420*128 = 309859, B = 178478866, arrivals 99/183. -/
theorem cell6_arrivals :
    iter 99 178478866 = 1 ∧ iter 183 1606309793 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 178478866 ↔ P 1606309793 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 182, value 2. -/
theorem cell6_meet : iter 182 178478866 = iter 182 1606309793 := by
  decide +kernel
/-- Cell 7 at j = 2420: u = 35 + 2420*256 = 619555, B = 356863762, arrivals 127/127. -/
theorem cell7_arrivals :
    iter 127 356863762 = 1 ∧ iter 127 3211773857 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 356863762 ↔ P 3211773857 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 35726672. -/
theorem cell7_meet : iter 16 356863762 = iter 16 3211773857 := by
  decide +kernel
/-- Cell 8 at j = 2420: u = 419 + 2420*512 = 1239459, B = 713928466, arrivals 131/101. -/
theorem cell8_arrivals :
    iter 131 713928466 = 1 ∧ iter 101 6425356193 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 713928466 ↔ P 6425356193 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 130, value 2. -/
theorem cell8_meet : iter 130 713928466 = iter 130 6425356193 := by
  decide +kernel
/-- Cell 9 at j = 2420: u = 675 + 2420*1024 = 2478755, B = 1427762962, arrivals 132/132. -/
theorem cell9_arrivals :
    iter 132 1427762962 = 1 ∧ iter 132 12849866657 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1427762962 ↔ P 12849866657 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 55, value 906572. -/
theorem cell9_meet : iter 55 1427762962 = iter 55 12849866657 := by
  decide +kernel
/-- Cell 10 at j = 2420: u = 163 + 2420*2048 = 4956323, B = 2854842130, arrivals 214/152. -/
theorem cell10_arrivals :
    iter 214 2854842130 = 1 ∧ iter 152 25693579169 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2854842130 ↔ P 25693579169 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 213, value 2. -/
theorem cell10_meet : iter 213 2854842130 = iter 213 25693579169 := by
  decide +kernel
/-- Cell 11 at j = 2420: u = 1187 + 2420*4096 = 9913507, B = 5710180114, arrivals 142/142. -/
theorem cell11_arrivals :
    iter 142 5710180114 = 1 ∧ iter 142 51391621025 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5710180114 ↔ P 51391621025 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 24, value 60292559. -/
theorem cell11_meet : iter 24 5710180114 = iter 24 51391621025 := by
  decide +kernel
/-- Cell 12 at j = 2420: u = 7331 + 2420*8192 = 19831971, B = 11423215378, arrivals 105/132. -/
theorem cell12_arrivals :
    iter 105 11423215378 = 1 ∧ iter 132 102808938401 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11423215378 ↔ P 102808938401 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 11423215378 ≠ iter k 102808938401 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 2420: u = 3235 + 2420*16384 = 39652515, B = 22839848722, arrivals 190/190. -/
theorem cell13_arrivals :
    iter 190 22839848722 = 1 ∧ iter 190 205558638497 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 22839848722 ↔ P 205558638497 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 77, value 446519081. -/
theorem cell13_meet : iter 77 22839848722 = iter 77 205558638497 := by
  decide +kernel
/-- Cell 14 at j = 2420: u = 11427 + 2420*32768 = 79309987, B = 45682552594, arrivals 153/191. -/
theorem cell14_arrivals :
    iter 153 45682552594 = 1 ∧ iter 191 411142973345 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 45682552594 ↔ P 411142973345 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 190, value 2. -/
theorem cell14_meet : iter 190 45682552594 = iter 190 411142973345 := by
  decide +kernel
/-- Cell 16 at j = 2420: u = 27811 + 2420*131072 = 317222051, B = 182719901458, arrivals 147/147. -/
theorem cell16_arrivals :
    iter 147 182719901458 = 1 ∧ iter 147 1644479113121 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 182719901458 ↔ P 1644479113121 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 34, value 457831928. -/
theorem cell16_meet : iter 34 182719901458 = iter 34 1644479113121 := by
  decide +kernel
/-- Cell 17 at j = 2420: u = 224419 + 2420*262144 = 634612899, B = 365537029906, arrivals 194/110. -/
theorem cell17_arrivals :
    iter 194 365537029906 = 1 ∧ iter 110 3289833269153 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 365537029906 ↔ P 3289833269153 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 193, value 2. -/
theorem cell17_meet : iter 193 365537029906 = iter 193 3289833269153 := by
  decide +kernel
/-- Cell 18 at j = 2420: u = 93347 + 2420*524288 = 1268870307, B = 730869296914, arrivals 138/141. -/
theorem cell18_arrivals :
    iter 138 730869296914 = 1 ∧ iter 141 6577823672225 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 730869296914 ↔ P 6577823672225 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 730869296914 ≠ iter k 6577823672225 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 2420: u = 409824419 + 2420*452984832 = 1096633117859, B = 631660675886866, arrivals 227/257. -/
theorem cell28_arrivals :
    iter 227 631660675886866 = 1 ∧ iter 257 5684946082981793 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 631660675886866 ↔ P 5684946082981793 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 256, value 2. -/
theorem cell28_meet : iter 256 631660675886866 = iter 256 5684946082981793 := by
  decide +kernel
/-- The 6 opposite-parity cells at j = 2420: [0, 3, 4, 5, 12, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 2787922 ≠ iter k 25091297 ∧
    iter k 22309138 ≠ iter k 200782241 ∧
    iter k 44616466 ≠ iter k 401548193 ∧
    iter k 89212690 ≠ iter k 802914209 ∧
    iter k 11423215378 ≠ iter k 102808938401 ∧
    iter k 730869296914 ≠ iter k 6577823672225 :=
  ⟨cell0_never_meet k, cell3_never_meet k, cell4_never_meet k, cell5_never_meet k, cell12_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ2420
