set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2082.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2082, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2082 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2082.  For the 5 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2082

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










/-- Cell 0 at j = 2082: u = 0 + 2082*2 = 4164, B = 2398546, arrivals 126/96. -/
theorem cell0_arrivals :
    iter 126 2398546 = 1 ∧ iter 96 21586913 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2398546 ↔ P 21586913 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 125, value 2. -/
theorem cell0_meet : iter 125 2398546 = iter 125 21586913 := by
  decide +kernel
/-- Cell 1 at j = 2082: u = 1 + 2082*4 = 8329, B = 4797586, arrivals 116/116. -/
theorem cell1_arrivals :
    iter 116 4797586 = 1 ∧ iter 116 43178273 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4797586 ↔ P 43178273 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 34, value 36065. -/
theorem cell1_meet : iter 34 4797586 = iter 34 43178273 := by
  decide +kernel
/-- Cell 2 at j = 2082: u = 7 + 2082*8 = 16663, B = 9597970, arrivals 136/98. -/
theorem cell2_arrivals :
    iter 136 9597970 = 1 ∧ iter 98 86381729 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9597970 ↔ P 86381729 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 135, value 2. -/
theorem cell2_meet : iter 135 9597970 = iter 135 86381729 := by
  decide +kernel
/-- Cell 3 at j = 2082: u = 11 + 2082*16 = 33323, B = 19194130, arrivals 118/99. -/
theorem cell3_arrivals :
    iter 118 19194130 = 1 ∧ iter 99 172747169 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19194130 ↔ P 172747169 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 19194130 ≠ iter k 172747169 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 2082: u = 19 + 2082*32 = 66643, B = 38386450, arrivals 100/119. -/
theorem cell4_arrivals :
    iter 100 38386450 = 1 ∧ iter 119 345478049 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 38386450 ↔ P 345478049 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 38386450 ≠ iter k 345478049 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 2082: u = 3 + 2082*64 = 133251, B = 76752658, arrivals 101/101. -/
theorem cell5_arrivals :
    iter 101 76752658 = 1 ∧ iter 101 690773921 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 76752658 ↔ P 690773921 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 38, value 324533. -/
theorem cell5_meet : iter 38 76752658 = iter 38 690773921 := by
  decide +kernel
/-- Cell 6 at j = 2082: u = 99 + 2082*128 = 266595, B = 153558802, arrivals 151/170. -/
theorem cell6_arrivals :
    iter 151 153558802 = 1 ∧ iter 170 1382029217 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 153558802 ↔ P 1382029217 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 153558802 ≠ iter k 1382029217 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 2082: u = 35 + 2082*256 = 533027, B = 307023634, arrivals 87/103. -/
theorem cell7_arrivals :
    iter 87 307023634 = 1 ∧ iter 103 2763212705 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 307023634 ↔ P 2763212705 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 102, value 2. -/
theorem cell7_meet : iter 102 307023634 = iter 102 2763212705 := by
  decide +kernel
/-- Cell 8 at j = 2082: u = 419 + 2082*512 = 1066403, B = 614248210, arrivals 153/123. -/
theorem cell8_arrivals :
    iter 153 614248210 = 1 ∧ iter 123 5528233889 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 614248210 ↔ P 5528233889 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 152, value 2. -/
theorem cell8_meet : iter 152 614248210 = iter 152 5528233889 := by
  decide +kernel
/-- Cell 9 at j = 2082: u = 675 + 2082*1024 = 2132643, B = 1228402450, arrivals 108/108. -/
theorem cell9_arrivals :
    iter 108 1228402450 = 1 ∧ iter 108 11055622049 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1228402450 ↔ P 11055622049 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 56, value 129998. -/
theorem cell9_meet : iter 56 1228402450 = iter 56 11055622049 := by
  decide +kernel
/-- Cell 10 at j = 2082: u = 163 + 2082*2048 = 4264099, B = 2456121106, arrivals 106/201. -/
theorem cell10_arrivals :
    iter 106 2456121106 = 1 ∧ iter 201 22105089953 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2456121106 ↔ P 22105089953 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 2456121106 ≠ iter k 22105089953 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 2082: u = 1187 + 2082*4096 = 8529059, B = 4912738066, arrivals 107/175. -/
theorem cell11_arrivals :
    iter 107 4912738066 = 1 ∧ iter 175 44214642593 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4912738066 ↔ P 44214642593 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 174, value 2. -/
theorem cell11_meet : iter 174 4912738066 = iter 174 44214642593 := by
  decide +kernel
/-- Cell 12 at j = 2082: u = 7331 + 2082*8192 = 17063075, B = 9828331282, arrivals 127/127. -/
theorem cell12_arrivals :
    iter 127 9828331282 = 1 ∧ iter 127 88454981537 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9828331282 ↔ P 88454981537 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 39, value 20778482. -/
theorem cell12_meet : iter 39 9828331282 = iter 39 88454981537 := by
  decide +kernel
/-- Cell 13 at j = 2082: u = 3235 + 2082*16384 = 34114723, B = 19650080530, arrivals 185/93. -/
theorem cell13_arrivals :
    iter 185 19650080530 = 1 ∧ iter 93 176850724769 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19650080530 ↔ P 176850724769 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 184, value 2. -/
theorem cell13_meet : iter 184 19650080530 = iter 184 176850724769 := by
  decide +kernel
/-- Cell 14 at j = 2082: u = 11427 + 2082*32768 = 68234403, B = 39303016210, arrivals 110/159. -/
theorem cell14_arrivals :
    iter 110 39303016210 = 1 ∧ iter 159 353727145889 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 39303016210 ↔ P 353727145889 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 39303016210 ≠ iter k 353727145889 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 2082: u = 27811 + 2082*131072 = 272919715, B = 157201755922, arrivals 188/188. -/
theorem cell16_arrivals :
    iter 188 157201755922 = 1 ∧ iter 188 1414815803297 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 157201755922 ↔ P 1414815803297 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 87, value 1000424. -/
theorem cell16_meet : iter 87 157201755922 = iter 87 1414815803297 := by
  decide +kernel
/-- Cell 17 at j = 2082: u = 224419 + 2082*262144 = 546008227, B = 314500738834, arrivals 197/197. -/
theorem cell17_arrivals :
    iter 197 314500738834 = 1 ∧ iter 197 2830506649505 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 314500738834 ↔ P 2830506649505 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 69, value 2961785. -/
theorem cell17_meet : iter 69 314500738834 = iter 69 2830506649505 := by
  decide +kernel
/-- Cell 18 at j = 2082: u = 93347 + 2082*524288 = 1091660963, B = 628796714770, arrivals 220/166. -/
theorem cell18_arrivals :
    iter 220 628796714770 = 1 ∧ iter 166 5659170432929 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 628796714770 ↔ P 5659170432929 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 219, value 2. -/
theorem cell18_meet : iter 219 628796714770 = iter 219 5659170432929 := by
  decide +kernel
/-- Cell 28 at j = 2082: u = 409824419 + 2082*452984832 = 943524244643, B = 543469964914450, arrivals 187/157. -/
theorem cell28_arrivals :
    iter 187 543469964914450 = 1 ∧ iter 157 4891229684230049 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 543469964914450 ↔ P 4891229684230049 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 186, value 2. -/
theorem cell28_meet : iter 186 543469964914450 = iter 186 4891229684230049 := by
  decide +kernel
/-- The 5 opposite-parity cells at j = 2082: [3, 4, 6, 10, 14]. -/
theorem never_meet_cells (k : Nat) :
    iter k 19194130 ≠ iter k 172747169 ∧
    iter k 38386450 ≠ iter k 345478049 ∧
    iter k 153558802 ≠ iter k 1382029217 ∧
    iter k 2456121106 ≠ iter k 22105089953 ∧
    iter k 39303016210 ≠ iter k 353727145889 :=
  ⟨cell3_never_meet k, cell4_never_meet k, cell6_never_meet k, cell10_never_meet k, cell14_never_meet k⟩

end GuardedOutstandingJ2082
