set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 59.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 59, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 59 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 59.  For the 5 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ59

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










/-- Cell 0 at j = 59: u = 0 + 59*2 = 118, B = 68050, arrivals 86/132. -/
theorem cell0_arrivals :
    iter 86 68050 = 1 ∧ iter 132 612449 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 68050 ↔ P 612449 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 131, value 2. -/
theorem cell0_meet : iter 131 68050 = iter 131 612449 := by
  decide +kernel
/-- Cell 1 at j = 59: u = 1 + 59*4 = 237, B = 136594, arrivals 87/60. -/
theorem cell1_arrivals :
    iter 87 136594 = 1 ∧ iter 60 1229345 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 136594 ↔ P 1229345 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 136594 ≠ iter k 1229345 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 59: u = 7 + 59*8 = 479, B = 275986, arrivals 96/134. -/
theorem cell2_arrivals :
    iter 96 275986 = 1 ∧ iter 134 2483873 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 275986 ↔ P 2483873 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 133, value 2. -/
theorem cell2_meet : iter 133 275986 = iter 133 2483873 := by
  decide +kernel
/-- Cell 3 at j = 59: u = 11 + 59*16 = 955, B = 550162, arrivals 97/97. -/
theorem cell3_arrivals :
    iter 97 550162 = 1 ∧ iter 97 4951457 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 550162 ↔ P 4951457 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 82, value 38. -/
theorem cell3_meet : iter 82 550162 = iter 82 4951457 := by
  decide +kernel
/-- Cell 4 at j = 59: u = 19 + 59*32 = 1907, B = 1098514, arrivals 44/112. -/
theorem cell4_arrivals :
    iter 44 1098514 = 1 ∧ iter 112 9886625 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1098514 ↔ P 9886625 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 111, value 2. -/
theorem cell4_meet : iter 111 1098514 = iter 111 9886625 := by
  decide +kernel
/-- Cell 5 at j = 59: u = 3 + 59*64 = 3779, B = 2176786, arrivals 137/137. -/
theorem cell5_arrivals :
    iter 137 2176786 = 1 ∧ iter 137 19591073 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2176786 ↔ P 19591073 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 36, value 110450. -/
theorem cell5_meet : iter 36 2176786 = iter 36 19591073 := by
  decide +kernel
/-- Cell 6 at j = 59: u = 99 + 59*128 = 7651, B = 4407058, arrivals 100/203. -/
theorem cell6_arrivals :
    iter 100 4407058 = 1 ∧ iter 203 39663521 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4407058 ↔ P 39663521 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 4407058 ≠ iter k 39663521 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 59: u = 35 + 59*256 = 15139, B = 8720146, arrivals 139/120. -/
theorem cell7_arrivals :
    iter 139 8720146 = 1 ∧ iter 120 78481313 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8720146 ↔ P 78481313 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 8720146 ≠ iter k 78481313 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 59: u = 419 + 59*512 = 30627, B = 17641234, arrivals 113/83. -/
theorem cell8_arrivals :
    iter 113 17641234 = 1 ∧ iter 83 158771105 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17641234 ↔ P 158771105 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 112, value 2. -/
theorem cell8_meet : iter 112 17641234 = iter 112 158771105 := by
  decide +kernel
/-- Cell 9 at j = 59: u = 675 + 59*1024 = 61091, B = 35188498, arrivals 206/130. -/
theorem cell9_arrivals :
    iter 206 35188498 = 1 ∧ iter 130 316696481 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 35188498 ↔ P 316696481 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 205, value 2. -/
theorem cell9_meet : iter 205 35188498 = iter 205 316696481 := by
  decide +kernel
/-- Cell 10 at j = 59: u = 163 + 59*2048 = 120995, B = 69693202, arrivals 69/142. -/
theorem cell10_arrivals :
    iter 69 69693202 = 1 ∧ iter 142 627238817 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 69693202 ↔ P 627238817 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 69693202 ≠ iter k 627238817 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 59: u = 1187 + 59*4096 = 242851, B = 139882258, arrivals 189/135. -/
theorem cell11_arrivals :
    iter 189 139882258 = 1 ∧ iter 135 1258940321 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 139882258 ↔ P 1258940321 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 188, value 2. -/
theorem cell11_meet : iter 188 139882258 = iter 188 1258940321 := by
  decide +kernel
/-- Cell 12 at j = 59: u = 7331 + 59*8192 = 490659, B = 282619666, arrivals 133/117. -/
theorem cell12_arrivals :
    iter 133 282619666 = 1 ∧ iter 117 2543576993 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 282619666 ↔ P 2543576993 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 132, value 2. -/
theorem cell12_meet : iter 132 282619666 = iter 132 2543576993 := by
  decide +kernel
/-- Cell 13 at j = 59: u = 3235 + 59*16384 = 969891, B = 558657298, arrivals 72/191. -/
theorem cell13_arrivals :
    iter 72 558657298 = 1 ∧ iter 191 5027915681 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 558657298 ↔ P 5027915681 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 558657298 ≠ iter k 5027915681 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 59: u = 11427 + 59*32768 = 1944739, B = 1120169746, arrivals 122/122. -/
theorem cell14_arrivals :
    iter 122 1120169746 = 1 ∧ iter 122 10081527713 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1120169746 ↔ P 10081527713 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 94, value 1505. -/
theorem cell14_meet : iter 94 1120169746 = iter 94 10081527713 := by
  decide +kernel
/-- Cell 16 at j = 59: u = 27811 + 59*131072 = 7761059, B = 4470370066, arrivals 110/110. -/
theorem cell16_arrivals :
    iter 110 4470370066 = 1 ∧ iter 110 40233330593 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4470370066 ↔ P 40233330593 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 28, value 8850314. -/
theorem cell16_meet : iter 28 4470370066 = iter 28 40233330593 := by
  decide +kernel
/-- Cell 17 at j = 59: u = 224419 + 59*262144 = 15690915, B = 9037967122, arrivals 138/114. -/
theorem cell17_arrivals :
    iter 138 9037967122 = 1 ∧ iter 114 81341704097 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9037967122 ↔ P 81341704097 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 137, value 2. -/
theorem cell17_meet : iter 137 9037967122 = iter 137 81341704097 := by
  decide +kernel
/-- Cell 18 at j = 59: u = 93347 + 59*524288 = 31026339, B = 17871171346, arrivals 142/112. -/
theorem cell18_arrivals :
    iter 142 17871171346 = 1 ∧ iter 112 160840542113 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17871171346 ↔ P 160840542113 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 141, value 2. -/
theorem cell18_meet : iter 141 17871171346 = iter 141 160840542113 := by
  decide +kernel
/-- Cell 28 at j = 59: u = 409824419 + 59*452984832 = 27135929507, B = 15630295396114, arrivals 182/182. -/
theorem cell28_arrivals :
    iter 182 15630295396114 = 1 ∧ iter 182 140672658565025 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15630295396114 ↔ P 140672658565025 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 73, value 82798301. -/
theorem cell28_meet : iter 73 15630295396114 = iter 73 140672658565025 := by
  decide +kernel
/-- The 5 opposite-parity cells at j = 59: [1, 6, 7, 10, 13]. -/
theorem never_meet_cells (k : Nat) :
    iter k 136594 ≠ iter k 1229345 ∧
    iter k 4407058 ≠ iter k 39663521 ∧
    iter k 8720146 ≠ iter k 78481313 ∧
    iter k 69693202 ≠ iter k 627238817 ∧
    iter k 558657298 ≠ iter k 5027915681 :=
  ⟨cell1_never_meet k, cell6_never_meet k, cell7_never_meet k, cell10_never_meet k, cell13_never_meet k⟩

end GuardedOutstandingJ59
