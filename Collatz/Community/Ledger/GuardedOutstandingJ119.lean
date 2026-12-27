set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 119.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 119, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 119 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 119.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ119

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










/-- Cell 0 at j = 119: u = 0 + 119*2 = 238, B = 137170, arrivals 95/114. -/
theorem cell0_arrivals :
    iter 95 137170 = 1 ∧ iter 114 1234529 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 137170 ↔ P 1234529 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 137170 ≠ iter k 1234529 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 119: u = 1 + 119*4 = 477, B = 274834, arrivals 88/142. -/
theorem cell1_arrivals :
    iter 88 274834 = 1 ∧ iter 142 2473505 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 274834 ↔ P 2473505 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 141, value 2. -/
theorem cell1_meet : iter 141 274834 = iter 141 2473505 := by
  decide +kernel
/-- Cell 2 at j = 119: u = 7 + 119*8 = 959, B = 552466, arrivals 200/51. -/
theorem cell2_arrivals :
    iter 200 552466 = 1 ∧ iter 51 4972193 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 552466 ↔ P 4972193 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 552466 ≠ iter k 4972193 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 119: u = 11 + 119*16 = 1915, B = 1103122, arrivals 90/98. -/
theorem cell3_arrivals :
    iter 90 1103122 = 1 ∧ iter 98 9928097 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1103122 ↔ P 9928097 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 97, value 2. -/
theorem cell3_meet : iter 97 1103122 = iter 97 9928097 := by
  decide +kernel
/-- Cell 4 at j = 119: u = 19 + 119*32 = 3827, B = 2204434, arrivals 118/99. -/
theorem cell4_arrivals :
    iter 118 2204434 = 1 ∧ iter 99 19839905 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2204434 ↔ P 19839905 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 2204434 ≠ iter k 19839905 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 119: u = 3 + 119*64 = 7619, B = 4388626, arrivals 146/130. -/
theorem cell5_arrivals :
    iter 146 4388626 = 1 ∧ iter 130 39497633 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4388626 ↔ P 39497633 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 145, value 2. -/
theorem cell5_meet : iter 145 4388626 = iter 145 39497633 := by
  decide +kernel
/-- Cell 6 at j = 119: u = 99 + 119*128 = 15331, B = 8830738, arrivals 128/101. -/
theorem cell6_arrivals :
    iter 128 8830738 = 1 ∧ iter 101 79476641 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8830738 ↔ P 79476641 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 8830738 ≠ iter k 79476641 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 119: u = 35 + 119*256 = 30499, B = 17567506, arrivals 86/86. -/
theorem cell7_arrivals :
    iter 86 17567506 = 1 ∧ iter 86 158107553 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17567506 ↔ P 158107553 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 56, value 16733. -/
theorem cell7_meet : iter 56 17567506 = iter 56 158107553 := by
  decide +kernel
/-- Cell 8 at j = 119: u = 419 + 119*512 = 61347, B = 35335954, arrivals 103/103. -/
theorem cell8_arrivals :
    iter 103 35335954 = 1 ∧ iter 103 318023585 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 35335954 ↔ P 318023585 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 23, value 746210. -/
theorem cell8_meet : iter 23 35335954 = iter 23 318023585 := by
  decide +kernel
/-- Cell 9 at j = 119: u = 675 + 119*1024 = 122531, B = 70577938, arrivals 104/69. -/
theorem cell9_arrivals :
    iter 104 70577938 = 1 ∧ iter 69 635201441 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 70577938 ↔ P 635201441 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 70577938 ≠ iter k 635201441 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 119: u = 163 + 119*2048 = 243875, B = 140472082, arrivals 86/105. -/
theorem cell10_arrivals :
    iter 86 140472082 = 1 ∧ iter 105 1264248737 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 140472082 ↔ P 1264248737 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 140472082 ≠ iter k 1264248737 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 119: u = 1187 + 119*4096 = 488611, B = 281440018, arrivals 152/152. -/
theorem cell11_arrivals :
    iter 152 281440018 = 1 ∧ iter 152 2532960161 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 281440018 ↔ P 2532960161 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 31, value 1880507. -/
theorem cell11_meet : iter 31 281440018 = iter 31 2532960161 := by
  decide +kernel
/-- Cell 12 at j = 119: u = 7331 + 119*8192 = 982179, B = 565735186, arrivals 210/210. -/
theorem cell12_arrivals :
    iter 210 565735186 = 1 ∧ iter 210 5091616673 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 565735186 ↔ P 5091616673 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 134, value 587. -/
theorem cell12_meet : iter 134 565735186 = iter 134 5091616673 := by
  decide +kernel
/-- Cell 13 at j = 119: u = 3235 + 119*16384 = 1952931, B = 1124888338, arrivals 138/138. -/
theorem cell13_arrivals :
    iter 138 1124888338 = 1 ∧ iter 138 10123995041 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1124888338 ↔ P 10123995041 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 86, value 14318. -/
theorem cell13_meet : iter 86 1124888338 = iter 86 10123995041 := by
  decide +kernel
/-- Cell 14 at j = 119: u = 11427 + 119*32768 = 3910819, B = 2252631826, arrivals 231/174. -/
theorem cell14_arrivals :
    iter 231 2252631826 = 1 ∧ iter 174 20273686433 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2252631826 ↔ P 20273686433 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 2252631826 ≠ iter k 20273686433 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 119: u = 27811 + 119*131072 = 15625379, B = 9000218386, arrivals 149/111. -/
theorem cell16_arrivals :
    iter 149 9000218386 = 1 ∧ iter 111 81001965473 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9000218386 ↔ P 81001965473 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 148, value 2. -/
theorem cell16_meet : iter 148 9000218386 = iter 148 81001965473 := by
  decide +kernel
/-- Cell 17 at j = 119: u = 224419 + 119*262144 = 31419555, B = 18097663762, arrivals 150/169. -/
theorem cell17_arrivals :
    iter 150 18097663762 = 1 ∧ iter 169 162878973857 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18097663762 ↔ P 162878973857 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 18097663762 ≠ iter k 162878973857 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 119: u = 93347 + 119*524288 = 62483619, B = 35990564626, arrivals 127/97. -/
theorem cell18_arrivals :
    iter 127 35990564626 = 1 ∧ iter 97 323915081633 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 35990564626 ↔ P 323915081633 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 126, value 2. -/
theorem cell18_meet : iter 126 35990564626 = iter 126 323915081633 := by
  decide +kernel
/-- Cell 28 at j = 119: u = 409824419 + 119*452984832 = 54315019427, B = 31285451190034, arrivals 175/145. -/
theorem cell28_arrivals :
    iter 175 31285451190034 = 1 ∧ iter 145 281569060710305 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 31285451190034 ↔ P 281569060710305 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 174, value 2. -/
theorem cell28_meet : iter 174 31285451190034 = iter 174 281569060710305 := by
  decide +kernel
/-- The 8 opposite-parity cells at j = 119: [0, 2, 4, 6, 9, 10, 14, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 137170 ≠ iter k 1234529 ∧
    iter k 552466 ≠ iter k 4972193 ∧
    iter k 2204434 ≠ iter k 19839905 ∧
    iter k 8830738 ≠ iter k 79476641 ∧
    iter k 70577938 ≠ iter k 635201441 ∧
    iter k 140472082 ≠ iter k 1264248737 ∧
    iter k 2252631826 ≠ iter k 20273686433 ∧
    iter k 18097663762 ≠ iter k 162878973857 :=
  ⟨cell0_never_meet k, cell2_never_meet k, cell4_never_meet k, cell6_never_meet k, cell9_never_meet k, cell10_never_meet k, cell14_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ119
