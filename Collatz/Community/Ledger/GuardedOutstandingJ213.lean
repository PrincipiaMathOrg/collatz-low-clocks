set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 213.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 213, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 213 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 213.  For the 10 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ213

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










/-- Cell 0 at j = 213: u = 0 + 213*2 = 426, B = 245458, arrivals 118/118. -/
theorem cell0_arrivals :
    iter 118 245458 = 1 ∧ iter 118 2209121 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 245458 ↔ P 2209121 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 72, value 5690. -/
theorem cell0_meet : iter 72 245458 = iter 72 2209121 := by
  decide +kernel
/-- Cell 1 at j = 213: u = 1 + 213*4 = 853, B = 491410, arrivals 92/111. -/
theorem cell1_arrivals :
    iter 92 491410 = 1 ∧ iter 111 4422689 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 491410 ↔ P 4422689 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 491410 ≠ iter k 4422689 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 213: u = 7 + 213*8 = 1711, B = 985618, arrivals 47/158. -/
theorem cell2_arrivals :
    iter 47 985618 = 1 ∧ iter 158 8870561 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 985618 ↔ P 8870561 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 985618 ≠ iter k 8870561 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 213: u = 11 + 213*16 = 3419, B = 1969426, arrivals 167/121. -/
theorem cell3_arrivals :
    iter 167 1969426 = 1 ∧ iter 121 17724833 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1969426 ↔ P 17724833 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 166, value 2. -/
theorem cell3_meet : iter 166 1969426 = iter 166 17724833 := by
  decide +kernel
/-- Cell 4 at j = 213: u = 19 + 213*32 = 6835, B = 3937042, arrivals 168/179. -/
theorem cell4_arrivals :
    iter 168 3937042 = 1 ∧ iter 179 35433377 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3937042 ↔ P 35433377 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 3937042 ≠ iter k 35433377 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 213: u = 3 + 213*64 = 13635, B = 7853842, arrivals 134/131. -/
theorem cell5_arrivals :
    iter 134 7853842 = 1 ∧ iter 131 70684577 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7853842 ↔ P 70684577 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 7853842 ≠ iter k 70684577 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 213: u = 99 + 213*128 = 27363, B = 15761170, arrivals 151/124. -/
theorem cell6_arrivals :
    iter 151 15761170 = 1 ∧ iter 124 141850529 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15761170 ↔ P 141850529 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 15761170 ≠ iter k 141850529 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 213: u = 35 + 213*256 = 54563, B = 31428370, arrivals 106/209. -/
theorem cell7_arrivals :
    iter 106 31428370 = 1 ∧ iter 209 282855329 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 31428370 ↔ P 282855329 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 31428370 ≠ iter k 282855329 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 213: u = 419 + 213*512 = 109475, B = 63057682, arrivals 102/126. -/
theorem cell8_arrivals :
    iter 102 63057682 = 1 ∧ iter 126 567519137 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 63057682 ↔ P 567519137 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 125, value 2. -/
theorem cell8_meet : iter 125 63057682 = iter 125 567519137 := by
  decide +kernel
/-- Cell 9 at j = 213: u = 675 + 213*1024 = 218787, B = 126021394, arrivals 103/103. -/
theorem cell9_arrivals :
    iter 103 126021394 = 1 ∧ iter 103 1134192545 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 126021394 ↔ P 1134192545 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 23, value 2661266. -/
theorem cell9_meet : iter 23 126021394 = iter 23 1134192545 := by
  decide +kernel
/-- Cell 10 at j = 213: u = 163 + 213*2048 = 436387, B = 251358994, arrivals 185/147. -/
theorem cell10_arrivals :
    iter 185 251358994 = 1 ∧ iter 147 2262230945 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 251358994 ↔ P 2262230945 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 184, value 2. -/
theorem cell10_meet : iter 184 251358994 = iter 184 2262230945 := by
  decide +kernel
/-- Cell 11 at j = 213: u = 1187 + 213*4096 = 873635, B = 503213842, arrivals 175/194. -/
theorem cell11_arrivals :
    iter 175 503213842 = 1 ∧ iter 194 4528924577 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 503213842 ↔ P 4528924577 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 503213842 ≠ iter k 4528924577 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 213: u = 7331 + 213*8192 = 1752227, B = 1009282834, arrivals 157/176. -/
theorem cell12_arrivals :
    iter 157 1009282834 = 1 ∧ iter 176 9083545505 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1009282834 ↔ P 9083545505 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 1009282834 ≠ iter k 9083545505 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 213: u = 3235 + 213*16384 = 3493027, B = 2011983634, arrivals 169/77. -/
theorem cell13_arrivals :
    iter 169 2011983634 = 1 ∧ iter 77 18107852705 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2011983634 ↔ P 18107852705 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 168, value 2. -/
theorem cell13_meet : iter 168 2011983634 = iter 168 18107852705 := by
  decide +kernel
/-- Cell 14 at j = 213: u = 11427 + 213*32768 = 6991011, B = 4026822418, arrivals 140/132. -/
theorem cell14_arrivals :
    iter 140 4026822418 = 1 ∧ iter 132 36241401761 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4026822418 ↔ P 36241401761 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 139, value 2. -/
theorem cell14_meet : iter 139 4026822418 = iter 139 36241401761 := by
  decide +kernel
/-- Cell 16 at j = 213: u = 27811 + 213*131072 = 27946147, B = 16096980754, arrivals 172/180. -/
theorem cell16_arrivals :
    iter 172 16096980754 = 1 ∧ iter 180 144872826785 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16096980754 ↔ P 144872826785 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 179, value 2. -/
theorem cell16_meet : iter 179 16096980754 = iter 179 144872826785 := by
  decide +kernel
/-- Cell 17 at j = 213: u = 224419 + 213*262144 = 56061091, B = 32291188498, arrivals 200/195. -/
theorem cell17_arrivals :
    iter 200 32291188498 = 1 ∧ iter 195 290620696481 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 32291188498 ↔ P 290620696481 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 32291188498 ≠ iter k 290620696481 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 213: u = 93347 + 213*524288 = 111766691, B = 64377614098, arrivals 182/182. -/
theorem cell18_arrivals :
    iter 182 64377614098 = 1 ∧ iter 182 579398526881 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 64377614098 ↔ P 579398526881 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 77, value 1726454. -/
theorem cell18_meet : iter 77 64377614098 = iter 77 579398526881 := by
  decide +kernel
/-- Cell 28 at j = 213: u = 409824419 + 213*452984832 = 96895593635, B = 55811861933842, arrivals 252/187. -/
theorem cell28_arrivals :
    iter 252 55811861933842 = 1 ∧ iter 187 502306757404577 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 55811861933842 ↔ P 502306757404577 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 55811861933842 ≠ iter k 502306757404577 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 10 opposite-parity cells at j = 213: [1, 2, 4, 5, 6, 7, 11, 12, 17, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 491410 ≠ iter k 4422689 ∧
    iter k 985618 ≠ iter k 8870561 ∧
    iter k 3937042 ≠ iter k 35433377 ∧
    iter k 7853842 ≠ iter k 70684577 ∧
    iter k 15761170 ≠ iter k 141850529 ∧
    iter k 31428370 ≠ iter k 282855329 ∧
    iter k 503213842 ≠ iter k 4528924577 ∧
    iter k 1009282834 ≠ iter k 9083545505 ∧
    iter k 32291188498 ≠ iter k 290620696481 ∧
    iter k 55811861933842 ≠ iter k 502306757404577 :=
  ⟨cell1_never_meet k, cell2_never_meet k, cell4_never_meet k, cell5_never_meet k, cell6_never_meet k, cell7_never_meet k, cell11_never_meet k, cell12_never_meet k, cell17_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ213
