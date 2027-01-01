set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 266.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 266, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 266 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 266.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ266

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










/-- Cell 0 at j = 266: u = 0 + 266*2 = 532, B = 306514, arrivals 93/93. -/
theorem cell0_arrivals :
    iter 93 306514 = 1 ∧ iter 93 2758625 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 306514 ↔ P 2758625 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 66, value 209. -/
theorem cell0_meet : iter 66 306514 = iter 66 2758625 := by
  decide +kernel
/-- Cell 1 at j = 266: u = 1 + 266*4 = 1065, B = 613522, arrivals 94/124. -/
theorem cell1_arrivals :
    iter 94 613522 = 1 ∧ iter 124 5521697 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 613522 ↔ P 5521697 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 123, value 2. -/
theorem cell1_meet : iter 123 613522 = iter 123 5521697 := by
  decide +kernel
/-- Cell 2 at j = 266: u = 7 + 266*8 = 2135, B = 1229842, arrivals 133/152. -/
theorem cell2_arrivals :
    iter 133 1229842 = 1 ∧ iter 152 11068577 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1229842 ↔ P 11068577 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 1229842 ≠ iter k 11068577 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 266: u = 11 + 266*16 = 4267, B = 2457874, arrivals 61/134. -/
theorem cell3_arrivals :
    iter 61 2457874 = 1 ∧ iter 134 22120865 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2457874 ↔ P 22120865 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 2457874 ≠ iter k 22120865 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 266: u = 19 + 266*32 = 8531, B = 4913938, arrivals 62/97. -/
theorem cell4_arrivals :
    iter 62 4913938 = 1 ∧ iter 97 44225441 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4913938 ↔ P 44225441 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 4913938 ≠ iter k 44225441 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 266: u = 3 + 266*64 = 17027, B = 9807634, arrivals 136/47. -/
theorem cell5_arrivals :
    iter 136 9807634 = 1 ∧ iter 47 88268705 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9807634 ↔ P 88268705 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 9807634 ≠ iter k 88268705 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 266: u = 99 + 266*128 = 34147, B = 19668754, arrivals 183/99. -/
theorem cell6_arrivals :
    iter 183 19668754 = 1 ∧ iter 99 177018785 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19668754 ↔ P 177018785 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 182, value 2. -/
theorem cell6_meet : iter 182 19668754 = iter 182 177018785 := by
  decide +kernel
/-- Cell 7 at j = 266: u = 35 + 266*256 = 68131, B = 39243538, arrivals 73/73. -/
theorem cell7_arrivals :
    iter 73 39243538 = 1 ∧ iter 73 353191841 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 39243538 ↔ P 353191841 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 25, value 1864640. -/
theorem cell7_meet : iter 25 39243538 = iter 25 353191841 := by
  decide +kernel
/-- Cell 8 at j = 266: u = 419 + 266*512 = 136611, B = 78688018, arrivals 147/101. -/
theorem cell8_arrivals :
    iter 147 78688018 = 1 ∧ iter 101 708192161 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 78688018 ↔ P 708192161 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 146, value 2. -/
theorem cell8_meet : iter 146 78688018 = iter 146 708192161 := by
  decide +kernel
/-- Cell 9 at j = 266: u = 675 + 266*1024 = 273059, B = 157282066, arrivals 102/94. -/
theorem cell9_arrivals :
    iter 102 157282066 = 1 ∧ iter 94 1415538593 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 157282066 ↔ P 1415538593 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 101, value 2. -/
theorem cell9_meet : iter 101 157282066 = iter 101 1415538593 := by
  decide +kernel
/-- Cell 10 at j = 266: u = 163 + 266*2048 = 544931, B = 313880338, arrivals 179/141. -/
theorem cell10_arrivals :
    iter 179 313880338 = 1 ∧ iter 141 2824923041 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 313880338 ↔ P 2824923041 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 178, value 2. -/
theorem cell10_meet : iter 178 313880338 = iter 178 2824923041 := by
  decide +kernel
/-- Cell 11 at j = 266: u = 1187 + 266*4096 = 1090723, B = 628256530, arrivals 77/77. -/
theorem cell11_arrivals :
    iter 77 628256530 = 1 ∧ iter 77 5654308769 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 628256530 ↔ P 5654308769 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 32, value 6296762. -/
theorem cell11_meet : iter 32 628256530 = iter 32 5654308769 := by
  decide +kernel
/-- Cell 12 at j = 266: u = 7331 + 266*8192 = 2186403, B = 1259368210, arrivals 151/162. -/
theorem cell12_arrivals :
    iter 151 1259368210 = 1 ∧ iter 162 11334313889 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1259368210 ↔ P 11334313889 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 1259368210 ≠ iter k 11334313889 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 266: u = 3235 + 266*16384 = 4361379, B = 2512154386, arrivals 106/106. -/
theorem cell13_arrivals :
    iter 106 2512154386 = 1 ∧ iter 106 22609389473 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2512154386 ↔ P 22609389473 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 79, value 209. -/
theorem cell13_meet : iter 79 2512154386 = iter 79 22609389473 := by
  decide +kernel
/-- Cell 14 at j = 266: u = 11427 + 266*32768 = 8727715, B = 5027163922, arrivals 210/183. -/
theorem cell14_arrivals :
    iter 210 5027163922 = 1 ∧ iter 183 45244475297 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5027163922 ↔ P 45244475297 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 5027163922 ≠ iter k 45244475297 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 266: u = 27811 + 266*131072 = 34892963, B = 20098346770, arrivals 212/109. -/
theorem cell16_arrivals :
    iter 212 20098346770 = 1 ∧ iter 109 180885120929 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 20098346770 ↔ P 180885120929 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 20098346770 ≠ iter k 180885120929 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 266: u = 224419 + 266*262144 = 69954723, B = 40293920530, arrivals 186/124. -/
theorem cell17_arrivals :
    iter 186 40293920530 = 1 ∧ iter 124 362645284769 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 40293920530 ↔ P 362645284769 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 185, value 2. -/
theorem cell17_meet : iter 185 40293920530 = iter 185 362645284769 := by
  decide +kernel
/-- Cell 18 at j = 266: u = 93347 + 266*524288 = 139553955, B = 80383078162, arrivals 149/209. -/
theorem cell18_arrivals :
    iter 149 80383078162 = 1 ∧ iter 209 723447703457 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 80383078162 ↔ P 723447703457 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 208, value 2. -/
theorem cell18_meet : iter 208 80383078162 = iter 208 723447703457 := by
  decide +kernel
/-- Cell 28 at j = 266: u = 409824419 + 266*452984832 = 120903789731, B = 69640582885138, arrivals 203/135. -/
theorem cell28_arrivals :
    iter 203 69640582885138 = 1 ∧ iter 135 626765245966241 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 69640582885138 ↔ P 626765245966241 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 202, value 2. -/
theorem cell28_meet : iter 202 69640582885138 = iter 202 626765245966241 := by
  decide +kernel
/-- The 7 opposite-parity cells at j = 266: [2, 3, 4, 5, 12, 14, 16]. -/
theorem never_meet_cells (k : Nat) :
    iter k 1229842 ≠ iter k 11068577 ∧
    iter k 2457874 ≠ iter k 22120865 ∧
    iter k 4913938 ≠ iter k 44225441 ∧
    iter k 9807634 ≠ iter k 88268705 ∧
    iter k 1259368210 ≠ iter k 11334313889 ∧
    iter k 5027163922 ≠ iter k 45244475297 ∧
    iter k 20098346770 ≠ iter k 180885120929 :=
  ⟨cell2_never_meet k, cell3_never_meet k, cell4_never_meet k, cell5_never_meet k, cell12_never_meet k, cell14_never_meet k, cell16_never_meet k⟩

end GuardedOutstandingJ266
