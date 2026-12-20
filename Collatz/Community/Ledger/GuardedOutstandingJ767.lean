set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 767.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 767, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 767 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 767.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ767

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










/-- Cell 0 at j = 767: u = 0 + 767*2 = 1534, B = 883666, arrivals 112/85. -/
theorem cell0_arrivals :
    iter 112 883666 = 1 ∧ iter 85 7952993 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 883666 ↔ P 7952993 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 883666 ≠ iter k 7952993 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 767: u = 1 + 767*4 = 3069, B = 1767826, arrivals 51/86. -/
theorem cell1_arrivals :
    iter 51 1767826 = 1 ∧ iter 86 15910433 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1767826 ↔ P 15910433 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 1767826 ≠ iter k 15910433 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 767: u = 7 + 767*8 = 6143, B = 3538450, arrivals 87/163. -/
theorem cell2_arrivals :
    iter 87 3538450 = 1 ∧ iter 163 31846049 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3538450 ↔ P 31846049 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 162, value 2. -/
theorem cell2_meet : iter 162 3538450 = iter 162 31846049 := by
  decide +kernel
/-- Cell 3 at j = 767: u = 11 + 767*16 = 12283, B = 7075090, arrivals 172/134. -/
theorem cell3_arrivals :
    iter 172 7075090 = 1 ∧ iter 134 63675809 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7075090 ↔ P 63675809 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 171, value 2. -/
theorem cell3_meet : iter 171 7075090 = iter 171 63675809 := by
  decide +kernel
/-- Cell 4 at j = 767: u = 19 + 767*32 = 24563, B = 14148370, arrivals 108/146. -/
theorem cell4_arrivals :
    iter 108 14148370 = 1 ∧ iter 146 127335329 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14148370 ↔ P 127335329 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 145, value 2. -/
theorem cell4_meet : iter 145 14148370 = iter 145 127335329 := by
  decide +kernel
/-- Cell 5 at j = 767: u = 3 + 767*64 = 49091, B = 28276498, arrivals 90/117. -/
theorem cell5_arrivals :
    iter 90 28276498 = 1 ∧ iter 117 254488481 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 28276498 ↔ P 254488481 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 28276498 ≠ iter k 254488481 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 767: u = 99 + 767*128 = 98275, B = 56606482, arrivals 118/156. -/
theorem cell6_arrivals :
    iter 118 56606482 = 1 ∧ iter 156 509458337 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 56606482 ↔ P 509458337 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 155, value 2. -/
theorem cell6_meet : iter 155 56606482 = iter 155 509458337 := by
  decide +kernel
/-- Cell 7 at j = 767: u = 35 + 767*256 = 196387, B = 113118994, arrivals 195/195. -/
theorem cell7_arrivals :
    iter 195 113118994 = 1 ∧ iter 195 1018070945 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 113118994 ↔ P 1018070945 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 18, value 25480514. -/
theorem cell7_meet : iter 18 113118994 = iter 18 1018070945 := by
  decide +kernel
/-- Cell 8 at j = 767: u = 419 + 767*512 = 393123, B = 226438930, arrivals 131/150. -/
theorem cell8_arrivals :
    iter 131 226438930 = 1 ∧ iter 150 2037950369 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 226438930 ↔ P 2037950369 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 226438930 ≠ iter k 2037950369 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 767: u = 675 + 767*1024 = 786083, B = 452783890, arrivals 197/113. -/
theorem cell9_arrivals :
    iter 197 452783890 = 1 ∧ iter 113 4075055009 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 452783890 ↔ P 4075055009 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 196, value 2. -/
theorem cell9_meet : iter 196 452783890 = iter 196 4075055009 := by
  decide +kernel
/-- Cell 10 at j = 767: u = 163 + 767*2048 = 1570979, B = 904883986, arrivals 98/190. -/
theorem cell10_arrivals :
    iter 98 904883986 = 1 ∧ iter 190 8143955873 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 904883986 ↔ P 8143955873 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 189, value 2. -/
theorem cell10_meet : iter 189 904883986 = iter 189 8143955873 := by
  decide +kernel
/-- Cell 11 at j = 767: u = 1187 + 767*4096 = 3142819, B = 1810263826, arrivals 199/199. -/
theorem cell11_arrivals :
    iter 199 1810263826 = 1 ∧ iter 199 16292374433 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1810263826 ↔ P 16292374433 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 82, value 13655. -/
theorem cell11_meet : iter 82 1810263826 = iter 82 16292374433 := by
  decide +kernel
/-- Cell 12 at j = 767: u = 7331 + 767*8192 = 6290595, B = 3623382802, arrivals 124/154. -/
theorem cell12_arrivals :
    iter 124 3623382802 = 1 ∧ iter 154 32610445217 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3623382802 ↔ P 32610445217 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 153, value 2. -/
theorem cell12_meet : iter 153 3623382802 = iter 153 32610445217 := by
  decide +kernel
/-- Cell 13 at j = 767: u = 3235 + 767*16384 = 12569763, B = 7240183570, arrivals 98/239. -/
theorem cell13_arrivals :
    iter 98 7240183570 = 1 ∧ iter 239 65161652129 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7240183570 ↔ P 65161652129 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 7240183570 ≠ iter k 65161652129 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 767: u = 11427 + 767*32768 = 25144483, B = 14483222290, arrivals 240/240. -/
theorem cell14_arrivals :
    iter 240 14483222290 = 1 ∧ iter 240 130349000609 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14483222290 ↔ P 130349000609 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 136, value 33716. -/
theorem cell14_meet : iter 136 14483222290 = iter 136 130349000609 := by
  decide +kernel
/-- Cell 16 at j = 767: u = 27811 + 767*131072 = 100560035, B = 57922580242, arrivals 101/158. -/
theorem cell16_arrivals :
    iter 101 57922580242 = 1 ∧ iter 158 521303222177 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 57922580242 ↔ P 521303222177 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 57922580242 ≠ iter k 521303222177 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 767: u = 224419 + 767*262144 = 201288867, B = 115942387474, arrivals 129/159. -/
theorem cell17_arrivals :
    iter 129 115942387474 = 1 ∧ iter 159 1043481487265 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 115942387474 ↔ P 1043481487265 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 158, value 2. -/
theorem cell17_meet : iter 158 115942387474 = iter 158 1043481487265 := by
  decide +kernel
/-- Cell 18 at j = 767: u = 93347 + 767*524288 = 402222243, B = 231680012050, arrivals 103/244. -/
theorem cell18_arrivals :
    iter 103 231680012050 = 1 ∧ iter 244 2085120108449 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 231680012050 ↔ P 2085120108449 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 231680012050 ≠ iter k 2085120108449 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 767: u = 409824419 + 767*452984832 = 347849190563, B = 200361133764370, arrivals 192/192. -/
theorem cell28_arrivals :
    iter 192 200361133764370 = 1 ∧ iter 192 1803250203879329 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 200361133764370 ↔ P 1803250203879329 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 84, value 4664234. -/
theorem cell28_meet : iter 84 200361133764370 = iter 84 1803250203879329 := by
  decide +kernel
/-- The 7 opposite-parity cells at j = 767: [0, 1, 5, 8, 13, 16, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 883666 ≠ iter k 7952993 ∧
    iter k 1767826 ≠ iter k 15910433 ∧
    iter k 28276498 ≠ iter k 254488481 ∧
    iter k 226438930 ≠ iter k 2037950369 ∧
    iter k 7240183570 ≠ iter k 65161652129 ∧
    iter k 57922580242 ≠ iter k 521303222177 ∧
    iter k 231680012050 ≠ iter k 2085120108449 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell5_never_meet k, cell8_never_meet k, cell13_never_meet k, cell16_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ767
