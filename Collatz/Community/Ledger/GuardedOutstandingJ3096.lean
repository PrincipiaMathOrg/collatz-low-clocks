set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3096.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3096, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3096 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3096.  For the 2 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3096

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










/-- Cell 0 at j = 3096: u = 0 + 3096*2 = 6192, B = 3566674, arrivals 98/152. -/
theorem cell0_arrivals :
    iter 98 3566674 = 1 ∧ iter 152 32100065 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3566674 ↔ P 32100065 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 151, value 2. -/
theorem cell0_meet : iter 151 3566674 = iter 151 32100065 := by
  decide +kernel
/-- Cell 1 at j = 3096: u = 1 + 3096*4 = 12385, B = 7133842, arrivals 99/115. -/
theorem cell1_arrivals :
    iter 99 7133842 = 1 ∧ iter 115 64204577 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7133842 ↔ P 64204577 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 114, value 2. -/
theorem cell1_meet : iter 114 7133842 = iter 114 64204577 := by
  decide +kernel
/-- Cell 2 at j = 3096: u = 7 + 3096*8 = 24775, B = 14270482, arrivals 108/168. -/
theorem cell2_arrivals :
    iter 108 14270482 = 1 ∧ iter 168 128434337 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14270482 ↔ P 128434337 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 167, value 2. -/
theorem cell2_meet : iter 167 14270482 = iter 167 128434337 := by
  decide +kernel
/-- Cell 3 at j = 3096: u = 11 + 3096*16 = 49547, B = 28539154, arrivals 185/85. -/
theorem cell3_arrivals :
    iter 185 28539154 = 1 ∧ iter 85 256852385 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 28539154 ↔ P 256852385 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 184, value 2. -/
theorem cell3_meet : iter 184 28539154 = iter 184 256852385 := by
  decide +kernel
/-- Cell 4 at j = 3096: u = 19 + 3096*32 = 99091, B = 57076498, arrivals 86/118. -/
theorem cell4_arrivals :
    iter 86 57076498 = 1 ∧ iter 118 513688481 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 57076498 ↔ P 513688481 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 117, value 2. -/
theorem cell4_meet : iter 117 57076498 = iter 117 513688481 := by
  decide +kernel
/-- Cell 5 at j = 3096: u = 3 + 3096*64 = 198147, B = 114132754, arrivals 157/157. -/
theorem cell5_arrivals :
    iter 157 114132754 = 1 ∧ iter 157 1027194785 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 114132754 ↔ P 1027194785 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 22, value 14461238. -/
theorem cell5_meet : iter 22 114132754 = iter 22 1027194785 := by
  decide +kernel
/-- Cell 6 at j = 3096: u = 99 + 3096*128 = 396387, B = 228318994, arrivals 104/280. -/
theorem cell6_arrivals :
    iter 104 228318994 = 1 ∧ iter 280 2054870945 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 228318994 ↔ P 2054870945 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 279, value 2. -/
theorem cell6_meet : iter 279 228318994 = iter 279 2054870945 := by
  decide +kernel
/-- Cell 7 at j = 3096: u = 35 + 3096*256 = 792611, B = 456544018, arrivals 105/105. -/
theorem cell7_arrivals :
    iter 105 456544018 = 1 ∧ iter 105 4108896161 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 456544018 ↔ P 4108896161 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 45705953. -/
theorem cell7_meet : iter 16 456544018 = iter 16 4108896161 := by
  decide +kernel
/-- Cell 8 at j = 3096: u = 419 + 3096*512 = 1585571, B = 913288978, arrivals 122/122. -/
theorem cell8_arrivals :
    iter 122 913288978 = 1 ∧ iter 122 8219600801 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 913288978 ↔ P 8219600801 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 18, value 68574017. -/
theorem cell8_meet : iter 18 913288978 = iter 18 8219600801 := by
  decide +kernel
/-- Cell 9 at j = 3096: u = 675 + 3096*1024 = 3170979, B = 1826483986, arrivals 91/107. -/
theorem cell9_arrivals :
    iter 91 1826483986 = 1 ∧ iter 107 16438355873 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1826483986 ↔ P 16438355873 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 106, value 2. -/
theorem cell9_meet : iter 106 1826483986 = iter 106 16438355873 := by
  decide +kernel
/-- Cell 10 at j = 3096: u = 163 + 3096*2048 = 6340771, B = 3652284178, arrivals 116/219. -/
theorem cell10_arrivals :
    iter 116 3652284178 = 1 ∧ iter 219 32870557601 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3652284178 ↔ P 32870557601 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 3652284178 ≠ iter k 32870557601 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 3096: u = 1187 + 3096*4096 = 12682403, B = 7305064210, arrivals 109/193. -/
theorem cell11_arrivals :
    iter 109 7305064210 = 1 ∧ iter 193 65745577889 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7305064210 ↔ P 65745577889 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 192, value 2. -/
theorem cell11_meet : iter 192 7305064210 = iter 192 65745577889 := by
  decide +kernel
/-- Cell 12 at j = 3096: u = 7331 + 3096*8192 = 25369763, B = 14612983570, arrivals 202/178. -/
theorem cell12_arrivals :
    iter 202 14612983570 = 1 ∧ iter 178 131516852129 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14612983570 ↔ P 131516852129 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 201, value 2. -/
theorem cell12_meet : iter 201 14612983570 = iter 201 131516852129 := by
  decide +kernel
/-- Cell 13 at j = 3096: u = 3235 + 3096*16384 = 50728099, B = 29219385106, arrivals 95/249. -/
theorem cell13_arrivals :
    iter 95 29219385106 = 1 ∧ iter 249 262974465953 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 29219385106 ↔ P 262974465953 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 248, value 2. -/
theorem cell13_meet : iter 248 29219385106 = iter 248 262974465953 := by
  decide +kernel
/-- Cell 14 at j = 3096: u = 11427 + 3096*32768 = 101461155, B = 58441625362, arrivals 96/112. -/
theorem cell14_arrivals :
    iter 96 58441625362 = 1 ∧ iter 112 525974628257 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 58441625362 ↔ P 525974628257 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 111, value 2. -/
theorem cell14_meet : iter 111 58441625362 = iter 111 525974628257 := by
  decide +kernel
/-- Cell 16 at j = 3096: u = 27811 + 3096*131072 = 405826723, B = 233756192530, arrivals 225/130. -/
theorem cell16_arrivals :
    iter 225 233756192530 = 1 ∧ iter 130 2103805732769 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 233756192530 ↔ P 2103805732769 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 233756192530 ≠ iter k 2103805732769 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 3096: u = 224419 + 3096*262144 = 811822243, B = 467609612050, arrivals 115/183. -/
theorem cell17_arrivals :
    iter 115 467609612050 = 1 ∧ iter 183 4208486508449 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 467609612050 ↔ P 4208486508449 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 182, value 2. -/
theorem cell17_meet : iter 182 467609612050 = iter 182 4208486508449 := by
  decide +kernel
/-- Cell 18 at j = 3096: u = 93347 + 3096*524288 = 1623288995, B = 935014461202, arrivals 200/200. -/
theorem cell18_arrivals :
    iter 200 935014461202 = 1 ∧ iter 200 8415130150817 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 935014461202 ↔ P 8415130150817 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 70, value 163064. -/
theorem cell18_meet : iter 70 935014461202 = iter 70 8415130150817 := by
  decide +kernel
/-- Cell 28 at j = 3096: u = 409824419 + 3096*452984832 = 1402850864291, B = 808042097831698, arrivals 297/297. -/
theorem cell28_arrivals :
    iter 297 808042097831698 = 1 ∧ iter 297 7272378880485281 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 808042097831698 ↔ P 7272378880485281 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 41, value 142359597101. -/
theorem cell28_meet : iter 41 808042097831698 = iter 41 7272378880485281 := by
  decide +kernel
/-- The 2 opposite-parity cells at j = 3096: [10, 16]. -/
theorem never_meet_cells (k : Nat) :
    iter k 3652284178 ≠ iter k 32870557601 ∧
    iter k 233756192530 ≠ iter k 2103805732769 :=
  ⟨cell10_never_meet k, cell16_never_meet k⟩

end GuardedOutstandingJ3096
