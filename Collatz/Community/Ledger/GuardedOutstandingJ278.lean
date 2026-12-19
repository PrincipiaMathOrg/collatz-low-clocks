set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 278.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 278, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 278 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 278.  For the 10 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ278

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










/-- Cell 0 at j = 278: u = 0 + 278*2 = 556, B = 320338, arrivals 82/50. -/
theorem cell0_arrivals :
    iter 82 320338 = 1 ∧ iter 50 2883041 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 320338 ↔ P 2883041 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 81, value 2. -/
theorem cell0_meet : iter 81 320338 = iter 81 2883041 := by
  decide +kernel
/-- Cell 1 at j = 278: u = 1 + 278*4 = 1113, B = 641170, arrivals 83/83. -/
theorem cell1_arrivals :
    iter 83 641170 = 1 ∧ iter 83 5770529 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 641170 ↔ P 5770529 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 16, value 64190. -/
theorem cell1_meet : iter 16 641170 = iter 16 5770529 := by
  decide +kernel
/-- Cell 2 at j = 278: u = 7 + 278*8 = 2231, B = 1285138, arrivals 84/141. -/
theorem cell2_arrivals :
    iter 84 1285138 = 1 ∧ iter 141 11566241 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1285138 ↔ P 11566241 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 1285138 ≠ iter k 11566241 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 278: u = 11 + 278*16 = 4459, B = 2568466, arrivals 42/69. -/
theorem cell3_arrivals :
    iter 42 2568466 = 1 ∧ iter 69 23116193 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2568466 ↔ P 23116193 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 2568466 ≠ iter k 23116193 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 278: u = 19 + 278*32 = 8915, B = 5135122, arrivals 86/86. -/
theorem cell4_arrivals :
    iter 86 5135122 = 1 ∧ iter 86 46216097 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5135122 ↔ P 46216097 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 37, value 4826. -/
theorem cell4_meet : iter 37 5135122 = iter 37 46216097 := by
  decide +kernel
/-- Cell 5 at j = 278: u = 3 + 278*64 = 17795, B = 10250002, arrivals 55/106. -/
theorem cell5_arrivals :
    iter 55 10250002 = 1 ∧ iter 106 92250017 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10250002 ↔ P 92250017 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 10250002 ≠ iter k 92250017 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 278: u = 99 + 278*128 = 35683, B = 20553490, arrivals 172/145. -/
theorem cell6_arrivals :
    iter 172 20553490 = 1 ∧ iter 145 184981409 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 20553490 ↔ P 184981409 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 20553490 ≠ iter k 184981409 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 278: u = 35 + 278*256 = 71203, B = 41013010, arrivals 73/73. -/
theorem cell7_arrivals :
    iter 73 41013010 = 1 ∧ iter 73 369117089 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 41013010 ↔ P 369117089 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 42, value 32516. -/
theorem cell7_meet : iter 42 41013010 = iter 42 369117089 := by
  decide +kernel
/-- Cell 8 at j = 278: u = 419 + 278*512 = 142755, B = 82226962, arrivals 147/82. -/
theorem cell8_arrivals :
    iter 147 82226962 = 1 ∧ iter 82 740042657 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 82226962 ↔ P 740042657 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 82226962 ≠ iter k 740042657 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 278: u = 675 + 278*1024 = 285347, B = 164359954, arrivals 159/94. -/
theorem cell9_arrivals :
    iter 159 164359954 = 1 ∧ iter 94 1479239585 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 164359954 ↔ P 1479239585 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 164359954 ≠ iter k 1479239585 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 278: u = 163 + 278*2048 = 569507, B = 328036114, arrivals 92/144. -/
theorem cell10_arrivals :
    iter 92 328036114 = 1 ∧ iter 144 2952325025 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 328036114 ↔ P 2952325025 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 143, value 2. -/
theorem cell10_meet : iter 143 328036114 = iter 143 2952325025 := by
  decide +kernel
/-- Cell 11 at j = 278: u = 1187 + 278*4096 = 1139875, B = 656568082, arrivals 123/169. -/
theorem cell11_arrivals :
    iter 123 656568082 = 1 ∧ iter 169 5909112737 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 656568082 ↔ P 5909112737 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 168, value 2. -/
theorem cell11_meet : iter 168 656568082 = iter 168 5909112737 := by
  decide +kernel
/-- Cell 12 at j = 278: u = 7331 + 278*8192 = 2284707, B = 1315991314, arrivals 94/170. -/
theorem cell12_arrivals :
    iter 94 1315991314 = 1 ∧ iter 170 11843921825 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1315991314 ↔ P 11843921825 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 169, value 2. -/
theorem cell12_meet : iter 169 1315991314 = iter 169 11843921825 := by
  decide +kernel
/-- Cell 13 at j = 278: u = 3235 + 278*16384 = 4557987, B = 2625400594, arrivals 114/179. -/
theorem cell13_arrivals :
    iter 114 2625400594 = 1 ∧ iter 179 23628605345 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2625400594 ↔ P 23628605345 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 2625400594 ≠ iter k 23628605345 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 278: u = 11427 + 278*32768 = 9120931, B = 5253656338, arrivals 153/148. -/
theorem cell14_arrivals :
    iter 153 5253656338 = 1 ∧ iter 148 47282907041 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5253656338 ↔ P 47282907041 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 5253656338 ≠ iter k 47282907041 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 278: u = 27811 + 278*131072 = 36465827, B = 21004316434, arrivals 136/174. -/
theorem cell16_arrivals :
    iter 136 21004316434 = 1 ∧ iter 174 189038847905 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 21004316434 ↔ P 189038847905 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 173, value 2. -/
theorem cell16_meet : iter 173 21004316434 = iter 173 189038847905 := by
  decide +kernel
/-- Cell 17 at j = 278: u = 224419 + 278*262144 = 73100451, B = 42105859858, arrivals 118/240. -/
theorem cell17_arrivals :
    iter 118 42105859858 = 1 ∧ iter 240 378952738721 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 42105859858 ↔ P 378952738721 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 239, value 2. -/
theorem cell17_meet : iter 239 42105859858 = iter 239 378952738721 := by
  decide +kernel
/-- Cell 18 at j = 278: u = 93347 + 278*524288 = 145845411, B = 84006956818, arrivals 195/138. -/
theorem cell18_arrivals :
    iter 195 84006956818 = 1 ∧ iter 138 756062611361 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 84006956818 ↔ P 756062611361 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 84006956818 ≠ iter k 756062611361 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 278: u = 409824419 + 278*452984832 = 126339607715, B = 72771614043922, arrivals 189/162. -/
theorem cell28_arrivals :
    iter 189 72771614043922 = 1 ∧ iter 162 654944526395297 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 72771614043922 ↔ P 654944526395297 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 72771614043922 ≠ iter k 654944526395297 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 10 opposite-parity cells at j = 278: [2, 3, 5, 6, 8, 9, 13, 14, 18, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 1285138 ≠ iter k 11566241 ∧
    iter k 2568466 ≠ iter k 23116193 ∧
    iter k 10250002 ≠ iter k 92250017 ∧
    iter k 20553490 ≠ iter k 184981409 ∧
    iter k 82226962 ≠ iter k 740042657 ∧
    iter k 164359954 ≠ iter k 1479239585 ∧
    iter k 2625400594 ≠ iter k 23628605345 ∧
    iter k 5253656338 ≠ iter k 47282907041 ∧
    iter k 84006956818 ≠ iter k 756062611361 ∧
    iter k 72771614043922 ≠ iter k 654944526395297 :=
  ⟨cell2_never_meet k, cell3_never_meet k, cell5_never_meet k, cell6_never_meet k, cell8_never_meet k, cell9_never_meet k, cell13_never_meet k, cell14_never_meet k, cell18_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ278
