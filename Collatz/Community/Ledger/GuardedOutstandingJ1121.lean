set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1121.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1121, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1121 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1121.  For the 9 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1121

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










/-- Cell 0 at j = 1121: u = 0 + 1121*2 = 2242, B = 1291474, arrivals 141/141. -/
theorem cell0_arrivals :
    iter 141 1291474 = 1 ∧ iter 141 11623265 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1291474 ↔ P 11623265 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 64, value 31529. -/
theorem cell0_meet : iter 64 1291474 = iter 64 11623265 := by
  decide +kernel
/-- Cell 1 at j = 1121: u = 1 + 1121*4 = 4485, B = 2583442, arrivals 115/104. -/
theorem cell1_arrivals :
    iter 115 2583442 = 1 ∧ iter 104 23250977 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2583442 ↔ P 23250977 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 2583442 ≠ iter k 23250977 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 1121: u = 7 + 1121*8 = 8975, B = 5169682, arrivals 105/227. -/
theorem cell2_arrivals :
    iter 105 5169682 = 1 ∧ iter 227 46527137 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5169682 ↔ P 46527137 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 226, value 2. -/
theorem cell2_meet : iter 226 5169682 = iter 226 46527137 := by
  decide +kernel
/-- Cell 3 at j = 1121: u = 11 + 1121*16 = 17947, B = 10337554, arrivals 106/79. -/
theorem cell3_arrivals :
    iter 106 10337554 = 1 ∧ iter 79 93037985 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10337554 ↔ P 93037985 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 10337554 ≠ iter k 93037985 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 1121: u = 19 + 1121*32 = 35891, B = 20673298, arrivals 72/229. -/
theorem cell4_arrivals :
    iter 72 20673298 = 1 ∧ iter 229 186059681 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 20673298 ↔ P 186059681 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 20673298 ≠ iter k 186059681 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 1121: u = 3 + 1121*64 = 71747, B = 41326354, arrivals 89/89. -/
theorem cell5_arrivals :
    iter 89 41326354 = 1 ∧ iter 89 371937185 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 41326354 ↔ P 371937185 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 29, value 1104527. -/
theorem cell5_meet : iter 29 41326354 = iter 29 371937185 := by
  decide +kernel
/-- Cell 6 at j = 1121: u = 99 + 1121*128 = 143587, B = 82706194, arrivals 120/109. -/
theorem cell6_arrivals :
    iter 120 82706194 = 1 ∧ iter 109 744355745 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 82706194 ↔ P 744355745 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 82706194 ≠ iter k 744355745 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 1121: u = 35 + 1121*256 = 287011, B = 165318418, arrivals 94/94. -/
theorem cell7_arrivals :
    iter 94 165318418 = 1 ∧ iter 94 1487865761 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 165318418 ↔ P 1487865761 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 17, value 24825764. -/
theorem cell7_meet : iter 17 165318418 = iter 17 1487865761 := by
  decide +kernel
/-- Cell 8 at j = 1121: u = 419 + 1121*512 = 574371, B = 330837778, arrivals 187/187. -/
theorem cell8_arrivals :
    iter 187 330837778 = 1 ∧ iter 187 2977540001 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 330837778 ↔ P 2977540001 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 32, value 3315854. -/
theorem cell8_meet : iter 32 330837778 = iter 32 2977540001 := by
  decide +kernel
/-- Cell 9 at j = 1121: u = 675 + 1121*1024 = 1148579, B = 661581586, arrivals 96/96. -/
theorem cell9_arrivals :
    iter 96 661581586 = 1 ∧ iter 96 5954234273 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 661581586 ↔ P 5954234273 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 23, value 41912984. -/
theorem cell9_meet : iter 23 661581586 = iter 23 5954234273 := by
  decide +kernel
/-- Cell 10 at j = 1121: u = 163 + 1121*2048 = 2295971, B = 1322479378, arrivals 124/151. -/
theorem cell10_arrivals :
    iter 124 1322479378 = 1 ∧ iter 151 11902314401 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1322479378 ↔ P 11902314401 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 1322479378 ≠ iter k 11902314401 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 1121: u = 1187 + 1121*4096 = 4592803, B = 2645454610, arrivals 114/152. -/
theorem cell11_arrivals :
    iter 114 2645454610 = 1 ∧ iter 152 23809091489 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2645454610 ↔ P 23809091489 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 151, value 2. -/
theorem cell11_meet : iter 151 2645454610 = iter 151 23809091489 := by
  decide +kernel
/-- Cell 12 at j = 1121: u = 7331 + 1121*8192 = 9190563, B = 5293764370, arrivals 115/161. -/
theorem cell12_arrivals :
    iter 115 5293764370 = 1 ∧ iter 161 47643879329 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5293764370 ↔ P 47643879329 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 160, value 2. -/
theorem cell12_meet : iter 160 5293764370 = iter 160 47643879329 := by
  decide +kernel
/-- Cell 13 at j = 1121: u = 3235 + 1121*16384 = 18369699, B = 10580946706, arrivals 341/154. -/
theorem cell13_arrivals :
    iter 341 10580946706 = 1 ∧ iter 154 95228520353 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10580946706 ↔ P 95228520353 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 10580946706 ≠ iter k 95228520353 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 1121: u = 11427 + 1121*32768 = 36744355, B = 21164748562, arrivals 193/90. -/
theorem cell14_arrivals :
    iter 193 21164748562 = 1 ∧ iter 90 190482737057 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 21164748562 ↔ P 190482737057 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 21164748562 ≠ iter k 190482737057 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 1121: u = 27811 + 1121*131072 = 146959523, B = 84648685330, arrivals 195/119. -/
theorem cell16_arrivals :
    iter 195 84648685330 = 1 ∧ iter 119 761838167969 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 84648685330 ↔ P 761838167969 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 194, value 2. -/
theorem cell16_meet : iter 194 84648685330 = iter 194 761838167969 := by
  decide +kernel
/-- Cell 17 at j = 1121: u = 224419 + 1121*262144 = 294087843, B = 169394597650, arrivals 223/139. -/
theorem cell17_arrivals :
    iter 223 169394597650 = 1 ∧ iter 139 1524551378849 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 169394597650 ↔ P 1524551378849 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 222, value 2. -/
theorem cell17_meet : iter 222 169394597650 = iter 222 1524551378849 := by
  decide +kernel
/-- Cell 18 at j = 1121: u = 93347 + 1121*524288 = 587820195, B = 338584432402, arrivals 219/102. -/
theorem cell18_arrivals :
    iter 219 338584432402 = 1 ∧ iter 102 3047259891617 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 338584432402 ↔ P 3047259891617 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 338584432402 ≠ iter k 3047259891617 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 1121: u = 409824419 + 1121*452984832 = 508205821091, B = 292726552948498, arrivals 229/324. -/
theorem cell28_arrivals :
    iter 229 292726552948498 = 1 ∧ iter 324 2634538976536481 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 292726552948498 ↔ P 2634538976536481 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 292726552948498 ≠ iter k 2634538976536481 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 9 opposite-parity cells at j = 1121: [1, 3, 4, 6, 10, 13, 14, 18, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 2583442 ≠ iter k 23250977 ∧
    iter k 10337554 ≠ iter k 93037985 ∧
    iter k 20673298 ≠ iter k 186059681 ∧
    iter k 82706194 ≠ iter k 744355745 ∧
    iter k 1322479378 ≠ iter k 11902314401 ∧
    iter k 10580946706 ≠ iter k 95228520353 ∧
    iter k 21164748562 ≠ iter k 190482737057 ∧
    iter k 338584432402 ≠ iter k 3047259891617 ∧
    iter k 292726552948498 ≠ iter k 2634538976536481 :=
  ⟨cell1_never_meet k, cell3_never_meet k, cell4_never_meet k, cell6_never_meet k, cell10_never_meet k, cell13_never_meet k, cell14_never_meet k, cell18_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ1121
