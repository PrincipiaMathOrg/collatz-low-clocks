set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 871.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 871, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 871 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 871.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ871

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










/-- Cell 0 at j = 871: u = 0 + 871*2 = 1742, B = 1003474, arrivals 147/63. -/
theorem cell0_arrivals :
    iter 147 1003474 = 1 ∧ iter 63 9031265 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1003474 ↔ P 9031265 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 146, value 2. -/
theorem cell0_meet : iter 146 1003474 = iter 146 9031265 := by
  decide +kernel
/-- Cell 1 at j = 871: u = 1 + 871*4 = 3485, B = 2007442, arrivals 48/64. -/
theorem cell1_arrivals :
    iter 48 2007442 = 1 ∧ iter 64 18066977 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2007442 ↔ P 18066977 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 63, value 2. -/
theorem cell1_meet : iter 63 2007442 = iter 63 18066977 := by
  decide +kernel
/-- Cell 2 at j = 871: u = 7 + 871*8 = 6975, B = 4017682, arrivals 168/65. -/
theorem cell2_arrivals :
    iter 168 4017682 = 1 ∧ iter 65 36159137 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4017682 ↔ P 36159137 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 4017682 ≠ iter k 36159137 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 871: u = 11 + 871*16 = 13947, B = 8033554, arrivals 112/169. -/
theorem cell3_arrivals :
    iter 112 8033554 = 1 ∧ iter 169 72301985 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8033554 ↔ P 72301985 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 8033554 ≠ iter k 72301985 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 871: u = 19 + 871*32 = 27891, B = 16065298, arrivals 113/235. -/
theorem cell4_arrivals :
    iter 113 16065298 = 1 ∧ iter 235 144587681 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16065298 ↔ P 144587681 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 234, value 2. -/
theorem cell4_meet : iter 234 16065298 = iter 234 144587681 := by
  decide +kernel
/-- Cell 5 at j = 871: u = 3 + 871*64 = 55747, B = 32110354, arrivals 114/152. -/
theorem cell5_arrivals :
    iter 114 32110354 = 1 ∧ iter 152 288993185 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 32110354 ↔ P 288993185 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 151, value 2. -/
theorem cell5_meet : iter 151 32110354 = iter 151 288993185 := by
  decide +kernel
/-- Cell 6 at j = 871: u = 99 + 871*128 = 111587, B = 64274194, arrivals 115/69. -/
theorem cell6_arrivals :
    iter 115 64274194 = 1 ∧ iter 69 578467745 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 64274194 ↔ P 578467745 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 114, value 2. -/
theorem cell6_meet : iter 114 64274194 = iter 114 578467745 := by
  decide +kernel
/-- Cell 7 at j = 871: u = 35 + 871*256 = 223011, B = 128454418, arrivals 165/70. -/
theorem cell7_arrivals :
    iter 165 128454418 = 1 ∧ iter 70 1156089761 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 128454418 ↔ P 1156089761 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 128454418 ≠ iter k 1156089761 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 871: u = 419 + 871*512 = 446371, B = 257109778, arrivals 117/174. -/
theorem cell8_arrivals :
    iter 117 257109778 = 1 ∧ iter 174 2313988001 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 257109778 ↔ P 2313988001 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 257109778 ≠ iter k 2313988001 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 871: u = 675 + 871*1024 = 892579, B = 514125586, arrivals 56/175. -/
theorem cell9_arrivals :
    iter 56 514125586 = 1 ∧ iter 175 4627130273 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 514125586 ↔ P 4627130273 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 514125586 ≠ iter k 4627130273 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 871: u = 163 + 871*2048 = 1783971, B = 1027567378, arrivals 119/157. -/
theorem cell10_arrivals :
    iter 119 1027567378 = 1 ∧ iter 157 9248106401 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1027567378 ↔ P 9248106401 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 156, value 2. -/
theorem cell10_meet : iter 156 1027567378 = iter 156 9248106401 := by
  decide +kernel
/-- Cell 11 at j = 871: u = 1187 + 871*4096 = 3568803, B = 2055630610, arrivals 74/120. -/
theorem cell11_arrivals :
    iter 74 2055630610 = 1 ∧ iter 120 18500675489 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2055630610 ↔ P 18500675489 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 119, value 2. -/
theorem cell11_meet : iter 119 2055630610 = iter 119 18500675489 := by
  decide +kernel
/-- Cell 12 at j = 871: u = 7331 + 871*8192 = 7142563, B = 4114116370, arrivals 178/216. -/
theorem cell12_arrivals :
    iter 178 4114116370 = 1 ∧ iter 216 37027047329 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4114116370 ↔ P 37027047329 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 215, value 2. -/
theorem cell12_meet : iter 215 4114116370 = iter 215 37027047329 := by
  decide +kernel
/-- Cell 13 at j = 871: u = 3235 + 871*16384 = 14273699, B = 8221650706, arrivals 141/152. -/
theorem cell13_arrivals :
    iter 141 8221650706 = 1 ∧ iter 152 73994856353 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8221650706 ↔ P 73994856353 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 8221650706 ≠ iter k 73994856353 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 871: u = 11427 + 871*32768 = 28552355, B = 16446156562, arrivals 180/199. -/
theorem cell14_arrivals :
    iter 180 16446156562 = 1 ∧ iter 199 148015409057 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16446156562 ↔ P 148015409057 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 16446156562 ≠ iter k 148015409057 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 871: u = 27811 + 871*131072 = 114191523, B = 65774317330, arrivals 182/144. -/
theorem cell16_arrivals :
    iter 182 65774317330 = 1 ∧ iter 144 591968855969 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 65774317330 ↔ P 591968855969 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 181, value 2. -/
theorem cell16_meet : iter 181 65774317330 = iter 181 591968855969 := by
  decide +kernel
/-- Cell 17 at j = 871: u = 224419 + 871*262144 = 228551843, B = 131645861650, arrivals 118/210. -/
theorem cell17_arrivals :
    iter 118 131645861650 = 1 ∧ iter 210 1184812754849 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 131645861650 ↔ P 1184812754849 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 209, value 2. -/
theorem cell17_meet : iter 209 131645861650 = iter 209 1184812754849 := by
  decide +kernel
/-- Cell 18 at j = 871: u = 93347 + 871*524288 = 456748195, B = 263086960402, arrivals 176/184. -/
theorem cell18_arrivals :
    iter 176 263086960402 = 1 ∧ iter 184 2367782643617 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 263086960402 ↔ P 2367782643617 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 183, value 2. -/
theorem cell18_meet : iter 183 263086960402 = iter 183 2367782643617 := by
  decide +kernel
/-- Cell 28 at j = 871: u = 409824419 + 871*452984832 = 394959613091, B = 227496737140498, arrivals 208/170. -/
theorem cell28_arrivals :
    iter 208 227496737140498 = 1 ∧ iter 170 2047470634264481 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 227496737140498 ↔ P 2047470634264481 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 207, value 2. -/
theorem cell28_meet : iter 207 227496737140498 = iter 207 2047470634264481 := by
  decide +kernel
/-- The 7 opposite-parity cells at j = 871: [2, 3, 7, 8, 9, 13, 14]. -/
theorem never_meet_cells (k : Nat) :
    iter k 4017682 ≠ iter k 36159137 ∧
    iter k 8033554 ≠ iter k 72301985 ∧
    iter k 128454418 ≠ iter k 1156089761 ∧
    iter k 257109778 ≠ iter k 2313988001 ∧
    iter k 514125586 ≠ iter k 4627130273 ∧
    iter k 8221650706 ≠ iter k 73994856353 ∧
    iter k 16446156562 ≠ iter k 148015409057 :=
  ⟨cell2_never_meet k, cell3_never_meet k, cell7_never_meet k, cell8_never_meet k, cell9_never_meet k, cell13_never_meet k, cell14_never_meet k⟩

end GuardedOutstandingJ871
