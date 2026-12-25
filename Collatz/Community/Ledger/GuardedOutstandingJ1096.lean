set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1096.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1096, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1096 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1096.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1096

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










/-- Cell 0 at j = 1096: u = 0 + 1096*2 = 2192, B = 1262674, arrivals 152/244. -/
theorem cell0_arrivals :
    iter 152 1262674 = 1 ∧ iter 244 11364065 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1262674 ↔ P 11364065 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 243, value 2. -/
theorem cell0_meet : iter 243 1262674 = iter 243 11364065 := by
  decide +kernel
/-- Cell 1 at j = 1096: u = 1 + 1096*4 = 4385, B = 2525842, arrivals 77/104. -/
theorem cell1_arrivals :
    iter 77 2525842 = 1 ∧ iter 104 22732577 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2525842 ↔ P 22732577 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 2525842 ≠ iter k 22732577 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 1096: u = 7 + 1096*8 = 8775, B = 5054482, arrivals 124/273. -/
theorem cell2_arrivals :
    iter 124 5054482 = 1 ∧ iter 273 45490337 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5054482 ↔ P 45490337 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 5054482 ≠ iter k 45490337 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 1096: u = 11 + 1096*16 = 17547, B = 10107154, arrivals 117/285. -/
theorem cell3_arrivals :
    iter 117 10107154 = 1 ∧ iter 285 90964385 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10107154 ↔ P 90964385 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 284, value 2. -/
theorem cell3_meet : iter 284 10107154 = iter 284 90964385 := by
  decide +kernel
/-- Cell 4 at j = 1096: u = 19 + 1096*32 = 35091, B = 20212498, arrivals 107/91. -/
theorem cell4_arrivals :
    iter 107 20212498 = 1 ∧ iter 91 181912481 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 20212498 ↔ P 181912481 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 106, value 2. -/
theorem cell4_meet : iter 106 20212498 = iter 106 181912481 := by
  decide +kernel
/-- Cell 5 at j = 1096: u = 3 + 1096*64 = 70147, B = 40404754, arrivals 76/76. -/
theorem cell5_arrivals :
    iter 76 40404754 = 1 ∧ iter 76 363642785 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 40404754 ↔ P 363642785 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 36, value 227792. -/
theorem cell5_meet : iter 36 40404754 = iter 36 363642785 := by
  decide +kernel
/-- Cell 6 at j = 1096: u = 99 + 1096*128 = 140387, B = 80862994, arrivals 77/109. -/
theorem cell6_arrivals :
    iter 77 80862994 = 1 ∧ iter 109 727766945 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 80862994 ↔ P 727766945 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 108, value 2. -/
theorem cell6_meet : iter 108 80862994 = iter 108 727766945 := by
  decide +kernel
/-- Cell 7 at j = 1096: u = 35 + 1096*256 = 280611, B = 161632018, arrivals 94/94. -/
theorem cell7_arrivals :
    iter 94 161632018 = 1 ∧ iter 94 1454688161 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 161632018 ↔ P 1454688161 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 16181453. -/
theorem cell7_meet : iter 16 161632018 = iter 16 1454688161 := by
  decide +kernel
/-- Cell 8 at j = 1096: u = 419 + 1096*512 = 561571, B = 323464978, arrivals 149/149. -/
theorem cell8_arrivals :
    iter 149 323464978 = 1 ∧ iter 149 2911184801 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 323464978 ↔ P 2911184801 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 18, value 24287267. -/
theorem cell8_meet : iter 18 323464978 = iter 18 2911184801 := by
  decide +kernel
/-- Cell 9 at j = 1096: u = 675 + 1096*1024 = 1122979, B = 646835986, arrivals 104/80. -/
theorem cell9_arrivals :
    iter 104 646835986 = 1 ∧ iter 80 5821523873 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 646835986 ↔ P 5821523873 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 103, value 2. -/
theorem cell9_meet : iter 103 646835986 = iter 103 5821523873 := by
  decide +kernel
/-- Cell 10 at j = 1096: u = 163 + 1096*2048 = 2244771, B = 1292988178, arrivals 189/170. -/
theorem cell10_arrivals :
    iter 189 1292988178 = 1 ∧ iter 170 11636893601 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1292988178 ↔ P 11636893601 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 1292988178 ≠ iter k 11636893601 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 1096: u = 1187 + 1096*4096 = 4490403, B = 2586472210, arrivals 125/114. -/
theorem cell11_arrivals :
    iter 125 2586472210 = 1 ∧ iter 114 23278249889 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2586472210 ↔ P 23278249889 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 2586472210 ≠ iter k 23278249889 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 1096: u = 7331 + 1096*8192 = 8985763, B = 5175799570, arrivals 126/126. -/
theorem cell12_arrivals :
    iter 126 5175799570 = 1 ∧ iter 126 46582196129 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5175799570 ↔ P 46582196129 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 52, value 324587. -/
theorem cell12_meet : iter 52 5175799570 = iter 52 46582196129 := by
  decide +kernel
/-- Cell 13 at j = 1096: u = 3235 + 1096*16384 = 17960099, B = 10345017106, arrivals 165/257. -/
theorem cell13_arrivals :
    iter 165 10345017106 = 1 ∧ iter 257 93105153953 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10345017106 ↔ P 93105153953 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 256, value 2. -/
theorem cell13_meet : iter 256 10345017106 = iter 256 93105153953 := by
  decide +kernel
/-- Cell 14 at j = 1096: u = 11427 + 1096*32768 = 35925155, B = 20692889362, arrivals 128/128. -/
theorem cell14_arrivals :
    iter 128 20692889362 = 1 ∧ iter 128 186236004257 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 20692889362 ↔ P 186236004257 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 29, value 61450805. -/
theorem cell14_meet : iter 29 20692889362 = iter 29 186236004257 := by
  decide +kernel
/-- Cell 16 at j = 1096: u = 27811 + 1096*131072 = 143682723, B = 82761248530, arrivals 130/87. -/
theorem cell16_arrivals :
    iter 130 82761248530 = 1 ∧ iter 87 744851236769 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 82761248530 ↔ P 744851236769 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 82761248530 ≠ iter k 744851236769 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 1096: u = 224419 + 1096*262144 = 287534243, B = 165619724050, arrivals 104/188. -/
theorem cell17_arrivals :
    iter 104 165619724050 = 1 ∧ iter 188 1490577516449 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 165619724050 ↔ P 1490577516449 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 187, value 2. -/
theorem cell17_meet : iter 187 165619724050 = iter 187 1490577516449 := by
  decide +kernel
/-- Cell 18 at j = 1096: u = 93347 + 1096*524288 = 574712995, B = 331034685202, arrivals 89/216. -/
theorem cell18_arrivals :
    iter 89 331034685202 = 1 ∧ iter 216 2979312166817 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 331034685202 ↔ P 2979312166817 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 331034685202 ≠ iter k 2979312166817 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 1096: u = 409824419 + 1096*452984832 = 496881200291, B = 286203571367698, arrivals 194/194. -/
theorem cell28_arrivals :
    iter 194 286203571367698 = 1 ∧ iter 194 2575832142309281 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 286203571367698 ↔ P 2575832142309281 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 37, value 89640709382. -/
theorem cell28_meet : iter 37 286203571367698 = iter 37 2575832142309281 := by
  decide +kernel
/-- The 6 opposite-parity cells at j = 1096: [1, 2, 10, 11, 16, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 2525842 ≠ iter k 22732577 ∧
    iter k 5054482 ≠ iter k 45490337 ∧
    iter k 1292988178 ≠ iter k 11636893601 ∧
    iter k 2586472210 ≠ iter k 23278249889 ∧
    iter k 82761248530 ≠ iter k 744851236769 ∧
    iter k 331034685202 ≠ iter k 2979312166817 :=
  ⟨cell1_never_meet k, cell2_never_meet k, cell10_never_meet k, cell11_never_meet k, cell16_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ1096
