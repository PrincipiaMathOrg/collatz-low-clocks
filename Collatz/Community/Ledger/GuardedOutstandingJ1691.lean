set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1691.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1691, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1691 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1691.  For the 4 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1691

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










/-- Cell 0 at j = 1691: u = 0 + 1691*2 = 3382, B = 1948114, arrivals 64/105. -/
theorem cell0_arrivals :
    iter 64 1948114 = 1 ∧ iter 105 17533025 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1948114 ↔ P 17533025 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 1948114 ≠ iter k 17533025 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 1691: u = 1 + 1691*4 = 6765, B = 3896722, arrivals 141/114. -/
theorem cell1_arrivals :
    iter 141 3896722 = 1 ∧ iter 114 35070497 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3896722 ↔ P 35070497 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 3896722 ≠ iter k 35070497 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 1691: u = 7 + 1691*8 = 13535, B = 7796242, arrivals 85/85. -/
theorem cell2_arrivals :
    iter 85 7796242 = 1 ∧ iter 85 70166177 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7796242 ↔ P 70166177 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 40, value 24725. -/
theorem cell2_meet : iter 40 7796242 = iter 40 70166177 := by
  decide +kernel
/-- Cell 3 at j = 1691: u = 11 + 1691*16 = 27067, B = 15590674, arrivals 105/143. -/
theorem cell3_arrivals :
    iter 105 15590674 = 1 ∧ iter 143 140316065 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15590674 ↔ P 140316065 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 142, value 2. -/
theorem cell3_meet : iter 142 15590674 = iter 142 140316065 := by
  decide +kernel
/-- Cell 4 at j = 1691: u = 19 + 1691*32 = 54131, B = 31179538, arrivals 144/136. -/
theorem cell4_arrivals :
    iter 144 31179538 = 1 ∧ iter 136 280615841 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 31179538 ↔ P 280615841 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 143, value 2. -/
theorem cell4_meet : iter 143 31179538 = iter 143 280615841 := by
  decide +kernel
/-- Cell 5 at j = 1691: u = 3 + 1691*64 = 108227, B = 62338834, arrivals 80/80. -/
theorem cell5_arrivals :
    iter 80 62338834 = 1 ∧ iter 80 561049505 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 62338834 ↔ P 561049505 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 61, value 1856. -/
theorem cell5_meet : iter 61 62338834 = iter 61 561049505 := by
  decide +kernel
/-- Cell 6 at j = 1691: u = 99 + 1691*128 = 216547, B = 124731154, arrivals 173/89. -/
theorem cell6_arrivals :
    iter 173 124731154 = 1 ∧ iter 89 1122580385 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 124731154 ↔ P 1122580385 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 172, value 2. -/
theorem cell6_meet : iter 172 124731154 = iter 172 1122580385 := by
  decide +kernel
/-- Cell 7 at j = 1691: u = 35 + 1691*256 = 432931, B = 249368338, arrivals 139/139. -/
theorem cell7_arrivals :
    iter 139 249368338 = 1 ∧ iter 139 2244315041 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 249368338 ↔ P 2244315041 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 25, value 959738159. -/
theorem cell7_meet : iter 25 249368338 = iter 25 2244315041 := by
  decide +kernel
/-- Cell 8 at j = 1691: u = 419 + 1691*512 = 866211, B = 498937618, arrivals 110/167. -/
theorem cell8_arrivals :
    iter 110 498937618 = 1 ∧ iter 167 4490438561 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 498937618 ↔ P 4490438561 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 498937618 ≠ iter k 4490438561 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 1691: u = 675 + 1691*1024 = 1732259, B = 997781266, arrivals 111/141. -/
theorem cell9_arrivals :
    iter 111 997781266 = 1 ∧ iter 141 8980031393 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 997781266 ↔ P 8980031393 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 140, value 2. -/
theorem cell9_meet : iter 140 997781266 = iter 140 8980031393 := by
  decide +kernel
/-- Cell 10 at j = 1691: u = 163 + 1691*2048 = 3463331, B = 1994878738, arrivals 115/215. -/
theorem cell10_arrivals :
    iter 115 1994878738 = 1 ∧ iter 215 17953908641 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1994878738 ↔ P 17953908641 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 214, value 2. -/
theorem cell10_meet : iter 214 1994878738 = iter 214 17953908641 := by
  decide +kernel
/-- Cell 11 at j = 1691: u = 1187 + 1691*4096 = 6927523, B = 3990253330, arrivals 159/113. -/
theorem cell11_arrivals :
    iter 159 3990253330 = 1 ∧ iter 113 35912279969 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3990253330 ↔ P 35912279969 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 158, value 2. -/
theorem cell11_meet : iter 158 3990253330 = iter 158 35912279969 := by
  decide +kernel
/-- Cell 12 at j = 1691: u = 7331 + 1691*8192 = 13860003, B = 7983361810, arrivals 152/225. -/
theorem cell12_arrivals :
    iter 152 7983361810 = 1 ∧ iter 225 71850256289 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7983361810 ↔ P 71850256289 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 7983361810 ≠ iter k 71850256289 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 1691: u = 3235 + 1691*16384 = 27708579, B = 15960141586, arrivals 145/313. -/
theorem cell13_arrivals :
    iter 145 15960141586 = 1 ∧ iter 313 143641274273 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15960141586 ↔ P 143641274273 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 312, value 2. -/
theorem cell13_meet : iter 312 15960141586 = iter 312 143641274273 := by
  decide +kernel
/-- Cell 14 at j = 1691: u = 11427 + 1691*32768 = 55422115, B = 31923138322, arrivals 219/119. -/
theorem cell14_arrivals :
    iter 219 31923138322 = 1 ∧ iter 119 287308244897 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 31923138322 ↔ P 287308244897 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 218, value 2. -/
theorem cell14_meet : iter 218 31923138322 = iter 218 287308244897 := by
  decide +kernel
/-- Cell 16 at j = 1691: u = 27811 + 1691*131072 = 221670563, B = 127682244370, arrivals 91/91. -/
theorem cell16_arrivals :
    iter 91 127682244370 = 1 ∧ iter 91 1149140199329 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 127682244370 ↔ P 1149140199329 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 28, value 252781733. -/
theorem cell16_meet : iter 28 127682244370 = iter 28 1149140199329 := by
  decide +kernel
/-- Cell 17 at j = 1691: u = 224419 + 1691*262144 = 443509923, B = 255461715730, arrivals 100/184. -/
theorem cell17_arrivals :
    iter 100 255461715730 = 1 ∧ iter 184 2299155441569 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 255461715730 ↔ P 2299155441569 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 183, value 2. -/
theorem cell17_meet : iter 183 255461715730 = iter 183 2299155441569 := by
  decide +kernel
/-- Cell 18 at j = 1691: u = 93347 + 1691*524288 = 886664355, B = 510718668562, arrivals 120/242. -/
theorem cell18_arrivals :
    iter 120 510718668562 = 1 ∧ iter 242 4596468017057 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 510718668562 ↔ P 4596468017057 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 241, value 2. -/
theorem cell18_meet : iter 241 510718668562 = iter 241 4596468017057 := by
  decide +kernel
/-- Cell 28 at j = 1691: u = 409824419 + 1691*452984832 = 766407175331, B = 441450532990738, arrivals 228/128. -/
theorem cell28_arrivals :
    iter 228 441450532990738 = 1 ∧ iter 128 3973054796916641 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 441450532990738 ↔ P 3973054796916641 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 227, value 2. -/
theorem cell28_meet : iter 227 441450532990738 = iter 227 3973054796916641 := by
  decide +kernel
/-- The 4 opposite-parity cells at j = 1691: [0, 1, 8, 12]. -/
theorem never_meet_cells (k : Nat) :
    iter k 1948114 ≠ iter k 17533025 ∧
    iter k 3896722 ≠ iter k 35070497 ∧
    iter k 498937618 ≠ iter k 4490438561 ∧
    iter k 7983361810 ≠ iter k 71850256289 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell8_never_meet k, cell12_never_meet k⟩

end GuardedOutstandingJ1691
