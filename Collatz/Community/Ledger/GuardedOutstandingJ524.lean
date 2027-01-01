set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 524.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 524, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 524 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 524.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ524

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










/-- Cell 0 at j = 524: u = 0 + 524*2 = 1048, B = 603730, arrivals 78/78. -/
theorem cell0_arrivals :
    iter 78 603730 = 1 ∧ iter 78 5433569 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 603730 ↔ P 5433569 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 49, value 911. -/
theorem cell0_meet : iter 49 603730 = iter 49 5433569 := by
  decide +kernel
/-- Cell 1 at j = 524: u = 1 + 524*4 = 2097, B = 1207954, arrivals 79/133. -/
theorem cell1_arrivals :
    iter 79 1207954 = 1 ∧ iter 133 10871585 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1207954 ↔ P 10871585 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 132, value 2. -/
theorem cell1_meet : iter 132 1207954 = iter 132 10871585 := by
  decide +kernel
/-- Cell 2 at j = 524: u = 7 + 524*8 = 4199, B = 2418706, arrivals 126/153. -/
theorem cell2_arrivals :
    iter 126 2418706 = 1 ∧ iter 153 21768353 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2418706 ↔ P 21768353 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 2418706 ≠ iter k 21768353 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 524: u = 11 + 524*16 = 8395, B = 4835602, arrivals 219/219. -/
theorem cell3_arrivals :
    iter 219 4835602 = 1 ∧ iter 219 43520417 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4835602 ↔ P 43520417 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 101, value 242561. -/
theorem cell3_meet : iter 101 4835602 = iter 101 43520417 := by
  decide +kernel
/-- Cell 4 at j = 524: u = 19 + 524*32 = 16787, B = 9669394, arrivals 79/136. -/
theorem cell4_arrivals :
    iter 79 9669394 = 1 ∧ iter 136 87024545 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9669394 ↔ P 87024545 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 9669394 ≠ iter k 87024545 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 524: u = 3 + 524*64 = 33539, B = 19318546, arrivals 194/110. -/
theorem cell5_arrivals :
    iter 194 19318546 = 1 ∧ iter 110 173866913 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19318546 ↔ P 173866913 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 193, value 2. -/
theorem cell5_meet : iter 193 19318546 = iter 193 173866913 := by
  decide +kernel
/-- Cell 6 at j = 524: u = 99 + 524*128 = 67171, B = 38690578, arrivals 165/165. -/
theorem cell6_arrivals :
    iter 165 38690578 = 1 ∧ iter 165 348215201 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 38690578 ↔ P 348215201 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 20, value 2178803. -/
theorem cell6_meet : iter 20 38690578 = iter 20 348215201 := by
  decide +kernel
/-- Cell 7 at j = 524: u = 35 + 524*256 = 134179, B = 77287186, arrivals 158/158. -/
theorem cell7_arrivals :
    iter 158 77287186 = 1 ∧ iter 158 695584673 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 77287186 ↔ P 695584673 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 7737446. -/
theorem cell7_meet : iter 16 77287186 = iter 16 695584673 := by
  decide +kernel
/-- Cell 8 at j = 524: u = 419 + 524*512 = 268707, B = 154775314, arrivals 140/102. -/
theorem cell8_arrivals :
    iter 140 154775314 = 1 ∧ iter 102 1392977825 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 154775314 ↔ P 1392977825 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 139, value 2. -/
theorem cell8_meet : iter 139 154775314 = iter 139 1392977825 := by
  decide +kernel
/-- Cell 9 at j = 524: u = 675 + 524*1024 = 537251, B = 309456658, arrivals 168/141. -/
theorem cell9_arrivals :
    iter 168 309456658 = 1 ∧ iter 141 2785109921 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 309456658 ↔ P 2785109921 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 309456658 ≠ iter k 2785109921 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 524: u = 163 + 524*2048 = 1073315, B = 618229522, arrivals 88/107. -/
theorem cell10_arrivals :
    iter 88 618229522 = 1 ∧ iter 107 5564065697 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 618229522 ↔ P 5564065697 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 618229522 ≠ iter k 5564065697 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 524: u = 1187 + 524*4096 = 2147491, B = 1236954898, arrivals 143/170. -/
theorem cell11_arrivals :
    iter 143 1236954898 = 1 ∧ iter 170 11132594081 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1236954898 ↔ P 11132594081 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 1236954898 ≠ iter k 11132594081 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 524: u = 7331 + 524*8192 = 4299939, B = 2476764946, arrivals 136/182. -/
theorem cell12_arrivals :
    iter 136 2476764946 = 1 ∧ iter 182 22290884513 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2476764946 ↔ P 22290884513 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 181, value 2. -/
theorem cell12_meet : iter 181 2476764946 = iter 181 22290884513 := by
  decide +kernel
/-- Cell 13 at j = 524: u = 3235 + 524*16384 = 8588451, B = 4946947858, arrivals 137/145. -/
theorem cell13_arrivals :
    iter 137 4946947858 = 1 ∧ iter 145 44522530721 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4946947858 ↔ P 44522530721 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 144, value 2. -/
theorem cell13_meet : iter 144 4946947858 = iter 144 44522530721 := by
  decide +kernel
/-- Cell 14 at j = 524: u = 11427 + 524*32768 = 17181859, B = 9896750866, arrivals 165/173. -/
theorem cell14_arrivals :
    iter 165 9896750866 = 1 ∧ iter 173 89070757793 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9896750866 ↔ P 89070757793 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 172, value 2. -/
theorem cell14_meet : iter 172 9896750866 = iter 172 89070757793 := by
  decide +kernel
/-- Cell 16 at j = 524: u = 27811 + 524*131072 = 68709539, B = 39576694546, arrivals 270/224. -/
theorem cell16_arrivals :
    iter 270 39576694546 = 1 ∧ iter 224 356190250913 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 39576694546 ↔ P 356190250913 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 269, value 2. -/
theorem cell16_meet : iter 269 39576694546 = iter 269 356190250913 := by
  decide +kernel
/-- Cell 17 at j = 524: u = 224419 + 524*262144 = 137587875, B = 79250616082, arrivals 141/168. -/
theorem cell17_arrivals :
    iter 141 79250616082 = 1 ∧ iter 168 713255544737 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 79250616082 ↔ P 713255544737 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 79250616082 ≠ iter k 713255544737 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 524: u = 93347 + 524*524288 = 274820259, B = 158296469266, arrivals 188/188. -/
theorem cell18_arrivals :
    iter 188 158296469266 = 1 ∧ iter 188 1424668223393 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 158296469266 ↔ P 1424668223393 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 50, value 39708326. -/
theorem cell18_meet : iter 50 158296469266 = iter 50 1424668223393 := by
  decide +kernel
/-- Cell 28 at j = 524: u = 409824419 + 524*452984832 = 237773876387, B = 136957752798994, arrivals 174/182. -/
theorem cell28_arrivals :
    iter 174 136957752798994 = 1 ∧ iter 182 1232619775190945 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 136957752798994 ↔ P 1232619775190945 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 181, value 2. -/
theorem cell28_meet : iter 181 136957752798994 = iter 181 1232619775190945 := by
  decide +kernel
/-- The 6 opposite-parity cells at j = 524: [2, 4, 9, 10, 11, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 2418706 ≠ iter k 21768353 ∧
    iter k 9669394 ≠ iter k 87024545 ∧
    iter k 309456658 ≠ iter k 2785109921 ∧
    iter k 618229522 ≠ iter k 5564065697 ∧
    iter k 1236954898 ≠ iter k 11132594081 ∧
    iter k 79250616082 ≠ iter k 713255544737 :=
  ⟨cell2_never_meet k, cell4_never_meet k, cell9_never_meet k, cell10_never_meet k, cell11_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ524
