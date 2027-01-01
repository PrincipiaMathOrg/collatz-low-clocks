set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1846.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1846, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1846 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1846.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1846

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










/-- Cell 0 at j = 1846: u = 0 + 1846*2 = 3692, B = 2126674, arrivals 175/72. -/
theorem cell0_arrivals :
    iter 175 2126674 = 1 ∧ iter 72 19140065 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2126674 ↔ P 19140065 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 2126674 ≠ iter k 19140065 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 1846: u = 1 + 1846*4 = 7385, B = 4253842, arrivals 73/157. -/
theorem cell1_arrivals :
    iter 73 4253842 = 1 ∧ iter 157 38284577 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4253842 ↔ P 38284577 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 156, value 2. -/
theorem cell1_meet : iter 156 4253842 = iter 156 38284577 := by
  decide +kernel
/-- Cell 2 at j = 1846: u = 7 + 1846*8 = 14775, B = 8510482, arrivals 158/158. -/
theorem cell2_arrivals :
    iter 158 8510482 = 1 ∧ iter 158 76594337 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8510482 ↔ P 76594337 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 83, value 290. -/
theorem cell2_meet : iter 83 8510482 = iter 83 76594337 := by
  decide +kernel
/-- Cell 3 at j = 1846: u = 11 + 1846*16 = 29547, B = 17019154, arrivals 159/105. -/
theorem cell3_arrivals :
    iter 159 17019154 = 1 ∧ iter 105 153172385 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17019154 ↔ P 153172385 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 158, value 2. -/
theorem cell3_meet : iter 158 17019154 = iter 158 153172385 := by
  decide +kernel
/-- Cell 4 at j = 1846: u = 19 + 1846*32 = 59091, B = 34036498, arrivals 114/103. -/
theorem cell4_arrivals :
    iter 114 34036498 = 1 ∧ iter 103 306328481 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 34036498 ↔ P 306328481 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 34036498 ≠ iter k 306328481 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 1846: u = 3 + 1846*64 = 118147, B = 68052754, arrivals 96/161. -/
theorem cell5_arrivals :
    iter 96 68052754 = 1 ∧ iter 161 612474785 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 68052754 ↔ P 612474785 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 68052754 ≠ iter k 612474785 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 1846: u = 99 + 1846*128 = 236387, B = 136158994, arrivals 181/143. -/
theorem cell6_arrivals :
    iter 181 136158994 = 1 ∧ iter 143 1225430945 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 136158994 ↔ P 1225430945 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 180, value 2. -/
theorem cell6_meet : iter 180 136158994 = iter 180 1225430945 := by
  decide +kernel
/-- Cell 7 at j = 1846: u = 35 + 1846*256 = 472611, B = 272224018, arrivals 158/144. -/
theorem cell7_arrivals :
    iter 158 272224018 = 1 ∧ iter 144 2450016161 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 272224018 ↔ P 2450016161 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 157, value 2. -/
theorem cell7_meet : iter 157 272224018 = iter 157 2450016161 := by
  decide +kernel
/-- Cell 8 at j = 1846: u = 419 + 1846*512 = 945571, B = 544648978, arrivals 145/145. -/
theorem cell8_arrivals :
    iter 145 544648978 = 1 ∧ iter 145 4901840801 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 544648978 ↔ P 4901840801 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 47, value 9836930. -/
theorem cell8_meet : iter 47 544648978 = iter 47 4901840801 := by
  decide +kernel
/-- Cell 9 at j = 1846: u = 675 + 1846*1024 = 1890979, B = 1089203986, arrivals 146/165. -/
theorem cell9_arrivals :
    iter 146 1089203986 = 1 ∧ iter 165 9802835873 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1089203986 ↔ P 9802835873 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 1089203986 ≠ iter k 9802835873 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 1846: u = 163 + 1846*2048 = 3780771, B = 2177724178, arrivals 147/112. -/
theorem cell10_arrivals :
    iter 147 2177724178 = 1 ∧ iter 112 19599517601 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2177724178 ↔ P 19599517601 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 2177724178 ≠ iter k 19599517601 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 1846: u = 1187 + 1846*4096 = 7562403, B = 4355944210, arrivals 83/178. -/
theorem cell11_arrivals :
    iter 83 4355944210 = 1 ∧ iter 178 39203497889 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4355944210 ↔ P 39203497889 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 4355944210 ≠ iter k 39203497889 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 1846: u = 7331 + 1846*8192 = 15129763, B = 8714743570, arrivals 149/84. -/
theorem cell12_arrivals :
    iter 149 8714743570 = 1 ∧ iter 84 78432692129 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8714743570 ↔ P 78432692129 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 8714743570 ≠ iter k 78432692129 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 1846: u = 3235 + 1846*16384 = 30248099, B = 17422905106, arrivals 169/188. -/
theorem cell13_arrivals :
    iter 169 17422905106 = 1 ∧ iter 188 156806145953 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17422905106 ↔ P 156806145953 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 17422905106 ≠ iter k 156806145953 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 1846: u = 11427 + 1846*32768 = 60501155, B = 34848665362, arrivals 189/235. -/
theorem cell14_arrivals :
    iter 189 34848665362 = 1 ∧ iter 235 313637988257 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 34848665362 ↔ P 313637988257 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 234, value 2. -/
theorem cell14_meet : iter 234 34848665362 = iter 234 313637988257 := by
  decide +kernel
/-- Cell 16 at j = 1846: u = 27811 + 1846*131072 = 241986723, B = 139384352530, arrivals 191/191. -/
theorem cell16_arrivals :
    iter 191 139384352530 = 1 ∧ iter 191 1254459172769 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 139384352530 ↔ P 1254459172769 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 33, value 232832171. -/
theorem cell16_meet : iter 33 139384352530 = iter 33 1254459172769 := by
  decide +kernel
/-- Cell 17 at j = 1846: u = 224419 + 1846*262144 = 484142243, B = 278865932050, arrivals 116/230. -/
theorem cell17_arrivals :
    iter 116 278865932050 = 1 ∧ iter 230 2509793388449 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 278865932050 ↔ P 2509793388449 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 229, value 2. -/
theorem cell17_meet : iter 229 278865932050 = iter 229 2509793388449 := by
  decide +kernel
/-- Cell 18 at j = 1846: u = 93347 + 1846*524288 = 967928995, B = 557527101202, arrivals 155/193. -/
theorem cell18_arrivals :
    iter 155 557527101202 = 1 ∧ iter 193 5017743910817 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 557527101202 ↔ P 5017743910817 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 192, value 2. -/
theorem cell18_meet : iter 192 557527101202 = iter 192 5017743910817 := by
  decide +kernel
/-- Cell 28 at j = 1846: u = 409824419 + 1846*452984832 = 836619824291, B = 481893018791698, arrivals 206/206. -/
theorem cell28_arrivals :
    iter 206 481893018791698 = 1 ∧ iter 206 4337037169125281 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 481893018791698 ↔ P 4337037169125281 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 183, value 344. -/
theorem cell28_meet : iter 183 481893018791698 = iter 183 4337037169125281 := by
  decide +kernel
/-- The 8 opposite-parity cells at j = 1846: [0, 4, 5, 9, 10, 11, 12, 13]. -/
theorem never_meet_cells (k : Nat) :
    iter k 2126674 ≠ iter k 19140065 ∧
    iter k 34036498 ≠ iter k 306328481 ∧
    iter k 68052754 ≠ iter k 612474785 ∧
    iter k 1089203986 ≠ iter k 9802835873 ∧
    iter k 2177724178 ≠ iter k 19599517601 ∧
    iter k 4355944210 ≠ iter k 39203497889 ∧
    iter k 8714743570 ≠ iter k 78432692129 ∧
    iter k 17422905106 ≠ iter k 156806145953 :=
  ⟨cell0_never_meet k, cell4_never_meet k, cell5_never_meet k, cell9_never_meet k, cell10_never_meet k, cell11_never_meet k, cell12_never_meet k, cell13_never_meet k⟩

end GuardedOutstandingJ1846
