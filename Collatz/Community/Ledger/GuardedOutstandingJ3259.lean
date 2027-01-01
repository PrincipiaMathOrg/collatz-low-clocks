set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3259.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3259, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3259 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3259.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3259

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










/-- Cell 0 at j = 3259: u = 0 + 3259*2 = 6518, B = 3754450, arrivals 87/106. -/
theorem cell0_arrivals :
    iter 87 3754450 = 1 ∧ iter 106 33790049 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3754450 ↔ P 33790049 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 3754450 ≠ iter k 33790049 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 3259: u = 1 + 3259*4 = 13037, B = 7509394, arrivals 58/91. -/
theorem cell1_arrivals :
    iter 58 7509394 = 1 ∧ iter 91 67584545 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7509394 ↔ P 67584545 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 7509394 ≠ iter k 67584545 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 3259: u = 7 + 3259*8 = 26079, B = 15021586, arrivals 108/92. -/
theorem cell2_arrivals :
    iter 108 15021586 = 1 ∧ iter 92 135194273 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15021586 ↔ P 135194273 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 107, value 2. -/
theorem cell2_meet : iter 107 15021586 = iter 107 135194273 := by
  decide +kernel
/-- Cell 3 at j = 3259: u = 11 + 3259*16 = 52155, B = 30041362, arrivals 109/79. -/
theorem cell3_arrivals :
    iter 109 30041362 = 1 ∧ iter 79 270372257 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 30041362 ↔ P 270372257 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 108, value 2. -/
theorem cell3_meet : iter 108 30041362 = iter 108 270372257 := by
  decide +kernel
/-- Cell 4 at j = 3259: u = 19 + 3259*32 = 104307, B = 60080914, arrivals 110/194. -/
theorem cell4_arrivals :
    iter 110 60080914 = 1 ∧ iter 194 540728225 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 60080914 ↔ P 540728225 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 193, value 2. -/
theorem cell4_meet : iter 193 60080914 = iter 193 540728225 := by
  decide +kernel
/-- Cell 5 at j = 3259: u = 3 + 3259*64 = 208579, B = 120141586, arrivals 184/192. -/
theorem cell5_arrivals :
    iter 184 120141586 = 1 ∧ iter 192 1081274273 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 120141586 ↔ P 1081274273 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 191, value 2. -/
theorem cell5_meet : iter 191 120141586 = iter 191 1081274273 := by
  decide +kernel
/-- Cell 6 at j = 3259: u = 99 + 3259*128 = 417251, B = 240336658, arrivals 204/204. -/
theorem cell6_arrivals :
    iter 204 240336658 = 1 ∧ iter 204 2163029921 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 240336658 ↔ P 2163029921 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 87, value 371666. -/
theorem cell6_meet : iter 87 240336658 = iter 87 2163029921 := by
  decide +kernel
/-- Cell 7 at j = 3259: u = 35 + 3259*256 = 834339, B = 480579346, arrivals 194/113. -/
theorem cell7_arrivals :
    iter 194 480579346 = 1 ∧ iter 113 4325214113 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 480579346 ↔ P 4325214113 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 480579346 ≠ iter k 4325214113 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 3259: u = 419 + 3259*512 = 1669027, B = 961359634, arrivals 98/114. -/
theorem cell8_arrivals :
    iter 98 961359634 = 1 ∧ iter 114 8652236705 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 961359634 ↔ P 8652236705 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 113, value 2. -/
theorem cell8_meet : iter 113 961359634 = iter 113 8652236705 := by
  decide +kernel
/-- Cell 9 at j = 3259: u = 675 + 3259*1024 = 3337891, B = 1922625298, arrivals 85/99. -/
theorem cell9_arrivals :
    iter 85 1922625298 = 1 ∧ iter 99 17303627681 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1922625298 ↔ P 17303627681 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 98, value 2. -/
theorem cell9_meet : iter 98 1922625298 = iter 98 17303627681 := by
  decide +kernel
/-- Cell 10 at j = 3259: u = 163 + 3259*2048 = 6674595, B = 3844566802, arrivals 189/189. -/
theorem cell10_arrivals :
    iter 189 3844566802 = 1 ∧ iter 189 34601101217 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3844566802 ↔ P 34601101217 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 43, value 507998. -/
theorem cell10_meet : iter 43 3844566802 = iter 43 34601101217 := by
  decide +kernel
/-- Cell 11 at j = 3259: u = 1187 + 3259*4096 = 13350051, B = 7689629458, arrivals 101/101. -/
theorem cell11_arrivals :
    iter 101 7689629458 = 1 ∧ iter 101 69206665121 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7689629458 ↔ P 69206665121 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 79, value 1910. -/
theorem cell11_meet : iter 79 7689629458 = iter 79 69206665121 := by
  decide +kernel
/-- Cell 12 at j = 3259: u = 7331 + 3259*8192 = 26705059, B = 15382114066, arrivals 202/137. -/
theorem cell12_arrivals :
    iter 202 15382114066 = 1 ∧ iter 137 138439026593 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15382114066 ↔ P 138439026593 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 15382114066 ≠ iter k 138439026593 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 3259: u = 3235 + 3259*16384 = 53398691, B = 30757646098, arrivals 173/135. -/
theorem cell13_arrivals :
    iter 173 30757646098 = 1 ∧ iter 135 276818814881 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 30757646098 ↔ P 276818814881 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 172, value 2. -/
theorem cell13_meet : iter 172 30757646098 = iter 172 276818814881 := by
  decide +kernel
/-- Cell 14 at j = 3259: u = 11427 + 3259*32768 = 106802339, B = 61518147346, arrivals 193/277. -/
theorem cell14_arrivals :
    iter 193 61518147346 = 1 ∧ iter 277 553663326113 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 61518147346 ↔ P 553663326113 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 276, value 2. -/
theorem cell14_meet : iter 276 61518147346 = iter 276 553663326113 := by
  decide +kernel
/-- Cell 16 at j = 3259: u = 27811 + 3259*131072 = 427191459, B = 246062280466, arrivals 195/195. -/
theorem cell16_arrivals :
    iter 195 246062280466 = 1 ∧ iter 195 2214560524193 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 246062280466 ↔ P 2214560524193 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 28, value 487147214. -/
theorem cell16_meet : iter 28 246062280466 = iter 28 2214560524193 := by
  decide +kernel
/-- Cell 17 at j = 3259: u = 224419 + 3259*262144 = 854551715, B = 492221787922, arrivals 253/234. -/
theorem cell17_arrivals :
    iter 253 492221787922 = 1 ∧ iter 234 4429996091297 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 492221787922 ↔ P 4429996091297 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 492221787922 ≠ iter k 4429996091297 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 3259: u = 93347 + 3259*524288 = 1708747939, B = 984238812946, arrivals 124/281. -/
theorem cell18_arrivals :
    iter 124 984238812946 = 1 ∧ iter 281 8858149316513 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 984238812946 ↔ P 8858149316513 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 984238812946 ≠ iter k 8858149316513 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 3259: u = 409824419 + 3259*452984832 = 1476687391907, B = 850571937738514, arrivals 148/175. -/
theorem cell28_arrivals :
    iter 148 850571937738514 = 1 ∧ iter 175 7655147439646625 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 850571937738514 ↔ P 7655147439646625 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 850571937738514 ≠ iter k 7655147439646625 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 7 opposite-parity cells at j = 3259: [0, 1, 7, 12, 17, 18, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 3754450 ≠ iter k 33790049 ∧
    iter k 7509394 ≠ iter k 67584545 ∧
    iter k 480579346 ≠ iter k 4325214113 ∧
    iter k 15382114066 ≠ iter k 138439026593 ∧
    iter k 492221787922 ≠ iter k 4429996091297 ∧
    iter k 984238812946 ≠ iter k 8858149316513 ∧
    iter k 850571937738514 ≠ iter k 7655147439646625 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell7_never_meet k, cell12_never_meet k, cell17_never_meet k, cell18_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ3259
