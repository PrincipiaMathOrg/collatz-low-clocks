set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1348.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1348, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1348 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1348.  For the 4 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1348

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










/-- Cell 0 at j = 1348: u = 0 + 1348*2 = 2696, B = 1552978, arrivals 119/249. -/
theorem cell0_arrivals :
    iter 119 1552978 = 1 ∧ iter 249 13976801 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1552978 ↔ P 13976801 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 248, value 2. -/
theorem cell0_meet : iter 248 1552978 = iter 248 13976801 := by
  decide +kernel
/-- Cell 1 at j = 1348: u = 1 + 1348*4 = 5393, B = 3106450, arrivals 174/120. -/
theorem cell1_arrivals :
    iter 174 3106450 = 1 ∧ iter 120 27958049 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3106450 ↔ P 27958049 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 173, value 2. -/
theorem cell1_meet : iter 173 3106450 = iter 173 27958049 := by
  decide +kernel
/-- Cell 2 at j = 1348: u = 7 + 1348*8 = 10791, B = 6215698, arrivals 105/105. -/
theorem cell2_arrivals :
    iter 105 6215698 = 1 ∧ iter 105 55941281 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6215698 ↔ P 55941281 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 57, value 79922. -/
theorem cell2_meet : iter 57 6215698 = iter 57 55941281 := by
  decide +kernel
/-- Cell 3 at j = 1348: u = 11 + 1348*16 = 21579, B = 12429586, arrivals 138/138. -/
theorem cell3_arrivals :
    iter 138 12429586 = 1 ∧ iter 138 111866273 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12429586 ↔ P 111866273 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 86, value 345989. -/
theorem cell3_meet : iter 86 12429586 = iter 86 111866273 := by
  decide +kernel
/-- Cell 4 at j = 1348: u = 19 + 1348*32 = 43155, B = 24857362, arrivals 169/123. -/
theorem cell4_arrivals :
    iter 169 24857362 = 1 ∧ iter 123 223716257 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 24857362 ↔ P 223716257 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 168, value 2. -/
theorem cell4_meet : iter 168 24857362 = iter 168 223716257 := by
  decide +kernel
/-- Cell 5 at j = 1348: u = 3 + 1348*64 = 86275, B = 49694482, arrivals 143/94. -/
theorem cell5_arrivals :
    iter 143 49694482 = 1 ∧ iter 94 447250337 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 49694482 ↔ P 447250337 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 49694482 ≠ iter k 447250337 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 1348: u = 99 + 1348*128 = 172643, B = 99442450, arrivals 87/87. -/
theorem cell6_arrivals :
    iter 87 99442450 = 1 ∧ iter 87 894982049 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 99442450 ↔ P 894982049 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 24, value 3149975. -/
theorem cell6_meet : iter 24 99442450 = iter 24 894982049 := by
  decide +kernel
/-- Cell 7 at j = 1348: u = 35 + 1348*256 = 345123, B = 198790930, arrivals 199/199. -/
theorem cell7_arrivals :
    iter 199 198790930 = 1 ∧ iter 199 1789118369 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 198790930 ↔ P 1789118369 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 19901540. -/
theorem cell7_meet : iter 16 198790930 = iter 16 1789118369 := by
  decide +kernel
/-- Cell 8 at j = 1348: u = 419 + 1348*512 = 690595, B = 397782802, arrivals 257/173. -/
theorem cell8_arrivals :
    iter 257 397782802 = 1 ∧ iter 173 3580045217 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 397782802 ↔ P 3580045217 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 256, value 2. -/
theorem cell8_meet : iter 256 397782802 = iter 256 3580045217 := by
  decide +kernel
/-- Cell 9 at j = 1348: u = 675 + 1348*1024 = 1381027, B = 795471634, arrivals 144/144. -/
theorem cell9_arrivals :
    iter 144 795471634 = 1 ∧ iter 144 7159244705 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 795471634 ↔ P 7159244705 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 67, value 269687. -/
theorem cell9_meet : iter 67 795471634 = iter 67 7159244705 := by
  decide +kernel
/-- Cell 10 at j = 1348: u = 163 + 1348*2048 = 2760867, B = 1590259474, arrivals 129/365. -/
theorem cell10_arrivals :
    iter 129 1590259474 = 1 ∧ iter 365 14312335265 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1590259474 ↔ P 14312335265 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 364, value 2. -/
theorem cell10_meet : iter 364 1590259474 = iter 364 14312335265 := by
  decide +kernel
/-- Cell 11 at j = 1348: u = 1187 + 1348*4096 = 5522595, B = 3181014802, arrivals 130/130. -/
theorem cell11_arrivals :
    iter 130 3181014802 = 1 ∧ iter 130 28629133217 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3181014802 ↔ P 28629133217 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 26, value 75572210. -/
theorem cell11_meet : iter 26 3181014802 = iter 26 28629133217 := by
  decide +kernel
/-- Cell 12 at j = 1348: u = 7331 + 1348*8192 = 11050147, B = 6364884754, arrivals 115/115. -/
theorem cell12_arrivals :
    iter 115 6364884754 = 1 ∧ iter 115 57283962785 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6364884754 ↔ P 57283962785 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 67, value 79922. -/
theorem cell12_meet : iter 67 6364884754 = iter 67 57283962785 := by
  decide +kernel
/-- Cell 13 at j = 1348: u = 3235 + 1348*16384 = 22088867, B = 12723187474, arrivals 159/205. -/
theorem cell13_arrivals :
    iter 159 12723187474 = 1 ∧ iter 205 114508687265 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12723187474 ↔ P 114508687265 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 204, value 2. -/
theorem cell13_meet : iter 204 12723187474 = iter 204 114508687265 := by
  decide +kernel
/-- Cell 14 at j = 1348: u = 11427 + 1348*32768 = 44182691, B = 25449230098, arrivals 179/263. -/
theorem cell14_arrivals :
    iter 179 25449230098 = 1 ∧ iter 263 229043070881 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 25449230098 ↔ P 229043070881 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 262, value 2. -/
theorem cell14_meet : iter 262 25449230098 = iter 262 229043070881 := by
  decide +kernel
/-- Cell 16 at j = 1348: u = 27811 + 1348*131072 = 176712867, B = 101786611474, arrivals 265/265. -/
theorem cell16_arrivals :
    iter 265 101786611474 = 1 ∧ iter 265 916079503265 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 101786611474 ↔ P 916079503265 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 38, value 430382558. -/
theorem cell16_meet : iter 38 101786611474 = iter 38 916079503265 := by
  decide +kernel
/-- Cell 17 at j = 1348: u = 224419 + 1348*262144 = 353594531, B = 203670449938, arrivals 209/182. -/
theorem cell17_arrivals :
    iter 209 203670449938 = 1 ∧ iter 182 1833034049441 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 203670449938 ↔ P 1833034049441 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 203670449938 ≠ iter k 1833034049441 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 1348: u = 93347 + 1348*524288 = 706833571, B = 407136136978, arrivals 164/237. -/
theorem cell18_arrivals :
    iter 164 407136136978 = 1 ∧ iter 237 3664225232801 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 407136136978 ↔ P 3664225232801 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 407136136978 ≠ iter k 3664225232801 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 1348: u = 409824419 + 1348*452984832 = 611033377955, B = 351955225702162, arrivals 188/207. -/
theorem cell28_arrivals :
    iter 188 351955225702162 = 1 ∧ iter 207 3167597031319457 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 351955225702162 ↔ P 3167597031319457 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 351955225702162 ≠ iter k 3167597031319457 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 4 opposite-parity cells at j = 1348: [5, 17, 18, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 49694482 ≠ iter k 447250337 ∧
    iter k 203670449938 ≠ iter k 1833034049441 ∧
    iter k 407136136978 ≠ iter k 3664225232801 ∧
    iter k 351955225702162 ≠ iter k 3167597031319457 :=
  ⟨cell5_never_meet k, cell17_never_meet k, cell18_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ1348
