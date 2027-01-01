set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2259.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2259, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2259 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2259.  For the 1 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2259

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










/-- Cell 0 at j = 2259: u = 0 + 2259*2 = 4518, B = 2602450, arrivals 88/104. -/
theorem cell0_arrivals :
    iter 88 2602450 = 1 ∧ iter 104 23422049 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2602450 ↔ P 23422049 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 103, value 2. -/
theorem cell0_meet : iter 103 2602450 = iter 103 23422049 := by
  decide +kernel
/-- Cell 1 at j = 2259: u = 1 + 2259*4 = 9037, B = 5205394, arrivals 89/89. -/
theorem cell1_arrivals :
    iter 89 5205394 = 1 ∧ iter 89 46848545 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5205394 ↔ P 46848545 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 36, value 792362. -/
theorem cell1_meet : iter 36 5205394 = iter 36 46848545 := by
  decide +kernel
/-- Cell 2 at j = 2259: u = 7 + 2259*8 = 18079, B = 10413586, arrivals 90/90. -/
theorem cell2_arrivals :
    iter 90 10413586 = 1 ∧ iter 90 93722273 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10413586 ↔ P 93722273 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 73, value 497. -/
theorem cell2_meet : iter 73 10413586 = iter 73 93722273 := by
  decide +kernel
/-- Cell 3 at j = 2259: u = 11 + 2259*16 = 36155, B = 20825362, arrivals 145/221. -/
theorem cell3_arrivals :
    iter 145 20825362 = 1 ∧ iter 221 187428257 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 20825362 ↔ P 187428257 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 220, value 2. -/
theorem cell3_meet : iter 220 20825362 = iter 220 187428257 := by
  decide +kernel
/-- Cell 4 at j = 2259: u = 19 + 2259*32 = 72307, B = 41648914, arrivals 154/154. -/
theorem cell4_arrivals :
    iter 154 41648914 = 1 ∧ iter 154 374840225 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 41648914 ↔ P 374840225 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 47, value 250742. -/
theorem cell4_meet : iter 47 41648914 = iter 47 374840225 := by
  decide +kernel
/-- Cell 5 at j = 2259: u = 3 + 2259*64 = 144579, B = 83277586, arrivals 155/177. -/
theorem cell5_arrivals :
    iter 155 83277586 = 1 ∧ iter 177 749498273 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 83277586 ↔ P 749498273 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 176, value 2. -/
theorem cell5_meet : iter 176 83277586 = iter 176 749498273 := by
  decide +kernel
/-- Cell 6 at j = 2259: u = 99 + 2259*128 = 289251, B = 166608658, arrivals 167/167. -/
theorem cell6_arrivals :
    iter 167 166608658 = 1 ∧ iter 167 1499477921 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 166608658 ↔ P 1499477921 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 36, value 2817875. -/
theorem cell6_meet : iter 36 166608658 = iter 36 1499477921 := by
  decide +kernel
/-- Cell 7 at j = 2259: u = 35 + 2259*256 = 578339, B = 333123346, arrivals 179/179. -/
theorem cell7_arrivals :
    iter 179 333123346 = 1 ∧ iter 179 2998110113 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 333123346 ↔ P 2998110113 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 19, value 112556081. -/
theorem cell7_meet : iter 19 333123346 = iter 19 2998110113 := by
  decide +kernel
/-- Cell 8 at j = 2259: u = 419 + 2259*512 = 1157027, B = 666447634, arrivals 96/234. -/
theorem cell8_arrivals :
    iter 96 666447634 = 1 ∧ iter 234 5998028705 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 666447634 ↔ P 5998028705 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 233, value 2. -/
theorem cell8_meet : iter 233 666447634 = iter 233 5998028705 := by
  decide +kernel
/-- Cell 9 at j = 2259: u = 675 + 2259*1024 = 2313891, B = 1332801298, arrivals 97/159. -/
theorem cell9_arrivals :
    iter 97 1332801298 = 1 ∧ iter 159 11995211681 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1332801298 ↔ P 11995211681 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 158, value 2. -/
theorem cell9_meet : iter 158 1332801298 = iter 158 11995211681 := by
  decide +kernel
/-- Cell 10 at j = 2259: u = 163 + 2259*2048 = 4626595, B = 2664918802, arrivals 114/114. -/
theorem cell10_arrivals :
    iter 114 2664918802 = 1 ∧ iter 114 23984269217 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2664918802 ↔ P 23984269217 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 54, value 3384227. -/
theorem cell10_meet : iter 54 2664918802 = iter 54 23984269217 := by
  decide +kernel
/-- Cell 11 at j = 2259: u = 1187 + 2259*4096 = 9254051, B = 5330333458, arrivals 96/172. -/
theorem cell11_arrivals :
    iter 96 5330333458 = 1 ∧ iter 172 47973001121 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5330333458 ↔ P 47973001121 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 171, value 2. -/
theorem cell11_meet : iter 171 5330333458 = iter 171 47973001121 := by
  decide +kernel
/-- Cell 12 at j = 2259: u = 7331 + 2259*8192 = 18513059, B = 10663522066, arrivals 154/116. -/
theorem cell12_arrivals :
    iter 154 10663522066 = 1 ∧ iter 116 95971698593 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10663522066 ↔ P 95971698593 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 153, value 2. -/
theorem cell12_meet : iter 153 10663522066 = iter 153 95971698593 := by
  decide +kernel
/-- Cell 13 at j = 2259: u = 3235 + 2259*16384 = 37014691, B = 21320462098, arrivals 101/201. -/
theorem cell13_arrivals :
    iter 101 21320462098 = 1 ∧ iter 201 191884158881 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 21320462098 ↔ P 191884158881 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 200, value 2. -/
theorem cell13_meet : iter 200 21320462098 = iter 200 191884158881 := by
  decide +kernel
/-- Cell 14 at j = 2259: u = 11427 + 2259*32768 = 74034339, B = 42643779346, arrivals 164/202. -/
theorem cell14_arrivals :
    iter 164 42643779346 = 1 ∧ iter 202 383794014113 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 42643779346 ↔ P 383794014113 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 201, value 2. -/
theorem cell14_meet : iter 201 42643779346 = iter 201 383794014113 := by
  decide +kernel
/-- Cell 16 at j = 2259: u = 27811 + 2259*131072 = 296119459, B = 170564808466, arrivals 188/188. -/
theorem cell16_arrivals :
    iter 188 170564808466 = 1 ∧ iter 188 1535083276193 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 170564808466 ↔ P 1535083276193 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 30, value 759778724. -/
theorem cell16_meet : iter 30 170564808466 = iter 30 1535083276193 := by
  decide +kernel
/-- Cell 17 at j = 2259: u = 224419 + 2259*262144 = 592407715, B = 341226843922, arrivals 167/205. -/
theorem cell17_arrivals :
    iter 167 341226843922 = 1 ∧ iter 205 3071041595297 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 341226843922 ↔ P 3071041595297 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 204, value 2. -/
theorem cell17_meet : iter 204 341226843922 = iter 204 3071041595297 := by
  decide +kernel
/-- Cell 18 at j = 2259: u = 93347 + 2259*524288 = 1184459939, B = 682248924946, arrivals 106/309. -/
theorem cell18_arrivals :
    iter 106 682248924946 = 1 ∧ iter 309 6140240324513 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 682248924946 ↔ P 6140240324513 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 682248924946 ≠ iter k 6140240324513 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 2259: u = 409824419 + 2259*452984832 = 1023702559907, B = 589652674506514, arrivals 173/257. -/
theorem cell28_arrivals :
    iter 173 589652674506514 = 1 ∧ iter 257 5306874070558625 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 589652674506514 ↔ P 5306874070558625 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 256, value 2. -/
theorem cell28_meet : iter 256 589652674506514 = iter 256 5306874070558625 := by
  decide +kernel
/-- The 1 opposite-parity cells at j = 2259: [18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 682248924946 ≠ iter k 6140240324513 :=
  cell18_never_meet k

end GuardedOutstandingJ2259
