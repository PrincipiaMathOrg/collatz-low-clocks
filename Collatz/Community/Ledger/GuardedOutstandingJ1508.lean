set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1508.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1508, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1508 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1508.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1508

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










/-- Cell 0 at j = 1508: u = 0 + 1508*2 = 3016, B = 1737298, arrivals 143/189. -/
theorem cell0_arrivals :
    iter 143 1737298 = 1 ∧ iter 189 15635681 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1737298 ↔ P 15635681 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 188, value 2. -/
theorem cell0_meet : iter 188 1737298 = iter 188 15635681 := by
  decide +kernel
/-- Cell 1 at j = 1508: u = 1 + 1508*4 = 6033, B = 3475090, arrivals 36/87. -/
theorem cell1_arrivals :
    iter 36 3475090 = 1 ∧ iter 87 31275809 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3475090 ↔ P 31275809 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 3475090 ≠ iter k 31275809 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 1508: u = 7 + 1508*8 = 12071, B = 6952978, arrivals 99/107. -/
theorem cell2_arrivals :
    iter 99 6952978 = 1 ∧ iter 107 62576801 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6952978 ↔ P 62576801 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 106, value 2. -/
theorem cell2_meet : iter 106 6952978 = iter 106 62576801 := by
  decide +kernel
/-- Cell 3 at j = 1508: u = 11 + 1508*16 = 24139, B = 13904146, arrivals 146/135. -/
theorem cell3_arrivals :
    iter 146 13904146 = 1 ∧ iter 135 125137313 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13904146 ↔ P 125137313 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 13904146 ≠ iter k 125137313 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 1508: u = 19 + 1508*32 = 48275, B = 27806482, arrivals 109/109. -/
theorem cell4_arrivals :
    iter 109 27806482 = 1 ∧ iter 109 250258337 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 27806482 ↔ P 250258337 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 19, value 1043921. -/
theorem cell4_meet : iter 19 27806482 = iter 19 250258337 := by
  decide +kernel
/-- Cell 5 at j = 1508: u = 3 + 1508*64 = 96515, B = 55592722, arrivals 148/148. -/
theorem cell5_arrivals :
    iter 148 55592722 = 1 ∧ iter 148 500334497 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 55592722 ↔ P 500334497 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 29, value 4457468. -/
theorem cell5_meet : iter 29 55592722 = iter 29 500334497 := by
  decide +kernel
/-- Cell 6 at j = 1508: u = 99 + 1508*128 = 193123, B = 111238930, arrivals 111/111. -/
theorem cell6_arrivals :
    iter 111 111238930 = 1 ∧ iter 111 1001150369 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 111238930 ↔ P 1001150369 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 93, value 101. -/
theorem cell6_meet : iter 93 111238930 = iter 93 1001150369 := by
  decide +kernel
/-- Cell 7 at j = 1508: u = 35 + 1508*256 = 386083, B = 222383890, arrivals 139/139. -/
theorem cell7_arrivals :
    iter 139 222383890 = 1 ∧ iter 139 2001455009 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 222383890 ↔ P 2001455009 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 22263500. -/
theorem cell7_meet : iter 16 222383890 = iter 16 2001455009 := by
  decide +kernel
/-- Cell 8 at j = 1508: u = 419 + 1508*512 = 772515, B = 444968722, arrivals 170/170. -/
theorem cell8_arrivals :
    iter 170 444968722 = 1 ∧ iter 170 4004718497 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 444968722 ↔ P 4004718497 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 30, value 1982108. -/
theorem cell8_meet : iter 30 444968722 = iter 30 4004718497 := by
  decide +kernel
/-- Cell 9 at j = 1508: u = 675 + 1508*1024 = 1544867, B = 889843474, arrivals 133/217. -/
theorem cell9_arrivals :
    iter 133 889843474 = 1 ∧ iter 217 8008591265 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 889843474 ↔ P 8008591265 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 216, value 2. -/
theorem cell9_meet : iter 216 889843474 = iter 216 8008591265 := by
  decide +kernel
/-- Cell 10 at j = 1508: u = 163 + 1508*2048 = 3088547, B = 1779003154, arrivals 172/161. -/
theorem cell10_arrivals :
    iter 172 1779003154 = 1 ∧ iter 161 16011028385 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1779003154 ↔ P 16011028385 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 1779003154 ≠ iter k 16011028385 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 1508: u = 1187 + 1508*4096 = 6177955, B = 3558502162, arrivals 162/146. -/
theorem cell11_arrivals :
    iter 162 3558502162 = 1 ∧ iter 146 32026519457 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3558502162 ↔ P 32026519457 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 161, value 2. -/
theorem cell11_meet : iter 161 3558502162 = iter 161 32026519457 := by
  decide +kernel
/-- Cell 12 at j = 1508: u = 7331 + 1508*8192 = 12360867, B = 7119859474, arrivals 117/193. -/
theorem cell12_arrivals :
    iter 117 7119859474 = 1 ∧ iter 193 64078735265 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7119859474 ↔ P 64078735265 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 192, value 2. -/
theorem cell12_meet : iter 192 7119859474 = iter 192 64078735265 := by
  decide +kernel
/-- Cell 13 at j = 1508: u = 3235 + 1508*16384 = 24710307, B = 14233136914, arrivals 164/278. -/
theorem cell13_arrivals :
    iter 164 14233136914 = 1 ∧ iter 278 128098232225 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14233136914 ↔ P 128098232225 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 277, value 2. -/
theorem cell13_meet : iter 277 14233136914 = iter 277 128098232225 := by
  decide +kernel
/-- Cell 14 at j = 1508: u = 11427 + 1508*32768 = 49425571, B = 28469128978, arrivals 165/176. -/
theorem cell14_arrivals :
    iter 165 28469128978 = 1 ∧ iter 176 256222160801 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 28469128978 ↔ P 256222160801 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 28469128978 ≠ iter k 256222160801 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 1508: u = 27811 + 1508*131072 = 197684387, B = 113866206994, arrivals 151/167. -/
theorem cell16_arrivals :
    iter 151 113866206994 = 1 ∧ iter 167 1024795862945 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 113866206994 ↔ P 1024795862945 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 166, value 2. -/
theorem cell16_meet : iter 166 113866206994 = iter 166 1024795862945 := by
  decide +kernel
/-- Cell 17 at j = 1508: u = 224419 + 1508*262144 = 395537571, B = 227829640978, arrivals 187/198. -/
theorem cell17_arrivals :
    iter 187 227829640978 = 1 ∧ iter 198 2050466768801 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 227829640978 ↔ P 2050466768801 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 227829640978 ≠ iter k 2050466768801 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 1508: u = 93347 + 1508*524288 = 790719651, B = 455454519058, arrivals 161/207. -/
theorem cell18_arrivals :
    iter 161 455454519058 = 1 ∧ iter 207 4099090671521 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 455454519058 ↔ P 4099090671521 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 206, value 2. -/
theorem cell18_meet : iter 206 455454519058 = iter 206 4099090671521 := by
  decide +kernel
/-- Cell 28 at j = 1508: u = 409824419 + 1508*452984832 = 683510951075, B = 393702307819282, arrivals 231/410. -/
theorem cell28_arrivals :
    iter 231 393702307819282 = 1 ∧ iter 410 3543320770373537 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 393702307819282 ↔ P 3543320770373537 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 393702307819282 ≠ iter k 3543320770373537 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 6 opposite-parity cells at j = 1508: [1, 3, 10, 14, 17, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 3475090 ≠ iter k 31275809 ∧
    iter k 13904146 ≠ iter k 125137313 ∧
    iter k 1779003154 ≠ iter k 16011028385 ∧
    iter k 28469128978 ≠ iter k 256222160801 ∧
    iter k 227829640978 ≠ iter k 2050466768801 ∧
    iter k 393702307819282 ≠ iter k 3543320770373537 :=
  ⟨cell1_never_meet k, cell3_never_meet k, cell10_never_meet k, cell14_never_meet k, cell17_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ1508
