set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1026.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1026, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1026 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1026.  For the 9 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1026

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










/-- Cell 0 at j = 1026: u = 0 + 1026*2 = 2052, B = 1182034, arrivals 60/82. -/
theorem cell0_arrivals :
    iter 60 1182034 = 1 ∧ iter 82 10638305 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1182034 ↔ P 10638305 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 81, value 2. -/
theorem cell0_meet : iter 81 1182034 = iter 81 10638305 := by
  decide +kernel
/-- Cell 1 at j = 1026: u = 1 + 1026*4 = 4105, B = 2364562, arrivals 69/172. -/
theorem cell1_arrivals :
    iter 69 2364562 = 1 ∧ iter 172 21281057 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2364562 ↔ P 21281057 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 2364562 ≠ iter k 21281057 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 1026: u = 7 + 1026*8 = 8215, B = 4731922, arrivals 108/62. -/
theorem cell2_arrivals :
    iter 108 4731922 = 1 ∧ iter 62 42587297 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4731922 ↔ P 42587297 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 107, value 2. -/
theorem cell2_meet : iter 107 4731922 = iter 107 42587297 := by
  decide +kernel
/-- Cell 3 at j = 1026: u = 11 + 1026*16 = 16427, B = 9462034, arrivals 101/147. -/
theorem cell3_arrivals :
    iter 101 9462034 = 1 ∧ iter 147 85158305 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9462034 ↔ P 85158305 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 146, value 2. -/
theorem cell3_meet : iter 146 9462034 = iter 146 85158305 := by
  decide +kernel
/-- Cell 4 at j = 1026: u = 19 + 1026*32 = 32851, B = 18922258, arrivals 118/148. -/
theorem cell4_arrivals :
    iter 118 18922258 = 1 ∧ iter 148 170300321 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18922258 ↔ P 170300321 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 147, value 2. -/
theorem cell4_meet : iter 147 18922258 = iter 147 170300321 := by
  decide +kernel
/-- Cell 5 at j = 1026: u = 3 + 1026*64 = 65667, B = 37824274, arrivals 195/195. -/
theorem cell5_arrivals :
    iter 195 37824274 = 1 ∧ iter 195 340418465 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 37824274 ↔ P 340418465 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 29, value 1010927. -/
theorem cell5_meet : iter 29 37824274 = iter 29 340418465 := by
  decide +kernel
/-- Cell 6 at j = 1026: u = 99 + 1026*128 = 131427, B = 75702034, arrivals 261/188. -/
theorem cell6_arrivals :
    iter 261 75702034 = 1 ∧ iter 188 681318305 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 75702034 ↔ P 681318305 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 75702034 ≠ iter k 681318305 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 1026: u = 35 + 1026*256 = 262691, B = 151310098, arrivals 170/159. -/
theorem cell7_arrivals :
    iter 170 151310098 = 1 ∧ iter 159 1361790881 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 151310098 ↔ P 1361790881 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 151310098 ≠ iter k 1361790881 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 1026: u = 419 + 1026*512 = 525731, B = 302821138, arrivals 106/95. -/
theorem cell8_arrivals :
    iter 106 302821138 = 1 ∧ iter 95 2725390241 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 302821138 ↔ P 2725390241 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 302821138 ≠ iter k 2725390241 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 1026: u = 675 + 1026*1024 = 1051299, B = 605548306, arrivals 134/123. -/
theorem cell9_arrivals :
    iter 134 605548306 = 1 ∧ iter 123 5449934753 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 605548306 ↔ P 5449934753 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 605548306 ≠ iter k 5449934753 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 1026: u = 163 + 1026*2048 = 2101411, B = 1210412818, arrivals 97/97. -/
theorem cell10_arrivals :
    iter 97 1210412818 = 1 ∧ iter 97 10893715361 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1210412818 ↔ P 10893715361 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 52, value 75908. -/
theorem cell10_meet : iter 52 1210412818 = iter 52 10893715361 := by
  decide +kernel
/-- Cell 11 at j = 1026: u = 1187 + 1026*4096 = 4203683, B = 2421321490, arrivals 93/201. -/
theorem cell11_arrivals :
    iter 93 2421321490 = 1 ∧ iter 201 21791893409 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2421321490 ↔ P 21791893409 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 200, value 2. -/
theorem cell11_meet : iter 200 2421321490 = iter 200 21791893409 := by
  decide +kernel
/-- Cell 12 at j = 1026: u = 7331 + 1026*8192 = 8412323, B = 4845498130, arrivals 110/183. -/
theorem cell12_arrivals :
    iter 110 4845498130 = 1 ∧ iter 183 43609483169 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4845498130 ↔ P 43609483169 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 4845498130 ≠ iter k 43609483169 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 1026: u = 3235 + 1026*16384 = 16813219, B = 9684414226, arrivals 157/195. -/
theorem cell13_arrivals :
    iter 157 9684414226 = 1 ∧ iter 195 87159728033 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9684414226 ↔ P 87159728033 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 194, value 2. -/
theorem cell13_meet : iter 194 9684414226 = iter 194 87159728033 := by
  decide +kernel
/-- Cell 14 at j = 1026: u = 11427 + 1026*32768 = 33631395, B = 19371683602, arrivals 269/196. -/
theorem cell14_arrivals :
    iter 269 19371683602 = 1 ∧ iter 196 174345152417 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19371683602 ↔ P 174345152417 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 19371683602 ≠ iter k 174345152417 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 1026: u = 27811 + 1026*131072 = 134507683, B = 77476425490, arrivals 179/179. -/
theorem cell16_arrivals :
    iter 179 77476425490 = 1 ∧ iter 179 697287829409 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 77476425490 ↔ P 697287829409 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 30, value 115039244. -/
theorem cell16_meet : iter 30 77476425490 = iter 30 697287829409 := by
  decide +kernel
/-- Cell 17 at j = 1026: u = 224419 + 1026*262144 = 269184163, B = 155050077970, arrivals 99/180. -/
theorem cell17_arrivals :
    iter 99 155050077970 = 1 ∧ iter 180 1395450701729 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 155050077970 ↔ P 1395450701729 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 155050077970 ≠ iter k 1395450701729 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 1026: u = 93347 + 1026*524288 = 538012835, B = 309895393042, arrivals 116/227. -/
theorem cell18_arrivals :
    iter 116 309895393042 = 1 ∧ iter 227 2789058537377 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 309895393042 ↔ P 2789058537377 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 309895393042 ≠ iter k 2789058537377 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 1026: u = 409824419 + 1026*452984832 = 465172262051, B = 267939222941458, arrivals 205/205. -/
theorem cell28_arrivals :
    iter 205 267939222941458 = 1 ∧ iter 205 2411453006473121 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 267939222941458 ↔ P 2411453006473121 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 45, value 26552876960. -/
theorem cell28_meet : iter 45 267939222941458 = iter 45 2411453006473121 := by
  decide +kernel
/-- The 9 opposite-parity cells at j = 1026: [1, 6, 7, 8, 9, 12, 14, 17, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 2364562 ≠ iter k 21281057 ∧
    iter k 75702034 ≠ iter k 681318305 ∧
    iter k 151310098 ≠ iter k 1361790881 ∧
    iter k 302821138 ≠ iter k 2725390241 ∧
    iter k 605548306 ≠ iter k 5449934753 ∧
    iter k 4845498130 ≠ iter k 43609483169 ∧
    iter k 19371683602 ≠ iter k 174345152417 ∧
    iter k 155050077970 ≠ iter k 1395450701729 ∧
    iter k 309895393042 ≠ iter k 2789058537377 :=
  ⟨cell1_never_meet k, cell6_never_meet k, cell7_never_meet k, cell8_never_meet k, cell9_never_meet k, cell12_never_meet k, cell14_never_meet k, cell17_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ1026
