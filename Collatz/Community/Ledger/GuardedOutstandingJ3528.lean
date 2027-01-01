set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3528.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3528, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3528 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3528.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3528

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










/-- Cell 0 at j = 3528: u = 0 + 3528*2 = 7056, B = 4064338, arrivals 176/92. -/
theorem cell0_arrivals :
    iter 176 4064338 = 1 ∧ iter 92 36579041 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4064338 ↔ P 36579041 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 175, value 2. -/
theorem cell0_meet : iter 175 4064338 = iter 175 36579041 := by
  decide +kernel
/-- Cell 1 at j = 3528: u = 1 + 3528*4 = 14113, B = 8129170, arrivals 61/150. -/
theorem cell1_arrivals :
    iter 61 8129170 = 1 ∧ iter 150 73162529 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8129170 ↔ P 73162529 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 8129170 ≠ iter k 73162529 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 3528: u = 7 + 3528*8 = 28231, B = 16261138, arrivals 62/94. -/
theorem cell2_arrivals :
    iter 62 16261138 = 1 ∧ iter 94 146350241 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16261138 ↔ P 146350241 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 93, value 2. -/
theorem cell2_meet : iter 93 16261138 = iter 93 146350241 := by
  decide +kernel
/-- Cell 3 at j = 3528: u = 11 + 3528*16 = 56459, B = 32520466, arrivals 163/98. -/
theorem cell3_arrivals :
    iter 163 32520466 = 1 ∧ iter 98 292684193 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 32520466 ↔ P 292684193 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 32520466 ≠ iter k 292684193 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 3528: u = 19 + 3528*32 = 112915, B = 65039122, arrivals 126/191. -/
theorem cell4_arrivals :
    iter 126 65039122 = 1 ∧ iter 191 585352097 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 65039122 ↔ P 585352097 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 65039122 ≠ iter k 585352097 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 3528: u = 3 + 3528*64 = 225795, B = 130058002, arrivals 154/238. -/
theorem cell5_arrivals :
    iter 154 130058002 = 1 ∧ iter 238 1170522017 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 130058002 ↔ P 1170522017 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 237, value 2. -/
theorem cell5_meet : iter 237 130058002 = iter 237 1170522017 := by
  decide +kernel
/-- Cell 6 at j = 3528: u = 99 + 3528*128 = 451683, B = 260169490, arrivals 155/155. -/
theorem cell6_arrivals :
    iter 155 260169490 = 1 ∧ iter 155 2341525409 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 260169490 ↔ P 2341525409 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 24, value 8241221. -/
theorem cell6_meet : iter 24 260169490 = iter 24 2341525409 := by
  decide +kernel
/-- Cell 7 at j = 3528: u = 35 + 3528*256 = 903203, B = 520245010, arrivals 129/129. -/
theorem cell7_arrivals :
    iter 129 520245010 = 1 ∧ iter 129 4682205089 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 520245010 ↔ P 4682205089 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 52083245. -/
theorem cell7_meet : iter 16 520245010 = iter 16 4682205089 := by
  decide +kernel
/-- Cell 8 at j = 3528: u = 419 + 3528*512 = 1806755, B = 1040690962, arrivals 195/195. -/
theorem cell8_arrivals :
    iter 195 1040690962 = 1 ∧ iter 195 9366218657 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1040690962 ↔ P 9366218657 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 18, value 78139955. -/
theorem cell8_meet : iter 18 1040690962 = iter 18 9366218657 := by
  decide +kernel
/-- Cell 9 at j = 3528: u = 675 + 3528*1024 = 3613347, B = 2081287954, arrivals 177/131. -/
theorem cell9_arrivals :
    iter 177 2081287954 = 1 ∧ iter 131 18731591585 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2081287954 ↔ P 18731591585 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 176, value 2. -/
theorem cell9_meet : iter 176 2081287954 = iter 176 18731591585 := by
  decide +kernel
/-- Cell 10 at j = 3528: u = 163 + 3528*2048 = 7225507, B = 4161892114, arrivals 132/186. -/
theorem cell10_arrivals :
    iter 132 4161892114 = 1 ∧ iter 186 37457029025 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4161892114 ↔ P 37457029025 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 185, value 2. -/
theorem cell10_meet : iter 185 4161892114 = iter 185 37457029025 := by
  decide +kernel
/-- Cell 11 at j = 3528: u = 1187 + 3528*4096 = 14451875, B = 8324280082, arrivals 71/244. -/
theorem cell11_arrivals :
    iter 71 8324280082 = 1 ∧ iter 244 74918520737 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8324280082 ↔ P 74918520737 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 8324280082 ≠ iter k 74918520737 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 3528: u = 7331 + 3528*8192 = 28908707, B = 16651415314, arrivals 169/207. -/
theorem cell12_arrivals :
    iter 169 16651415314 = 1 ∧ iter 207 149862737825 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16651415314 ↔ P 149862737825 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 206, value 2. -/
theorem cell12_meet : iter 206 16651415314 = iter 206 149862737825 := by
  decide +kernel
/-- Cell 13 at j = 3528: u = 3235 + 3528*16384 = 57805987, B = 33296248594, arrivals 143/208. -/
theorem cell13_arrivals :
    iter 143 33296248594 = 1 ∧ iter 208 299666237345 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 33296248594 ↔ P 299666237345 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 33296248594 ≠ iter k 299666237345 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 3528: u = 11427 + 3528*32768 = 115616931, B = 66595352338, arrivals 144/109. -/
theorem cell14_arrivals :
    iter 144 66595352338 = 1 ∧ iter 109 599358171041 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 66595352338 ↔ P 599358171041 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 66595352338 ≠ iter k 599358171041 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 3528: u = 27811 + 3528*131072 = 462449827, B = 266371100434, arrivals 111/249. -/
theorem cell16_arrivals :
    iter 111 266371100434 = 1 ∧ iter 249 2397339903905 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 266371100434 ↔ P 2397339903905 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 248, value 2. -/
theorem cell16_meet : iter 248 266371100434 = iter 248 2397339903905 := by
  decide +kernel
/-- Cell 17 at j = 3528: u = 224419 + 3528*262144 = 925068451, B = 532839427858, arrivals 242/296. -/
theorem cell17_arrivals :
    iter 242 532839427858 = 1 ∧ iter 296 4795554850721 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 532839427858 ↔ P 4795554850721 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 295, value 2. -/
theorem cell17_meet : iter 295 532839427858 = iter 295 4795554850721 := by
  decide +kernel
/-- Cell 18 at j = 3528: u = 93347 + 3528*524288 = 1849781411, B = 1065474092818, arrivals 178/205. -/
theorem cell18_arrivals :
    iter 178 1065474092818 = 1 ∧ iter 205 9589266835361 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1065474092818 ↔ P 9589266835361 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 1065474092818 ≠ iter k 9589266835361 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 3528: u = 409824419 + 3528*452984832 = 1598540311715, B = 920759219547922, arrivals 256/256. -/
theorem cell28_arrivals :
    iter 256 920759219547922 = 1 ∧ iter 256 8286832975931297 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 920759219547922 ↔ P 8286832975931297 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 37, value 288387420239. -/
theorem cell28_meet : iter 37 920759219547922 = iter 37 8286832975931297 := by
  decide +kernel
/-- The 7 opposite-parity cells at j = 3528: [1, 3, 4, 11, 13, 14, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 8129170 ≠ iter k 73162529 ∧
    iter k 32520466 ≠ iter k 292684193 ∧
    iter k 65039122 ≠ iter k 585352097 ∧
    iter k 8324280082 ≠ iter k 74918520737 ∧
    iter k 33296248594 ≠ iter k 299666237345 ∧
    iter k 66595352338 ≠ iter k 599358171041 ∧
    iter k 1065474092818 ≠ iter k 9589266835361 :=
  ⟨cell1_never_meet k, cell3_never_meet k, cell4_never_meet k, cell11_never_meet k, cell13_never_meet k, cell14_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ3528
