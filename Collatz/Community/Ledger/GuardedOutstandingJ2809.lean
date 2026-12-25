set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2809.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2809, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2809 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2809.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2809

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










/-- Cell 0 at j = 2809: u = 0 + 2809*2 = 5618, B = 3236050, arrivals 174/174. -/
theorem cell0_arrivals :
    iter 174 3236050 = 1 ∧ iter 174 29124449 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3236050 ↔ P 29124449 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 85, value 2225. -/
theorem cell0_meet : iter 85 3236050 = iter 85 29124449 := by
  decide +kernel
/-- Cell 1 at j = 2809: u = 1 + 2809*4 = 11237, B = 6472594, arrivals 80/80. -/
theorem cell1_arrivals :
    iter 80 6472594 = 1 ∧ iter 80 58253345 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6472594 ↔ P 58253345 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 46, value 8660. -/
theorem cell1_meet : iter 46 6472594 = iter 46 58253345 := by
  decide +kernel
/-- Cell 2 at j = 2809: u = 7 + 2809*8 = 22479, B = 12947986, arrivals 84/157. -/
theorem cell2_arrivals :
    iter 84 12947986 = 1 ∧ iter 157 116531873 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12947986 ↔ P 116531873 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 12947986 ≠ iter k 116531873 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 2809: u = 11 + 2809*16 = 44955, B = 25894162, arrivals 112/131. -/
theorem cell3_arrivals :
    iter 112 25894162 = 1 ∧ iter 131 233047457 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 25894162 ↔ P 233047457 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 25894162 ≠ iter k 233047457 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 2809: u = 19 + 2809*32 = 89907, B = 51786514, arrivals 178/197. -/
theorem cell4_arrivals :
    iter 178 51786514 = 1 ∧ iter 197 466078625 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 51786514 ↔ P 466078625 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 51786514 ≠ iter k 466078625 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 2809: u = 3 + 2809*64 = 179779, B = 103552786, arrivals 84/160. -/
theorem cell5_arrivals :
    iter 84 103552786 = 1 ∧ iter 160 931975073 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 103552786 ↔ P 931975073 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 159, value 2. -/
theorem cell5_meet : iter 159 103552786 = iter 159 931975073 := by
  decide +kernel
/-- Cell 6 at j = 2809: u = 99 + 2809*128 = 359651, B = 207159058, arrivals 161/161. -/
theorem cell6_arrivals :
    iter 161 207159058 = 1 ∧ iter 161 1864431521 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 207159058 ↔ P 1864431521 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 19, value 23331710. -/
theorem cell6_meet : iter 19 207159058 = iter 19 1864431521 := by
  decide +kernel
/-- Cell 7 at j = 2809: u = 35 + 2809*256 = 719139, B = 414224146, arrivals 181/181. -/
theorem cell7_arrivals :
    iter 181 414224146 = 1 ∧ iter 181 3728017313 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 414224146 ↔ P 3728017313 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 17, value 62203781. -/
theorem cell7_meet : iter 17 414224146 = iter 17 3728017313 := by
  decide +kernel
/-- Cell 8 at j = 2809: u = 419 + 2809*512 = 1438627, B = 828649234, arrivals 163/182. -/
theorem cell8_arrivals :
    iter 163 828649234 = 1 ∧ iter 182 7457843105 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 828649234 ↔ P 7457843105 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 828649234 ≠ iter k 7457843105 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 2809: u = 675 + 2809*1024 = 2877091, B = 1657204498, arrivals 164/140. -/
theorem cell9_arrivals :
    iter 164 1657204498 = 1 ∧ iter 140 14914840481 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1657204498 ↔ P 14914840481 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 163, value 2. -/
theorem cell9_meet : iter 163 1657204498 = iter 163 14914840481 := by
  decide +kernel
/-- Cell 10 at j = 2809: u = 163 + 2809*2048 = 5752995, B = 3313725202, arrivals 165/119. -/
theorem cell10_arrivals :
    iter 165 3313725202 = 1 ∧ iter 119 29823526817 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3313725202 ↔ P 29823526817 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 164, value 2. -/
theorem cell10_meet : iter 164 3313725202 = iter 164 29823526817 := by
  decide +kernel
/-- Cell 11 at j = 2809: u = 1187 + 2809*4096 = 11506851, B = 6627946258, arrivals 142/142. -/
theorem cell11_arrivals :
    iter 142 6627946258 = 1 ∧ iter 142 59651516321 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6627946258 ↔ P 59651516321 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 25, value 104974580. -/
theorem cell11_meet : iter 25 6627946258 = iter 25 59651516321 := by
  decide +kernel
/-- Cell 12 at j = 2809: u = 7331 + 2809*8192 = 23018659, B = 13258747666, arrivals 140/205. -/
theorem cell12_arrivals :
    iter 140 13258747666 = 1 ∧ iter 205 119328728993 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13258747666 ↔ P 119328728993 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 13258747666 ≠ iter k 119328728993 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 2809: u = 3235 + 2809*16384 = 46025891, B = 26510913298, arrivals 144/214. -/
theorem cell13_arrivals :
    iter 144 26510913298 = 1 ∧ iter 214 238598219681 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 26510913298 ↔ P 238598219681 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 213, value 2. -/
theorem cell13_meet : iter 213 26510913298 = iter 213 238598219681 := by
  decide +kernel
/-- Cell 14 at j = 2809: u = 11427 + 2809*32768 = 92056739, B = 53024681746, arrivals 188/177. -/
theorem cell14_arrivals :
    iter 188 53024681746 = 1 ∧ iter 177 477222135713 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 53024681746 ↔ P 477222135713 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 53024681746 ≠ iter k 477222135713 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 2809: u = 27811 + 2809*131072 = 368209059, B = 212088418066, arrivals 231/231. -/
theorem cell16_arrivals :
    iter 231 212088418066 = 1 ∧ iter 231 1908795762593 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 212088418066 ↔ P 1908795762593 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 62, value 255657566. -/
theorem cell16_meet : iter 62 212088418066 = iter 62 1908795762593 := by
  decide +kernel
/-- Cell 17 at j = 2809: u = 224419 + 2809*262144 = 736586915, B = 424274063122, arrivals 126/148. -/
theorem cell17_arrivals :
    iter 126 424274063122 = 1 ∧ iter 148 3818466568097 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 424274063122 ↔ P 3818466568097 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 147, value 2. -/
theorem cell17_meet : iter 147 424274063122 = iter 147 3818466568097 := by
  decide +kernel
/-- Cell 18 at j = 2809: u = 93347 + 2809*524288 = 1472818339, B = 848343363346, arrivals 173/127. -/
theorem cell18_arrivals :
    iter 173 848343363346 = 1 ∧ iter 127 7635090270113 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 848343363346 ↔ P 7635090270113 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 172, value 2. -/
theorem cell18_meet : iter 172 848343363346 = iter 172 7635090270113 := by
  decide +kernel
/-- Cell 28 at j = 2809: u = 409824419 + 2809*452984832 = 1272844217507, B = 733158269284114, arrivals 216/216. -/
theorem cell28_arrivals :
    iter 216 733158269284114 = 1 ∧ iter 216 6598424423557025 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 733158269284114 ↔ P 6598424423557025 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 50, value 6811524191. -/
theorem cell28_meet : iter 50 733158269284114 = iter 50 6598424423557025 := by
  decide +kernel
/-- The 6 opposite-parity cells at j = 2809: [2, 3, 4, 8, 12, 14]. -/
theorem never_meet_cells (k : Nat) :
    iter k 12947986 ≠ iter k 116531873 ∧
    iter k 25894162 ≠ iter k 233047457 ∧
    iter k 51786514 ≠ iter k 466078625 ∧
    iter k 828649234 ≠ iter k 7457843105 ∧
    iter k 13258747666 ≠ iter k 119328728993 ∧
    iter k 53024681746 ≠ iter k 477222135713 :=
  ⟨cell2_never_meet k, cell3_never_meet k, cell4_never_meet k, cell8_never_meet k, cell12_never_meet k, cell14_never_meet k⟩

end GuardedOutstandingJ2809
