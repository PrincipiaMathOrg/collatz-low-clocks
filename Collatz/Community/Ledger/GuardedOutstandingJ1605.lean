set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1605.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1605, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1605 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1605.  For the 9 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1605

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










/-- Cell 0 at j = 1605: u = 0 + 1605*2 = 3210, B = 1849042, arrivals 75/105. -/
theorem cell0_arrivals :
    iter 75 1849042 = 1 ∧ iter 105 16641377 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1849042 ↔ P 16641377 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 104, value 2. -/
theorem cell0_meet : iter 104 1849042 = iter 104 16641377 := by
  decide +kernel
/-- Cell 1 at j = 1605: u = 1 + 1605*4 = 6421, B = 3698578, arrivals 95/95. -/
theorem cell1_arrivals :
    iter 95 3698578 = 1 ∧ iter 95 33287201 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3698578 ↔ P 33287201 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 85, value 11. -/
theorem cell1_meet : iter 85 3698578 = iter 85 33287201 := by
  decide +kernel
/-- Cell 2 at j = 1605: u = 7 + 1605*8 = 12847, B = 7399954, arrivals 99/99. -/
theorem cell2_arrivals :
    iter 99 7399954 = 1 ∧ iter 99 66599585 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7399954 ↔ P 66599585 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 48, value 200477. -/
theorem cell2_meet : iter 48 7399954 = iter 48 66599585 := by
  decide +kernel
/-- Cell 3 at j = 1605: u = 11 + 1605*16 = 25691, B = 14798098, arrivals 127/116. -/
theorem cell3_arrivals :
    iter 127 14798098 = 1 ∧ iter 116 133182881 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14798098 ↔ P 133182881 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 14798098 ≠ iter k 133182881 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 1605: u = 19 + 1605*32 = 51379, B = 29594386, arrivals 136/144. -/
theorem cell4_arrivals :
    iter 136 29594386 = 1 ∧ iter 144 266349473 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 29594386 ↔ P 266349473 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 143, value 2. -/
theorem cell4_meet : iter 143 29594386 = iter 143 266349473 := by
  decide +kernel
/-- Cell 5 at j = 1605: u = 3 + 1605*64 = 102723, B = 59168530, arrivals 202/167. -/
theorem cell5_arrivals :
    iter 202 59168530 = 1 ∧ iter 167 532516769 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 59168530 ↔ P 532516769 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 59168530 ≠ iter k 532516769 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 1605: u = 99 + 1605*128 = 205539, B = 118390546, arrivals 146/146. -/
theorem cell6_arrivals :
    iter 146 118390546 = 1 ∧ iter 146 1065514913 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 118390546 ↔ P 1065514913 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 30, value 4746323. -/
theorem cell6_meet : iter 30 118390546 = iter 30 1065514913 := by
  decide +kernel
/-- Cell 7 at j = 1605: u = 35 + 1605*256 = 410915, B = 236687122, arrivals 204/147. -/
theorem cell7_arrivals :
    iter 204 236687122 = 1 ∧ iter 147 2130184097 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 236687122 ↔ P 2130184097 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 236687122 ≠ iter k 2130184097 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 1605: u = 419 + 1605*512 = 822179, B = 473575186, arrivals 102/167. -/
theorem cell8_arrivals :
    iter 102 473575186 = 1 ∧ iter 167 4262176673 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 473575186 ↔ P 4262176673 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 473575186 ≠ iter k 4262176673 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 1605: u = 675 + 1605*1024 = 1644195, B = 947056402, arrivals 198/168. -/
theorem cell9_arrivals :
    iter 198 947056402 = 1 ∧ iter 168 8523507617 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 947056402 ↔ P 8523507617 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 197, value 2. -/
theorem cell9_meet : iter 197 947056402 = iter 197 8523507617 := by
  decide +kernel
/-- Cell 10 at j = 1605: u = 163 + 1605*2048 = 3287203, B = 1893429010, arrivals 134/150. -/
theorem cell10_arrivals :
    iter 134 1893429010 = 1 ∧ iter 150 17040861089 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1893429010 ↔ P 17040861089 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 149, value 2. -/
theorem cell10_meet : iter 149 1893429010 = iter 149 17040861089 := by
  decide +kernel
/-- Cell 11 at j = 1605: u = 1187 + 1605*4096 = 6575267, B = 3787353874, arrivals 105/208. -/
theorem cell11_arrivals :
    iter 105 3787353874 = 1 ∧ iter 208 34086184865 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3787353874 ↔ P 34086184865 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 3787353874 ≠ iter k 34086184865 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 1605: u = 7331 + 1605*8192 = 13155491, B = 7577562898, arrivals 109/171. -/
theorem cell12_arrivals :
    iter 109 7577562898 = 1 ∧ iter 171 68198066081 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7577562898 ↔ P 68198066081 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 170, value 2. -/
theorem cell12_meet : iter 170 7577562898 = iter 170 68198066081 := by
  decide +kernel
/-- Cell 13 at j = 1605: u = 3235 + 1605*16384 = 26299555, B = 15148543762, arrivals 110/153. -/
theorem cell13_arrivals :
    iter 110 15148543762 = 1 ∧ iter 153 136336893857 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15148543762 ↔ P 136336893857 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 15148543762 ≠ iter k 136336893857 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 1605: u = 11427 + 1605*32768 = 52604067, B = 30299942674, arrivals 108/173. -/
theorem cell14_arrivals :
    iter 108 30299942674 = 1 ∧ iter 173 272699484065 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 30299942674 ↔ P 272699484065 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 30299942674 ≠ iter k 272699484065 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 1605: u = 27811 + 1605*131072 = 210398371, B = 121189461778, arrivals 156/213. -/
theorem cell16_arrivals :
    iter 156 121189461778 = 1 ∧ iter 213 1090705156001 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 121189461778 ↔ P 1090705156001 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 121189461778 ≠ iter k 1090705156001 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 1605: u = 224419 + 1605*262144 = 420965539, B = 242476150546, arrivals 214/252. -/
theorem cell17_arrivals :
    iter 214 242476150546 = 1 ∧ iter 252 2182285354913 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 242476150546 ↔ P 2182285354913 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 251, value 2. -/
theorem cell17_meet : iter 251 242476150546 = iter 251 2182285354913 := by
  decide +kernel
/-- Cell 18 at j = 1605: u = 93347 + 1605*524288 = 841575587, B = 484747538194, arrivals 242/234. -/
theorem cell18_arrivals :
    iter 242 484747538194 = 1 ∧ iter 234 4362727843745 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 484747538194 ↔ P 4362727843745 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 241, value 2. -/
theorem cell18_meet : iter 241 484747538194 = iter 241 4362727843745 := by
  decide +kernel
/-- Cell 28 at j = 1605: u = 409824419 + 1605*452984832 = 727450479779, B = 419011476352786, arrivals 120/239. -/
theorem cell28_arrivals :
    iter 120 419011476352786 = 1 ∧ iter 239 3771103287175073 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 419011476352786 ↔ P 3771103287175073 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 419011476352786 ≠ iter k 3771103287175073 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 9 opposite-parity cells at j = 1605: [3, 5, 7, 8, 11, 13, 14, 16, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 14798098 ≠ iter k 133182881 ∧
    iter k 59168530 ≠ iter k 532516769 ∧
    iter k 236687122 ≠ iter k 2130184097 ∧
    iter k 473575186 ≠ iter k 4262176673 ∧
    iter k 3787353874 ≠ iter k 34086184865 ∧
    iter k 15148543762 ≠ iter k 136336893857 ∧
    iter k 30299942674 ≠ iter k 272699484065 ∧
    iter k 121189461778 ≠ iter k 1090705156001 ∧
    iter k 419011476352786 ≠ iter k 3771103287175073 :=
  ⟨cell3_never_meet k, cell5_never_meet k, cell7_never_meet k, cell8_never_meet k, cell11_never_meet k, cell13_never_meet k, cell14_never_meet k, cell16_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ1605
