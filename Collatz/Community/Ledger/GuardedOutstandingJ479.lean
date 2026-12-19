set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 479.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 479, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 479 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 479.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ479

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










/-- Cell 0 at j = 479: u = 0 + 479*2 = 958, B = 551890, arrivals 97/62. -/
theorem cell0_arrivals :
    iter 97 551890 = 1 ∧ iter 62 4967009 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 551890 ↔ P 4967009 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 551890 ≠ iter k 4967009 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 479: u = 1 + 479*4 = 1917, B = 1104274, arrivals 98/182. -/
theorem cell1_arrivals :
    iter 98 1104274 = 1 ∧ iter 182 9938465 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1104274 ↔ P 9938465 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 181, value 2. -/
theorem cell1_meet : iter 181 1104274 = iter 181 9938465 := by
  decide +kernel
/-- Cell 2 at j = 479: u = 7 + 479*8 = 3839, B = 2211346, arrivals 53/110. -/
theorem cell2_arrivals :
    iter 53 2211346 = 1 ∧ iter 110 19902113 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2211346 ↔ P 19902113 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 2211346 ≠ iter k 19902113 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 479: u = 11 + 479*16 = 7675, B = 4420882, arrivals 81/100. -/
theorem cell3_arrivals :
    iter 81 4420882 = 1 ∧ iter 100 39787937 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4420882 ↔ P 39787937 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 4420882 ≠ iter k 39787937 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 479: u = 19 + 479*32 = 15347, B = 8839954, arrivals 158/158. -/
theorem cell4_arrivals :
    iter 158 8839954 = 1 ∧ iter 158 79559585 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8839954 ↔ P 79559585 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 87, value 1520. -/
theorem cell4_meet : iter 87 8839954 = iter 87 79559585 := by
  decide +kernel
/-- Cell 5 at j = 479: u = 3 + 479*64 = 30659, B = 17659666, arrivals 67/132. -/
theorem cell5_arrivals :
    iter 67 17659666 = 1 ∧ iter 132 158936993 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17659666 ↔ P 158936993 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 17659666 ≠ iter k 158936993 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 479: u = 99 + 479*128 = 61411, B = 35372818, arrivals 68/84. -/
theorem cell6_arrivals :
    iter 68 35372818 = 1 ∧ iter 84 318355361 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 35372818 ↔ P 318355361 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 83, value 2. -/
theorem cell6_meet : iter 83 35372818 = iter 83 318355361 := by
  decide +kernel
/-- Cell 7 at j = 479: u = 35 + 479*256 = 122659, B = 70651666, arrivals 142/142. -/
theorem cell7_arrivals :
    iter 142 70651666 = 1 ∧ iter 142 635864993 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 70651666 ↔ P 635864993 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 18, value 15914576. -/
theorem cell7_meet : iter 18 70651666 = iter 18 635864993 := by
  decide +kernel
/-- Cell 8 at j = 479: u = 419 + 479*512 = 245667, B = 141504274, arrivals 162/162. -/
theorem cell8_arrivals :
    iter 162 141504274 = 1 ∧ iter 162 1273538465 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 141504274 ↔ P 1273538465 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 65, value 191909. -/
theorem cell8_meet : iter 65 141504274 = iter 65 1273538465 := by
  decide +kernel
/-- Cell 9 at j = 479: u = 675 + 479*1024 = 491171, B = 282914578, arrivals 71/71. -/
theorem cell9_arrivals :
    iter 71 282914578 = 1 ∧ iter 71 2546231201 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 282914578 ↔ P 2546231201 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 26, value 2240426. -/
theorem cell9_meet : iter 26 282914578 = iter 26 2546231201 := by
  decide +kernel
/-- Cell 10 at j = 479: u = 163 + 479*2048 = 981155, B = 565145362, arrivals 107/172. -/
theorem cell10_arrivals :
    iter 107 565145362 = 1 ∧ iter 172 5086308257 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 565145362 ↔ P 5086308257 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 565145362 ≠ iter k 5086308257 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 479: u = 1187 + 479*4096 = 1963171, B = 1130786578, arrivals 192/154. -/
theorem cell11_arrivals :
    iter 192 1130786578 = 1 ∧ iter 154 10177079201 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1130786578 ↔ P 10177079201 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 191, value 2. -/
theorem cell11_meet : iter 191 1130786578 = iter 191 10177079201 := by
  decide +kernel
/-- Cell 12 at j = 479: u = 7331 + 479*8192 = 3931299, B = 2264428306, arrivals 120/174. -/
theorem cell12_arrivals :
    iter 120 2264428306 = 1 ∧ iter 174 20379854753 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2264428306 ↔ P 20379854753 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 173, value 2. -/
theorem cell12_meet : iter 173 2264428306 = iter 173 20379854753 := by
  decide +kernel
/-- Cell 13 at j = 479: u = 3235 + 479*16384 = 7851171, B = 4522274578, arrivals 110/110. -/
theorem cell13_arrivals :
    iter 110 4522274578 = 1 ∧ iter 110 40700471201 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4522274578 ↔ P 40700471201 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 65, value 25238. -/
theorem cell13_meet : iter 65 4522274578 = iter 65 40700471201 := by
  decide +kernel
/-- Cell 14 at j = 479: u = 11427 + 479*32768 = 15707299, B = 9047404306, arrivals 138/195. -/
theorem cell14_arrivals :
    iter 138 9047404306 = 1 ∧ iter 195 81426638753 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9047404306 ↔ P 81426638753 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 9047404306 ≠ iter k 81426638753 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 479: u = 27811 + 479*131072 = 62811299, B = 36179308306, arrivals 132/197. -/
theorem cell16_arrivals :
    iter 132 36179308306 = 1 ∧ iter 197 325613774753 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 36179308306 ↔ P 325613774753 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 36179308306 ≠ iter k 325613774753 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 479: u = 224419 + 479*262144 = 125791395, B = 72455843602, arrivals 152/198. -/
theorem cell17_arrivals :
    iter 152 72455843602 = 1 ∧ iter 198 652102592417 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 72455843602 ↔ P 652102592417 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 197, value 2. -/
theorem cell17_meet : iter 197 72455843602 = iter 197 652102592417 := by
  decide +kernel
/-- Cell 18 at j = 479: u = 93347 + 479*524288 = 251227299, B = 144706924306, arrivals 180/199. -/
theorem cell18_arrivals :
    iter 180 144706924306 = 1 ∧ iter 199 1302362318753 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 144706924306 ↔ P 1302362318753 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 144706924306 ≠ iter k 1302362318753 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 479: u = 409824419 + 479*452984832 = 217389558947, B = 125216385953554, arrivals 269/269. -/
theorem cell28_arrivals :
    iter 269 125216385953554 = 1 ∧ iter 269 1126947473581985 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 125216385953554 ↔ P 1126947473581985 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 60, value 2484600437. -/
theorem cell28_meet : iter 60 125216385953554 = iter 60 1126947473581985 := by
  decide +kernel
/-- The 8 opposite-parity cells at j = 479: [0, 2, 3, 5, 10, 14, 16, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 551890 ≠ iter k 4967009 ∧
    iter k 2211346 ≠ iter k 19902113 ∧
    iter k 4420882 ≠ iter k 39787937 ∧
    iter k 17659666 ≠ iter k 158936993 ∧
    iter k 565145362 ≠ iter k 5086308257 ∧
    iter k 9047404306 ≠ iter k 81426638753 ∧
    iter k 36179308306 ≠ iter k 325613774753 ∧
    iter k 144706924306 ≠ iter k 1302362318753 :=
  ⟨cell0_never_meet k, cell2_never_meet k, cell3_never_meet k, cell5_never_meet k, cell10_never_meet k, cell14_never_meet k, cell16_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ479
