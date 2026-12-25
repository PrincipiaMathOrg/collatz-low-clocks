set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2647.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2647, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2647 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2647.  For the 5 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2647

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










/-- Cell 0 at j = 2647: u = 0 + 2647*2 = 5294, B = 3049426, arrivals 112/58. -/
theorem cell0_arrivals :
    iter 112 3049426 = 1 ∧ iter 58 27444833 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3049426 ↔ P 27444833 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 111, value 2. -/
theorem cell0_meet : iter 111 3049426 = iter 111 27444833 := by
  decide +kernel
/-- Cell 1 at j = 2647: u = 1 + 2647*4 = 10589, B = 6099346, arrivals 59/91. -/
theorem cell1_arrivals :
    iter 59 6099346 = 1 ∧ iter 91 54894113 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6099346 ↔ P 54894113 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 90, value 2. -/
theorem cell1_meet : iter 90 6099346 = iter 90 54894113 := by
  decide +kernel
/-- Cell 2 at j = 2647: u = 7 + 2647*8 = 21183, B = 12201490, arrivals 84/84. -/
theorem cell2_arrivals :
    iter 84 12201490 = 1 ∧ iter 84 109813409 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12201490 ↔ P 109813409 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 62, value 1640. -/
theorem cell2_meet : iter 62 12201490 = iter 62 109813409 := by
  decide +kernel
/-- Cell 3 at j = 2647: u = 11 + 2647*16 = 42363, B = 24401170, arrivals 150/150. -/
theorem cell3_arrivals :
    iter 150 24401170 = 1 ∧ iter 150 219610529 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 24401170 ↔ P 219610529 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 55, value 139445. -/
theorem cell3_meet : iter 55 24401170 = iter 55 219610529 := by
  decide +kernel
/-- Cell 4 at j = 2647: u = 19 + 2647*32 = 84723, B = 48800530, arrivals 86/86. -/
theorem cell4_arrivals :
    iter 86 48800530 = 1 ∧ iter 86 439204769 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 48800530 ↔ P 439204769 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 64, value 1640. -/
theorem cell4_meet : iter 64 48800530 = iter 64 439204769 := by
  decide +kernel
/-- Cell 5 at j = 2647: u = 3 + 2647*64 = 169411, B = 97580818, arrivals 133/114. -/
theorem cell5_arrivals :
    iter 133 97580818 = 1 ∧ iter 114 878227361 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 97580818 ↔ P 878227361 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 97580818 ≠ iter k 878227361 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 2647: u = 99 + 2647*128 = 338915, B = 195215122, arrivals 134/88. -/
theorem cell6_arrivals :
    iter 134 195215122 = 1 ∧ iter 88 1756936097 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 195215122 ↔ P 1756936097 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 133, value 2. -/
theorem cell6_meet : iter 133 195215122 = iter 133 1756936097 := by
  decide +kernel
/-- Cell 7 at j = 2647: u = 35 + 2647*256 = 677667, B = 390336274, arrivals 162/165. -/
theorem cell7_arrivals :
    iter 162 390336274 = 1 ∧ iter 165 3513026465 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 390336274 ↔ P 3513026465 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 390336274 ≠ iter k 3513026465 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 2647: u = 419 + 2647*512 = 1355683, B = 780873490, arrivals 136/136. -/
theorem cell8_arrivals :
    iter 136 780873490 = 1 ∧ iter 136 7027861409 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 780873490 ↔ P 7027861409 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 28, value 4637855. -/
theorem cell8_meet : iter 28 780873490 = iter 28 7027861409 := by
  decide +kernel
/-- Cell 9 at j = 2647: u = 675 + 2647*1024 = 2711203, B = 1561653010, arrivals 137/91. -/
theorem cell9_arrivals :
    iter 137 1561653010 = 1 ∧ iter 91 14054877089 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1561653010 ↔ P 14054877089 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 136, value 2. -/
theorem cell9_meet : iter 136 1561653010 = iter 136 14054877089 := by
  decide +kernel
/-- Cell 10 at j = 2647: u = 163 + 2647*2048 = 5421219, B = 3122622226, arrivals 157/195. -/
theorem cell10_arrivals :
    iter 157 3122622226 = 1 ∧ iter 195 28103600033 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3122622226 ↔ P 28103600033 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 194, value 2. -/
theorem cell10_meet : iter 194 3122622226 = iter 194 28103600033 := by
  decide +kernel
/-- Cell 11 at j = 2647: u = 1187 + 2647*4096 = 10843299, B = 6245740306, arrivals 158/158. -/
theorem cell11_arrivals :
    iter 158 6245740306 = 1 ∧ iter 158 56211662753 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6245740306 ↔ P 56211662753 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 36, value 35211674. -/
theorem cell11_meet : iter 36 6245740306 = iter 36 56211662753 := by
  decide +kernel
/-- Cell 12 at j = 2647: u = 7331 + 2647*8192 = 21691555, B = 12494335762, arrivals 140/243. -/
theorem cell12_arrivals :
    iter 140 12494335762 = 1 ∧ iter 243 112449021857 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12494335762 ↔ P 112449021857 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 12494335762 ≠ iter k 112449021857 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 2647: u = 3235 + 2647*16384 = 43371683, B = 24982089490, arrivals 141/206. -/
theorem cell13_arrivals :
    iter 141 24982089490 = 1 ∧ iter 206 224838805409 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 24982089490 ↔ P 224838805409 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 24982089490 ≠ iter k 224838805409 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 2647: u = 11427 + 2647*32768 = 86748323, B = 49967034130, arrivals 226/142. -/
theorem cell14_arrivals :
    iter 226 49967034130 = 1 ∧ iter 142 449703307169 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 49967034130 ↔ P 449703307169 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 225, value 2. -/
theorem cell14_meet : iter 225 49967034130 = iter 225 449703307169 := by
  decide +kernel
/-- Cell 16 at j = 2647: u = 27811 + 2647*131072 = 346975395, B = 199857827602, arrivals 144/163. -/
theorem cell16_arrivals :
    iter 144 199857827602 = 1 ∧ iter 163 1798720448417 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 199857827602 ↔ P 1798720448417 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 199857827602 ≠ iter k 1798720448417 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 2647: u = 224419 + 2647*262144 = 694119587, B = 399812882194, arrivals 145/175. -/
theorem cell17_arrivals :
    iter 145 399812882194 = 1 ∧ iter 175 3598315939745 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 399812882194 ↔ P 3598315939745 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 174, value 2. -/
theorem cell17_meet : iter 174 399812882194 = iter 174 3598315939745 := by
  decide +kernel
/-- Cell 18 at j = 2647: u = 93347 + 2647*524288 = 1387883683, B = 799421001490, arrivals 146/176. -/
theorem cell18_arrivals :
    iter 146 799421001490 = 1 ∧ iter 176 7194789013409 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 799421001490 ↔ P 7194789013409 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 175, value 2. -/
theorem cell18_meet : iter 175 799421001490 = iter 175 7194789013409 := by
  decide +kernel
/-- Cell 28 at j = 2647: u = 409824419 + 2647*452984832 = 1199460674723, B = 690889348640530, arrivals 254/254. -/
theorem cell28_arrivals :
    iter 254 690889348640530 = 1 ∧ iter 254 6218004137764769 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 690889348640530 ↔ P 6218004137764769 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 41, value 365159425151. -/
theorem cell28_meet : iter 41 690889348640530 = iter 41 6218004137764769 := by
  decide +kernel
/-- The 5 opposite-parity cells at j = 2647: [5, 7, 12, 13, 16]. -/
theorem never_meet_cells (k : Nat) :
    iter k 97580818 ≠ iter k 878227361 ∧
    iter k 390336274 ≠ iter k 3513026465 ∧
    iter k 12494335762 ≠ iter k 112449021857 ∧
    iter k 24982089490 ≠ iter k 224838805409 ∧
    iter k 199857827602 ≠ iter k 1798720448417 :=
  ⟨cell5_never_meet k, cell7_never_meet k, cell12_never_meet k, cell13_never_meet k, cell16_never_meet k⟩

end GuardedOutstandingJ2647
