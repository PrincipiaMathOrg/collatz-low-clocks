set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2485.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2485, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2485 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2485.  For the 9 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2485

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










/-- Cell 0 at j = 2485: u = 0 + 2485*2 = 4970, B = 2862802, arrivals 158/158. -/
theorem cell0_arrivals :
    iter 158 2862802 = 1 ∧ iter 158 25765217 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2862802 ↔ P 25765217 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 152, value 20. -/
theorem cell0_meet : iter 152 2862802 = iter 152 25765217 := by
  decide +kernel
/-- Cell 1 at j = 2485: u = 1 + 2485*4 = 9941, B = 5726098, arrivals 86/105. -/
theorem cell1_arrivals :
    iter 86 5726098 = 1 ∧ iter 105 51534881 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5726098 ↔ P 51534881 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 5726098 ≠ iter k 51534881 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 2485: u = 7 + 2485*8 = 19887, B = 11454994, arrivals 141/106. -/
theorem cell2_arrivals :
    iter 141 11454994 = 1 ∧ iter 106 103094945 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11454994 ↔ P 103094945 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 11454994 ≠ iter k 103094945 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 2485: u = 11 + 2485*16 = 39771, B = 22908178, arrivals 142/107. -/
theorem cell3_arrivals :
    iter 142 22908178 = 1 ∧ iter 107 206173601 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 22908178 ↔ P 206173601 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 22908178 ≠ iter k 206173601 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 2485: u = 19 + 2485*32 = 79539, B = 45814546, arrivals 97/143. -/
theorem cell4_arrivals :
    iter 97 45814546 = 1 ∧ iter 143 412330913 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 45814546 ↔ P 412330913 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 142, value 2. -/
theorem cell4_meet : iter 142 45814546 = iter 142 412330913 := by
  decide +kernel
/-- Cell 5 at j = 2485: u = 3 + 2485*64 = 159043, B = 91608850, arrivals 163/163. -/
theorem cell5_arrivals :
    iter 163 91608850 = 1 ∧ iter 163 824479649 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 91608850 ↔ P 824479649 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 31, value 16526855. -/
theorem cell5_meet : iter 31 91608850 = iter 31 824479649 := by
  decide +kernel
/-- Cell 6 at j = 2485: u = 99 + 2485*128 = 318179, B = 183271186, arrivals 145/110. -/
theorem cell6_arrivals :
    iter 145 183271186 = 1 ∧ iter 110 1649440673 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 183271186 ↔ P 1649440673 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 183271186 ≠ iter k 1649440673 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 2485: u = 35 + 2485*256 = 636195, B = 366448402, arrivals 157/165. -/
theorem cell7_arrivals :
    iter 157 366448402 = 1 ∧ iter 165 3298035617 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 366448402 ↔ P 3298035617 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 164, value 2. -/
theorem cell7_meet : iter 164 366448402 = iter 164 3298035617 := by
  decide +kernel
/-- Cell 8 at j = 2485: u = 419 + 2485*512 = 1272739, B = 733097746, arrivals 77/77. -/
theorem cell8_arrivals :
    iter 77 733097746 = 1 ∧ iter 77 6597879713 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 733097746 ↔ P 6597879713 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 26, value 156747575. -/
theorem cell8_meet : iter 26 733097746 = iter 26 6597879713 := by
  decide +kernel
/-- Cell 9 at j = 2485: u = 675 + 2485*1024 = 2545315, B = 1466101522, arrivals 94/94. -/
theorem cell9_arrivals :
    iter 94 1466101522 = 1 ∧ iter 94 13194913697 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1466101522 ↔ P 13194913697 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 24, value 46440749. -/
theorem cell9_meet : iter 24 1466101522 = iter 24 13194913697 := by
  decide +kernel
/-- Cell 10 at j = 2485: u = 163 + 2485*2048 = 5089443, B = 2931519250, arrivals 214/187. -/
theorem cell10_arrivals :
    iter 214 2931519250 = 1 ∧ iter 187 26383673249 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2931519250 ↔ P 26383673249 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 2931519250 ≠ iter k 26383673249 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 2485: u = 1187 + 2485*4096 = 10179747, B = 5863534354, arrivals 177/177. -/
theorem cell11_arrivals :
    iter 177 5863534354 = 1 ∧ iter 177 52771809185 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5863534354 ↔ P 52771809185 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 28, value 104476151. -/
theorem cell11_meet : iter 28 5863534354 = iter 28 52771809185 := by
  decide +kernel
/-- Cell 12 at j = 2485: u = 7331 + 2485*8192 = 20364451, B = 11729923858, arrivals 151/265. -/
theorem cell12_arrivals :
    iter 151 11729923858 = 1 ∧ iter 265 105569314721 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11729923858 ↔ P 105569314721 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 264, value 2. -/
theorem cell12_meet : iter 264 11729923858 = iter 264 105569314721 := by
  decide +kernel
/-- Cell 13 at j = 2485: u = 3235 + 2485*16384 = 40717475, B = 23453265682, arrivals 171/228. -/
theorem cell13_arrivals :
    iter 171 23453265682 = 1 ∧ iter 228 211079391137 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 23453265682 ↔ P 211079391137 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 23453265682 ≠ iter k 211079391137 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 2485: u = 11427 + 2485*32768 = 81439907, B = 46909386514, arrivals 153/118. -/
theorem cell14_arrivals :
    iter 153 46909386514 = 1 ∧ iter 118 422184478625 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 46909386514 ↔ P 422184478625 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 46909386514 ≠ iter k 422184478625 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 2485: u = 27811 + 2485*131072 = 325741731, B = 187627237138, arrivals 174/174. -/
theorem cell16_arrivals :
    iter 174 187627237138 = 1 ∧ iter 174 1688645134241 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 187627237138 ↔ P 1688645134241 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 168, value 20. -/
theorem cell16_meet : iter 168 187627237138 = iter 168 1688645134241 := by
  decide +kernel
/-- Cell 17 at j = 2485: u = 224419 + 2485*262144 = 651652259, B = 375351701266, arrivals 175/183. -/
theorem cell17_arrivals :
    iter 175 375351701266 = 1 ∧ iter 183 3378165311393 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 375351701266 ↔ P 3378165311393 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 182, value 2. -/
theorem cell17_meet : iter 182 375351701266 = iter 182 3378165311393 := by
  decide +kernel
/-- Cell 18 at j = 2485: u = 93347 + 2485*524288 = 1302949027, B = 750498639634, arrivals 92/157. -/
theorem cell18_arrivals :
    iter 92 750498639634 = 1 ∧ iter 157 6754487756705 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 750498639634 ↔ P 6754487756705 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 750498639634 ≠ iter k 6754487756705 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 2485: u = 409824419 + 2485*452984832 = 1126077131939, B = 648620427996946, arrivals 227/162. -/
theorem cell28_arrivals :
    iter 227 648620427996946 = 1 ∧ iter 162 5837583851972513 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 648620427996946 ↔ P 5837583851972513 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 648620427996946 ≠ iter k 5837583851972513 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 9 opposite-parity cells at j = 2485: [1, 2, 3, 6, 10, 13, 14, 18, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 5726098 ≠ iter k 51534881 ∧
    iter k 11454994 ≠ iter k 103094945 ∧
    iter k 22908178 ≠ iter k 206173601 ∧
    iter k 183271186 ≠ iter k 1649440673 ∧
    iter k 2931519250 ≠ iter k 26383673249 ∧
    iter k 23453265682 ≠ iter k 211079391137 ∧
    iter k 46909386514 ≠ iter k 422184478625 ∧
    iter k 750498639634 ≠ iter k 6754487756705 ∧
    iter k 648620427996946 ≠ iter k 5837583851972513 :=
  ⟨cell1_never_meet k, cell2_never_meet k, cell3_never_meet k, cell6_never_meet k, cell10_never_meet k, cell13_never_meet k, cell14_never_meet k, cell18_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ2485
