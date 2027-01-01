set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 978.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 978, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 978 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 978.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ978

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










/-- Cell 0 at j = 978: u = 0 + 978*2 = 1956, B = 1126738, arrivals 74/106. -/
theorem cell0_arrivals :
    iter 74 1126738 = 1 ∧ iter 106 10140641 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1126738 ↔ P 10140641 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 105, value 2. -/
theorem cell0_meet : iter 105 1126738 = iter 105 10140641 := by
  decide +kernel
/-- Cell 1 at j = 978: u = 1 + 978*4 = 3913, B = 2253970, arrivals 118/137. -/
theorem cell1_arrivals :
    iter 118 2253970 = 1 ∧ iter 137 20285729 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2253970 ↔ P 20285729 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 2253970 ≠ iter k 20285729 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 978: u = 7 + 978*8 = 7831, B = 4510738, arrivals 43/173. -/
theorem cell2_arrivals :
    iter 43 4510738 = 1 ∧ iter 173 40596641 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4510738 ↔ P 40596641 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 172, value 2. -/
theorem cell2_meet : iter 172 4510738 = iter 172 40596641 := by
  decide +kernel
/-- Cell 3 at j = 978: u = 11 + 978*16 = 15659, B = 9019666, arrivals 109/109. -/
theorem cell3_arrivals :
    iter 109 9019666 = 1 ∧ iter 109 81176993 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9019666 ↔ P 81176993 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 48, value 27155. -/
theorem cell3_meet : iter 48 9019666 = iter 48 81176993 := by
  decide +kernel
/-- Cell 4 at j = 978: u = 19 + 978*32 = 31315, B = 18037522, arrivals 78/205. -/
theorem cell4_arrivals :
    iter 78 18037522 = 1 ∧ iter 205 162337697 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18037522 ↔ P 162337697 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 18037522 ≠ iter k 162337697 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 978: u = 3 + 978*64 = 62595, B = 36054802, arrivals 130/168. -/
theorem cell5_arrivals :
    iter 130 36054802 = 1 ∧ iter 168 324493217 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 36054802 ↔ P 324493217 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 167, value 2. -/
theorem cell5_meet : iter 167 36054802 = iter 167 324493217 := by
  decide +kernel
/-- Cell 6 at j = 978: u = 99 + 978*128 = 125283, B = 72163090, arrivals 80/112. -/
theorem cell6_arrivals :
    iter 80 72163090 = 1 ∧ iter 112 649467809 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 72163090 ↔ P 649467809 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 111, value 2. -/
theorem cell6_meet : iter 111 72163090 = iter 111 649467809 := by
  decide +kernel
/-- Cell 7 at j = 978: u = 35 + 978*256 = 250403, B = 144232210, arrivals 97/113. -/
theorem cell7_arrivals :
    iter 97 144232210 = 1 ∧ iter 113 1298089889 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 144232210 ↔ P 1298089889 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 112, value 2. -/
theorem cell7_meet : iter 112 144232210 = iter 112 1298089889 := by
  decide +kernel
/-- Cell 8 at j = 978: u = 419 + 978*512 = 501155, B = 288665362, arrivals 171/171. -/
theorem cell8_arrivals :
    iter 171 288665362 = 1 ∧ iter 171 2597988257 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 288665362 ↔ P 2597988257 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 20, value 48767285. -/
theorem cell8_meet : iter 20 288665362 = iter 20 2597988257 := by
  decide +kernel
/-- Cell 9 at j = 978: u = 675 + 978*1024 = 1002147, B = 577236754, arrivals 83/83. -/
theorem cell9_arrivals :
    iter 83 577236754 = 1 ∧ iter 83 5195130785 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 577236754 ↔ P 5195130785 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 25, value 27427133. -/
theorem cell9_meet : iter 25 577236754 = iter 25 5195130785 := by
  decide +kernel
/-- Cell 10 at j = 978: u = 163 + 978*2048 = 2003107, B = 1153789714, arrivals 173/100. -/
theorem cell10_arrivals :
    iter 173 1153789714 = 1 ∧ iter 100 10384107425 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1153789714 ↔ P 10384107425 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 1153789714 ≠ iter k 10384107425 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 978: u = 1187 + 978*4096 = 4007075, B = 2308075282, arrivals 147/174. -/
theorem cell11_arrivals :
    iter 147 2308075282 = 1 ∧ iter 174 20772677537 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2308075282 ↔ P 20772677537 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 2308075282 ≠ iter k 20772677537 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 978: u = 7331 + 978*8192 = 8019107, B = 4619005714, arrivals 183/259. -/
theorem cell12_arrivals :
    iter 183 4619005714 = 1 ∧ iter 259 41571051425 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4619005714 ↔ P 41571051425 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 258, value 2. -/
theorem cell12_meet : iter 258 4619005714 = iter 258 41571051425 := by
  decide +kernel
/-- Cell 13 at j = 978: u = 3235 + 978*16384 = 16026787, B = 9231429394, arrivals 103/103. -/
theorem cell13_arrivals :
    iter 103 9231429394 = 1 ∧ iter 103 83082864545 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9231429394 ↔ P 83082864545 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 67, value 38639. -/
theorem cell13_meet : iter 67 9231429394 = iter 67 83082864545 := by
  decide +kernel
/-- Cell 14 at j = 978: u = 11427 + 978*32768 = 32058531, B = 18465713938, arrivals 280/196. -/
theorem cell14_arrivals :
    iter 280 18465713938 = 1 ∧ iter 196 166191425441 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18465713938 ↔ P 166191425441 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 279, value 2. -/
theorem cell14_meet : iter 279 18465713938 = iter 279 166191425441 := by
  decide +kernel
/-- Cell 16 at j = 978: u = 27811 + 978*131072 = 128216227, B = 73852546834, arrivals 152/152. -/
theorem cell16_arrivals :
    iter 152 73852546834 = 1 ∧ iter 152 664672921505 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 73852546834 ↔ P 664672921505 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 64, value 30530. -/
theorem cell16_meet : iter 64 73852546834 = iter 64 664672921505 := by
  decide +kernel
/-- Cell 17 at j = 978: u = 224419 + 978*262144 = 256601251, B = 147802320658, arrivals 188/161. -/
theorem cell17_arrivals :
    iter 188 147802320658 = 1 ∧ iter 161 1330220885921 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 147802320658 ↔ P 1330220885921 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 147802320658 ≠ iter k 1330220885921 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 978: u = 93347 + 978*524288 = 512847011, B = 295399878418, arrivals 162/227. -/
theorem cell18_arrivals :
    iter 162 295399878418 = 1 ∧ iter 227 2658598905761 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 295399878418 ↔ P 2658598905761 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 295399878418 ≠ iter k 2658598905761 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 978: u = 409824419 + 978*452984832 = 443428990115, B = 255415098306322, arrivals 205/205. -/
theorem cell28_arrivals :
    iter 205 255415098306322 = 1 ∧ iter 205 2298735884756897 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 255415098306322 ↔ P 2298735884756897 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 50, value 2372974832. -/
theorem cell28_meet : iter 50 255415098306322 = iter 50 2298735884756897 := by
  decide +kernel
/-- The 6 opposite-parity cells at j = 978: [1, 4, 10, 11, 17, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 2253970 ≠ iter k 20285729 ∧
    iter k 18037522 ≠ iter k 162337697 ∧
    iter k 1153789714 ≠ iter k 10384107425 ∧
    iter k 2308075282 ≠ iter k 20772677537 ∧
    iter k 147802320658 ≠ iter k 1330220885921 ∧
    iter k 295399878418 ≠ iter k 2658598905761 :=
  ⟨cell1_never_meet k, cell4_never_meet k, cell10_never_meet k, cell11_never_meet k, cell17_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ978
