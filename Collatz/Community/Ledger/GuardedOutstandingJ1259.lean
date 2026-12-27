set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1259.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1259, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1259 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1259.  For the 10 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1259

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










/-- Cell 0 at j = 1259: u = 0 + 1259*2 = 2518, B = 1450450, arrivals 130/119. -/
theorem cell0_arrivals :
    iter 130 1450450 = 1 ∧ iter 119 13054049 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1450450 ↔ P 13054049 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 1450450 ≠ iter k 13054049 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 1259: u = 1 + 1259*4 = 5037, B = 2901394, arrivals 74/101. -/
theorem cell1_arrivals :
    iter 74 2901394 = 1 ∧ iter 101 26112545 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2901394 ↔ P 26112545 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 2901394 ≠ iter k 26112545 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 1259: u = 7 + 1259*8 = 10079, B = 5805586, arrivals 51/140. -/
theorem cell2_arrivals :
    iter 51 5805586 = 1 ∧ iter 140 52250273 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5805586 ↔ P 52250273 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 5805586 ≠ iter k 52250273 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 1259: u = 11 + 1259*16 = 20155, B = 11609362, arrivals 84/141. -/
theorem cell3_arrivals :
    iter 84 11609362 = 1 ∧ iter 141 104484257 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11609362 ↔ P 104484257 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 11609362 ≠ iter k 104484257 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 1259: u = 19 + 1259*32 = 40307, B = 23216914, arrivals 88/123. -/
theorem cell4_arrivals :
    iter 88 23216914 = 1 ∧ iter 123 208952225 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 23216914 ↔ P 208952225 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 23216914 ≠ iter k 208952225 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 1259: u = 3 + 1259*64 = 80579, B = 46413586, arrivals 124/124. -/
theorem cell5_arrivals :
    iter 124 46413586 = 1 ∧ iter 124 417722273 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 46413586 ↔ P 417722273 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 30, value 50239946. -/
theorem cell5_meet : iter 30 46413586 = iter 30 417722273 := by
  decide +kernel
/-- Cell 6 at j = 1259: u = 99 + 1259*128 = 161251, B = 92880658, arrivals 144/128. -/
theorem cell6_arrivals :
    iter 144 92880658 = 1 ∧ iter 128 835925921 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 92880658 ↔ P 835925921 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 143, value 2. -/
theorem cell6_meet : iter 143 92880658 = iter 143 835925921 := by
  decide +kernel
/-- Cell 7 at j = 1259: u = 35 + 1259*256 = 322339, B = 185667346, arrivals 126/126. -/
theorem cell7_arrivals :
    iter 126 185667346 = 1 ∧ iter 126 1671006113 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 185667346 ↔ P 1671006113 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 20, value 94100231. -/
theorem cell7_meet : iter 20 185667346 = iter 20 1671006113 := by
  decide +kernel
/-- Cell 8 at j = 1259: u = 419 + 1259*512 = 645027, B = 371535634, arrivals 130/127. -/
theorem cell8_arrivals :
    iter 130 371535634 = 1 ∧ iter 127 3343820705 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 371535634 ↔ P 3343820705 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 371535634 ≠ iter k 3343820705 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 1259: u = 675 + 1259*1024 = 1289891, B = 742977298, arrivals 147/147. -/
theorem cell9_arrivals :
    iter 147 742977298 = 1 ∧ iter 147 6686795681 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 742977298 ↔ P 6686795681 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 81, value 47. -/
theorem cell9_meet : iter 81 742977298 = iter 81 6686795681 := by
  decide +kernel
/-- Cell 10 at j = 1259: u = 163 + 1259*2048 = 2578595, B = 1485270802, arrivals 186/186. -/
theorem cell10_arrivals :
    iter 186 1485270802 = 1 ∧ iter 186 13367437217 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1485270802 ↔ P 13367437217 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 100, value 7571. -/
theorem cell10_meet : iter 100 1485270802 = iter 100 13367437217 := by
  decide +kernel
/-- Cell 11 at j = 1259: u = 1187 + 1259*4096 = 5158051, B = 2971037458, arrivals 298/133. -/
theorem cell11_arrivals :
    iter 298 2971037458 = 1 ∧ iter 133 26739337121 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2971037458 ↔ P 26739337121 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 2971037458 ≠ iter k 26739337121 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 1259: u = 7331 + 1259*8192 = 10321059, B = 5944930066, arrivals 134/158. -/
theorem cell12_arrivals :
    iter 134 5944930066 = 1 ∧ iter 158 53504370593 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5944930066 ↔ P 53504370593 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 157, value 2. -/
theorem cell12_meet : iter 157 5944930066 = iter 157 53504370593 := by
  decide +kernel
/-- Cell 13 at j = 1259: u = 3235 + 1259*16384 = 20630691, B = 11883278098, arrivals 143/135. -/
theorem cell13_arrivals :
    iter 143 11883278098 = 1 ∧ iter 135 106949502881 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11883278098 ↔ P 106949502881 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 142, value 2. -/
theorem cell13_meet : iter 142 11883278098 = iter 142 106949502881 := by
  decide +kernel
/-- Cell 14 at j = 1259: u = 11427 + 1259*32768 = 41266339, B = 23769411346, arrivals 209/209. -/
theorem cell14_arrivals :
    iter 209 23769411346 = 1 ∧ iter 209 213924702113 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 23769411346 ↔ P 213924702113 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 89, value 9189470. -/
theorem cell14_meet : iter 89 23769411346 = iter 89 213924702113 := by
  decide +kernel
/-- Cell 16 at j = 1259: u = 27811 + 1259*131072 = 165047459, B = 95067336466, arrivals 135/100. -/
theorem cell16_arrivals :
    iter 135 95067336466 = 1 ∧ iter 100 855606028193 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 95067336466 ↔ P 855606028193 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 95067336466 ≠ iter k 855606028193 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 1259: u = 224419 + 1259*262144 = 330263715, B = 190231899922, arrivals 136/155. -/
theorem cell17_arrivals :
    iter 136 190231899922 = 1 ∧ iter 155 1712087099297 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 190231899922 ↔ P 1712087099297 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 190231899922 ≠ iter k 1712087099297 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 1259: u = 93347 + 1259*524288 = 660171939, B = 380259036946, arrivals 137/137. -/
theorem cell18_arrivals :
    iter 137 380259036946 = 1 ∧ iter 137 3422331332513 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 380259036946 ↔ P 3422331332513 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 122, value 38. -/
theorem cell18_meet : iter 122 380259036946 = iter 122 3422331332513 := by
  decide +kernel
/-- Cell 28 at j = 1259: u = 409824419 + 1259*452984832 = 570717727907, B = 328733411274514, arrivals 169/310. -/
theorem cell28_arrivals :
    iter 169 328733411274514 = 1 ∧ iter 310 2958600701470625 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 328733411274514 ↔ P 2958600701470625 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 328733411274514 ≠ iter k 2958600701470625 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 10 opposite-parity cells at j = 1259: [0, 1, 2, 3, 4, 8, 11, 16, 17, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 1450450 ≠ iter k 13054049 ∧
    iter k 2901394 ≠ iter k 26112545 ∧
    iter k 5805586 ≠ iter k 52250273 ∧
    iter k 11609362 ≠ iter k 104484257 ∧
    iter k 23216914 ≠ iter k 208952225 ∧
    iter k 371535634 ≠ iter k 3343820705 ∧
    iter k 2971037458 ≠ iter k 26739337121 ∧
    iter k 95067336466 ≠ iter k 855606028193 ∧
    iter k 190231899922 ≠ iter k 1712087099297 ∧
    iter k 328733411274514 ≠ iter k 2958600701470625 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell2_never_meet k, cell3_never_meet k, cell4_never_meet k, cell8_never_meet k, cell11_never_meet k, cell16_never_meet k, cell17_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ1259
