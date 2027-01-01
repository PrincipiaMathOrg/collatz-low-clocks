set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3598.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3598, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3598 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3598.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3598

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










/-- Cell 0 at j = 3598: u = 0 + 3598*2 = 7196, B = 4144978, arrivals 92/73. -/
theorem cell0_arrivals :
    iter 92 4144978 = 1 ∧ iter 73 37304801 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4144978 ↔ P 37304801 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 4144978 ≠ iter k 37304801 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 3598: u = 1 + 3598*4 = 14393, B = 8290450, arrivals 74/131. -/
theorem cell1_arrivals :
    iter 74 8290450 = 1 ∧ iter 131 74614049 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8290450 ↔ P 74614049 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 8290450 ≠ iter k 74614049 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 3598: u = 7 + 3598*8 = 28791, B = 16583698, arrivals 216/178. -/
theorem cell2_arrivals :
    iter 216 16583698 = 1 ∧ iter 178 149253281 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16583698 ↔ P 149253281 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 215, value 2. -/
theorem cell2_meet : iter 215 16583698 = iter 215 149253281 := by
  decide +kernel
/-- Cell 3 at j = 3598: u = 11 + 3598*16 = 57579, B = 33165586, arrivals 87/109. -/
theorem cell3_arrivals :
    iter 87 33165586 = 1 ∧ iter 109 298490273 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 33165586 ↔ P 298490273 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 108, value 2. -/
theorem cell3_meet : iter 108 33165586 = iter 108 298490273 := by
  decide +kernel
/-- Cell 4 at j = 3598: u = 19 + 3598*32 = 115155, B = 66329362, arrivals 96/180. -/
theorem cell4_arrivals :
    iter 96 66329362 = 1 ∧ iter 180 596964257 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 66329362 ↔ P 596964257 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 179, value 2. -/
theorem cell4_meet : iter 179 66329362 = iter 179 596964257 := by
  decide +kernel
/-- Cell 5 at j = 3598: u = 3 + 3598*64 = 230275, B = 132638482, arrivals 116/116. -/
theorem cell5_arrivals :
    iter 116 132638482 = 1 ∧ iter 116 1193746337 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 132638482 ↔ P 1193746337 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 31, value 23928878. -/
theorem cell5_meet : iter 31 132638482 = iter 31 1193746337 := by
  decide +kernel
/-- Cell 6 at j = 3598: u = 99 + 3598*128 = 460643, B = 265330450, arrivals 117/136. -/
theorem cell6_arrivals :
    iter 117 265330450 = 1 ∧ iter 136 2387974049 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 265330450 ↔ P 2387974049 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 265330450 ≠ iter k 2387974049 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 3598: u = 35 + 3598*256 = 921123, B = 530566930, arrivals 202/80. -/
theorem cell7_arrivals :
    iter 202 530566930 = 1 ∧ iter 80 4775102369 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 530566930 ↔ P 4775102369 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 201, value 2. -/
theorem cell7_meet : iter 201 530566930 = iter 201 4775102369 := by
  decide +kernel
/-- Cell 8 at j = 3598: u = 419 + 3598*512 = 1842595, B = 1061334802, arrivals 130/130. -/
theorem cell8_arrivals :
    iter 130 1061334802 = 1 ∧ iter 130 9552013217 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1061334802 ↔ P 9552013217 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 19, value 119534987. -/
theorem cell8_meet : iter 19 1061334802 = iter 19 9552013217 := by
  decide +kernel
/-- Cell 9 at j = 3598: u = 675 + 3598*1024 = 3685027, B = 2122575634, arrivals 177/204. -/
theorem cell9_arrivals :
    iter 177 2122575634 = 1 ∧ iter 204 19103180705 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2122575634 ↔ P 19103180705 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 2122575634 ≠ iter k 19103180705 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 3598: u = 163 + 3598*2048 = 7368867, B = 4244467474, arrivals 140/140. -/
theorem cell10_arrivals :
    iter 140 4244467474 = 1 ∧ iter 140 38200207265 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4244467474 ↔ P 38200207265 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 84, value 24011. -/
theorem cell10_meet : iter 84 4244467474 = iter 84 38200207265 := by
  decide +kernel
/-- Cell 11 at j = 3598: u = 1187 + 3598*4096 = 14738595, B = 8489430802, arrivals 117/149. -/
theorem cell11_arrivals :
    iter 117 8489430802 = 1 ∧ iter 149 76404877217 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8489430802 ↔ P 76404877217 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 148, value 2. -/
theorem cell11_meet : iter 148 8489430802 = iter 148 76404877217 := by
  decide +kernel
/-- Cell 12 at j = 3598: u = 7331 + 3598*8192 = 29482147, B = 16981716754, arrivals 226/188. -/
theorem cell12_arrivals :
    iter 226 16981716754 = 1 ∧ iter 188 152835450785 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16981716754 ↔ P 152835450785 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 225, value 2. -/
theorem cell12_meet : iter 225 16981716754 = iter 225 152835450785 := by
  decide +kernel
/-- Cell 13 at j = 3598: u = 3235 + 3598*16384 = 58952867, B = 33956851474, arrivals 105/246. -/
theorem cell13_arrivals :
    iter 105 33956851474 = 1 ∧ iter 246 305611663265 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 33956851474 ↔ P 305611663265 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 33956851474 ≠ iter k 305611663265 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 3598: u = 11427 + 3598*32768 = 117910691, B = 67916558098, arrivals 125/120. -/
theorem cell14_arrivals :
    iter 125 67916558098 = 1 ∧ iter 120 611249022881 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 67916558098 ↔ P 611249022881 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 67916558098 ≠ iter k 611249022881 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 3598: u = 27811 + 3598*131072 = 471624867, B = 271655923474, arrivals 211/211. -/
theorem cell16_arrivals :
    iter 211 271655923474 = 1 ∧ iter 211 2444903311265 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 271655923474 ↔ P 2444903311265 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 41, value 430739255. -/
theorem cell16_meet : iter 41 271655923474 = iter 41 2444903311265 := by
  decide +kernel
/-- Cell 17 at j = 3598: u = 224419 + 3598*262144 = 943418531, B = 543409073938, arrivals 123/204. -/
theorem cell17_arrivals :
    iter 123 543409073938 = 1 ∧ iter 204 4890681665441 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 543409073938 ↔ P 4890681665441 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 543409073938 ≠ iter k 4890681665441 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 3598: u = 93347 + 3598*524288 = 1886481571, B = 1086613384978, arrivals 148/148. -/
theorem cell18_arrivals :
    iter 148 1086613384978 = 1 ∧ iter 148 9779520464801 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1086613384978 ↔ P 9779520464801 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 86, value 1536698. -/
theorem cell18_meet : iter 86 1086613384978 = iter 86 9779520464801 := by
  decide +kernel
/-- Cell 28 at j = 3598: u = 409824419 + 3598*452984832 = 1630249249955, B = 939023567974162, arrivals 199/199. -/
theorem cell28_arrivals :
    iter 199 939023567974162 = 1 ∧ iter 199 8451212111767457 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 939023567974162 ↔ P 8451212111767457 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 56, value 99373506068. -/
theorem cell28_meet : iter 56 939023567974162 = iter 56 8451212111767457 := by
  decide +kernel
/-- The 7 opposite-parity cells at j = 3598: [0, 1, 6, 9, 13, 14, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 4144978 ≠ iter k 37304801 ∧
    iter k 8290450 ≠ iter k 74614049 ∧
    iter k 265330450 ≠ iter k 2387974049 ∧
    iter k 2122575634 ≠ iter k 19103180705 ∧
    iter k 33956851474 ≠ iter k 305611663265 ∧
    iter k 67916558098 ≠ iter k 611249022881 ∧
    iter k 543409073938 ≠ iter k 4890681665441 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell6_never_meet k, cell9_never_meet k, cell13_never_meet k, cell14_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ3598
