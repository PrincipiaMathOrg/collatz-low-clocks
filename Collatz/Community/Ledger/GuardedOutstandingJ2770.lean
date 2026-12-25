set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2770.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2770, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2770 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2770.  For the 4 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2770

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










/-- Cell 0 at j = 2770: u = 0 + 2770*2 = 5540, B = 3191122, arrivals 212/136. -/
theorem cell0_arrivals :
    iter 212 3191122 = 1 ∧ iter 136 28720097 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3191122 ↔ P 28720097 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 211, value 2. -/
theorem cell0_meet : iter 211 3191122 = iter 211 28720097 := by
  decide +kernel
/-- Cell 1 at j = 2770: u = 1 + 2770*4 = 11081, B = 6382738, arrivals 110/110. -/
theorem cell1_arrivals :
    iter 110 6382738 = 1 ∧ iter 110 57444641 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6382738 ↔ P 57444641 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 20, value 359435. -/
theorem cell1_meet : iter 20 6382738 = iter 20 57444641 := by
  decide +kernel
/-- Cell 2 at j = 2770: u = 7 + 2770*8 = 22167, B = 12768274, arrivals 157/176. -/
theorem cell2_arrivals :
    iter 157 12768274 = 1 ∧ iter 176 114914465 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12768274 ↔ P 114914465 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 12768274 ≠ iter k 114914465 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 2770: u = 11 + 2770*16 = 44331, B = 25534738, arrivals 177/158. -/
theorem cell3_arrivals :
    iter 177 25534738 = 1 ∧ iter 158 229812641 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 25534738 ↔ P 229812641 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 25534738 ≠ iter k 229812641 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 2770: u = 19 + 2770*32 = 88659, B = 51067666, arrivals 132/105. -/
theorem cell4_arrivals :
    iter 132 51067666 = 1 ∧ iter 105 459608993 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 51067666 ↔ P 459608993 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 51067666 ≠ iter k 459608993 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 2770: u = 3 + 2770*64 = 177283, B = 102115090, arrivals 225/217. -/
theorem cell5_arrivals :
    iter 225 102115090 = 1 ∧ iter 217 919035809 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 102115090 ↔ P 919035809 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 224, value 2. -/
theorem cell5_meet : iter 224 102115090 = iter 224 919035809 := by
  decide +kernel
/-- Cell 6 at j = 2770: u = 99 + 2770*128 = 354659, B = 204283666, arrivals 104/180. -/
theorem cell6_arrivals :
    iter 104 204283666 = 1 ∧ iter 180 1838552993 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 204283666 ↔ P 1838552993 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 179, value 2. -/
theorem cell6_meet : iter 179 204283666 = iter 179 1838552993 := by
  decide +kernel
/-- Cell 7 at j = 2770: u = 35 + 2770*256 = 709155, B = 408473362, arrivals 143/135. -/
theorem cell7_arrivals :
    iter 143 408473362 = 1 ∧ iter 135 3676260257 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 408473362 ↔ P 3676260257 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 142, value 2. -/
theorem cell7_meet : iter 142 408473362 = iter 142 3676260257 := by
  decide +kernel
/-- Cell 8 at j = 2770: u = 419 + 2770*512 = 1418659, B = 817147666, arrivals 163/163. -/
theorem cell8_arrivals :
    iter 163 817147666 = 1 ∧ iter 163 7354328993 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 817147666 ↔ P 7354328993 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 20, value 138049373. -/
theorem cell8_meet : iter 20 817147666 = iter 20 7354328993 := by
  decide +kernel
/-- Cell 9 at j = 2770: u = 675 + 2770*1024 = 2837155, B = 1634201362, arrivals 229/191. -/
theorem cell9_arrivals :
    iter 229 1634201362 = 1 ∧ iter 191 14707812257 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1634201362 ↔ P 14707812257 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 228, value 2. -/
theorem cell9_meet : iter 228 1634201362 = iter 228 14707812257 := by
  decide +kernel
/-- Cell 10 at j = 2770: u = 163 + 2770*2048 = 5673123, B = 3267718930, arrivals 184/222. -/
theorem cell10_arrivals :
    iter 184 3267718930 = 1 ∧ iter 222 29409470369 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3267718930 ↔ P 29409470369 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 221, value 2. -/
theorem cell10_meet : iter 221 3267718930 = iter 221 29409470369 := by
  decide +kernel
/-- Cell 11 at j = 2770: u = 1187 + 2770*4096 = 11347107, B = 6535933714, arrivals 147/185. -/
theorem cell11_arrivals :
    iter 147 6535933714 = 1 ∧ iter 185 58823403425 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6535933714 ↔ P 58823403425 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 184, value 2. -/
theorem cell11_meet : iter 184 6535933714 = iter 184 58823403425 := by
  decide +kernel
/-- Cell 12 at j = 2770: u = 7331 + 2770*8192 = 22699171, B = 13074722578, arrivals 110/186. -/
theorem cell12_arrivals :
    iter 110 13074722578 = 1 ∧ iter 186 117672503201 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13074722578 ↔ P 117672503201 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 185, value 2. -/
theorem cell12_meet : iter 185 13074722578 = iter 185 117672503201 := by
  decide +kernel
/-- Cell 13 at j = 2770: u = 3235 + 2770*16384 = 45386915, B = 26142863122, arrivals 114/141. -/
theorem cell13_arrivals :
    iter 114 26142863122 = 1 ∧ iter 141 235285768097 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 26142863122 ↔ P 235285768097 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 26142863122 ≠ iter k 235285768097 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 2770: u = 11427 + 2770*32768 = 90778787, B = 52288581394, arrivals 164/150. -/
theorem cell14_arrivals :
    iter 164 52288581394 = 1 ∧ iter 150 470597232545 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 52288581394 ↔ P 470597232545 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 163, value 2. -/
theorem cell14_meet : iter 163 52288581394 = iter 163 470597232545 := by
  decide +kernel
/-- Cell 16 at j = 2770: u = 27811 + 2770*131072 = 363097251, B = 209144016658, arrivals 198/228. -/
theorem cell16_arrivals :
    iter 198 209144016658 = 1 ∧ iter 228 1882296149921 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 209144016658 ↔ P 1882296149921 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 227, value 2. -/
theorem cell16_meet : iter 227 209144016658 = iter 227 1882296149921 := by
  decide +kernel
/-- Cell 17 at j = 2770: u = 224419 + 2770*262144 = 726363299, B = 418385260306, arrivals 191/199. -/
theorem cell17_arrivals :
    iter 191 418385260306 = 1 ∧ iter 199 3765467342753 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 418385260306 ↔ P 3765467342753 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 198, value 2. -/
theorem cell17_meet : iter 198 418385260306 = iter 198 3765467342753 := by
  decide +kernel
/-- Cell 18 at j = 2770: u = 93347 + 2770*524288 = 1452371107, B = 836565757714, arrivals 168/184. -/
theorem cell18_arrivals :
    iter 168 836565757714 = 1 ∧ iter 184 7529091819425 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 836565757714 ↔ P 7529091819425 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 183, value 2. -/
theorem cell18_meet : iter 183 836565757714 = iter 183 7529091819425 := by
  decide +kernel
/-- Cell 28 at j = 2770: u = 409824419 + 2770*452984832 = 1255177809059, B = 722982418018066, arrivals 197/205. -/
theorem cell28_arrivals :
    iter 197 722982418018066 = 1 ∧ iter 205 6506841762162593 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 722982418018066 ↔ P 6506841762162593 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 204, value 2. -/
theorem cell28_meet : iter 204 722982418018066 = iter 204 6506841762162593 := by
  decide +kernel
/-- The 4 opposite-parity cells at j = 2770: [2, 3, 4, 13]. -/
theorem never_meet_cells (k : Nat) :
    iter k 12768274 ≠ iter k 114914465 ∧
    iter k 25534738 ≠ iter k 229812641 ∧
    iter k 51067666 ≠ iter k 459608993 ∧
    iter k 26142863122 ≠ iter k 235285768097 :=
  ⟨cell2_never_meet k, cell3_never_meet k, cell4_never_meet k, cell13_never_meet k⟩

end GuardedOutstandingJ2770
