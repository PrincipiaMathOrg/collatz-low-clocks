set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1630.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1630, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1630 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1630.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1630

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










/-- Cell 0 at j = 1630: u = 0 + 1630*2 = 3260, B = 1877842, arrivals 105/113. -/
theorem cell0_arrivals :
    iter 105 1877842 = 1 ∧ iter 113 16900577 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1877842 ↔ P 16900577 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 112, value 2. -/
theorem cell0_meet : iter 112 1877842 = iter 112 16900577 := by
  decide +kernel
/-- Cell 1 at j = 1630: u = 1 + 1630*4 = 6521, B = 3756178, arrivals 106/187. -/
theorem cell1_arrivals :
    iter 106 3756178 = 1 ∧ iter 187 33805601 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3756178 ↔ P 33805601 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 3756178 ≠ iter k 33805601 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 1630: u = 7 + 1630*8 = 13047, B = 7515154, arrivals 107/107. -/
theorem cell2_arrivals :
    iter 107 7515154 = 1 ∧ iter 107 67636385 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7515154 ↔ P 67636385 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 78, value 911. -/
theorem cell2_meet : iter 78 7515154 = iter 78 67636385 := by
  decide +kernel
/-- Cell 3 at j = 1630: u = 11 + 1630*16 = 26091, B = 15028498, arrivals 78/92. -/
theorem cell3_arrivals :
    iter 78 15028498 = 1 ∧ iter 92 135256481 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15028498 ↔ P 135256481 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 91, value 2. -/
theorem cell3_meet : iter 91 15028498 = iter 91 135256481 := by
  decide +kernel
/-- Cell 4 at j = 1630: u = 19 + 1630*32 = 52179, B = 30055186, arrivals 136/125. -/
theorem cell4_arrivals :
    iter 136 30055186 = 1 ∧ iter 125 270496673 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 30055186 ↔ P 270496673 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 30055186 ≠ iter k 270496673 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 1630: u = 3 + 1630*64 = 104323, B = 60090130, arrivals 94/94. -/
theorem cell5_arrivals :
    iter 94 60090130 = 1 ∧ iter 94 540811169 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 60090130 ↔ P 540811169 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 26, value 4282733. -/
theorem cell5_meet : iter 26 60090130 = iter 26 540811169 := by
  decide +kernel
/-- Cell 6 at j = 1630: u = 99 + 1630*128 = 208739, B = 120233746, arrivals 127/127. -/
theorem cell6_arrivals :
    iter 127 120233746 = 1 ∧ iter 127 1082103713 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 120233746 ↔ P 1082103713 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 73, value 464312. -/
theorem cell6_meet : iter 73 120233746 = iter 73 1082103713 := by
  decide +kernel
/-- Cell 7 at j = 1630: u = 35 + 1630*256 = 417315, B = 240373522, arrivals 128/96. -/
theorem cell7_arrivals :
    iter 128 240373522 = 1 ∧ iter 96 2163361697 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 240373522 ↔ P 2163361697 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 127, value 2. -/
theorem cell7_meet : iter 127 240373522 = iter 127 2163361697 := by
  decide +kernel
/-- Cell 8 at j = 1630: u = 419 + 1630*512 = 834979, B = 480947986, arrivals 83/83. -/
theorem cell8_arrivals :
    iter 83 480947986 = 1 ∧ iter 83 4328531873 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 480947986 ↔ P 4328531873 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 19, value 54167744. -/
theorem cell8_meet : iter 19 480947986 = iter 19 4328531873 := by
  decide +kernel
/-- Cell 9 at j = 1630: u = 675 + 1630*1024 = 1669795, B = 961802002, arrivals 187/206. -/
theorem cell9_arrivals :
    iter 187 961802002 = 1 ∧ iter 206 8656218017 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 961802002 ↔ P 8656218017 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 961802002 ≠ iter k 8656218017 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 1630: u = 163 + 1630*2048 = 3338403, B = 1922920210, arrivals 196/115. -/
theorem cell10_arrivals :
    iter 196 1922920210 = 1 ∧ iter 115 17306281889 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1922920210 ↔ P 17306281889 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 1922920210 ≠ iter k 17306281889 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 1630: u = 1187 + 1630*4096 = 6677667, B = 3846336274, arrivals 100/100. -/
theorem cell11_arrivals :
    iter 100 3846336274 = 1 ∧ iter 100 34617026465 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3846336274 ↔ P 34617026465 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 26, value 30459476. -/
theorem cell11_meet : iter 26 3846336274 = iter 26 34617026465 := by
  decide +kernel
/-- Cell 12 at j = 1630: u = 7331 + 1630*8192 = 13360291, B = 7695527698, arrivals 117/117. -/
theorem cell12_arrivals :
    iter 117 7695527698 = 1 ∧ iter 117 69259749281 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7695527698 ↔ P 69259749281 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 58, value 16491404. -/
theorem cell12_meet : iter 58 7695527698 = iter 58 69259749281 := by
  decide +kernel
/-- Cell 13 at j = 1630: u = 3235 + 1630*16384 = 26709155, B = 15384473362, arrivals 191/218. -/
theorem cell13_arrivals :
    iter 191 15384473362 = 1 ∧ iter 218 138460260257 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15384473362 ↔ P 138460260257 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 15384473362 ≠ iter k 138460260257 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 1630: u = 11427 + 1630*32768 = 53423267, B = 30771801874, arrivals 135/200. -/
theorem cell14_arrivals :
    iter 135 30771801874 = 1 ∧ iter 200 276946216865 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 30771801874 ↔ P 276946216865 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 30771801874 ≠ iter k 276946216865 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 1630: u = 27811 + 1630*131072 = 213675171, B = 123076898578, arrivals 202/194. -/
theorem cell16_arrivals :
    iter 202 123076898578 = 1 ∧ iter 194 1107692087201 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 123076898578 ↔ P 1107692087201 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 201, value 2. -/
theorem cell16_meet : iter 201 123076898578 = iter 201 1107692087201 := by
  decide +kernel
/-- Cell 17 at j = 1630: u = 224419 + 1630*262144 = 427519139, B = 246251024146, arrivals 122/176. -/
theorem cell17_arrivals :
    iter 122 246251024146 = 1 ∧ iter 176 2216259217313 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 246251024146 ↔ P 2216259217313 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 175, value 2. -/
theorem cell17_meet : iter 175 246251024146 = iter 175 2216259217313 := by
  decide +kernel
/-- Cell 18 at j = 1630: u = 93347 + 1630*524288 = 854682787, B = 492297285394, arrivals 196/280. -/
theorem cell18_arrivals :
    iter 196 492297285394 = 1 ∧ iter 280 4430675568545 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 492297285394 ↔ P 4430675568545 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 279, value 2. -/
theorem cell18_meet : iter 279 492297285394 = iter 279 4430675568545 := by
  decide +kernel
/-- Cell 28 at j = 1630: u = 409824419 + 1630*452984832 = 738775100579, B = 425534457933586, arrivals 212/285. -/
theorem cell28_arrivals :
    iter 212 425534457933586 = 1 ∧ iter 285 3829810121402273 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 425534457933586 ↔ P 3829810121402273 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 425534457933586 ≠ iter k 3829810121402273 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 7 opposite-parity cells at j = 1630: [1, 4, 9, 10, 13, 14, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 3756178 ≠ iter k 33805601 ∧
    iter k 30055186 ≠ iter k 270496673 ∧
    iter k 961802002 ≠ iter k 8656218017 ∧
    iter k 1922920210 ≠ iter k 17306281889 ∧
    iter k 15384473362 ≠ iter k 138460260257 ∧
    iter k 30771801874 ≠ iter k 276946216865 ∧
    iter k 425534457933586 ≠ iter k 3829810121402273 :=
  ⟨cell1_never_meet k, cell4_never_meet k, cell9_never_meet k, cell10_never_meet k, cell13_never_meet k, cell14_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ1630
