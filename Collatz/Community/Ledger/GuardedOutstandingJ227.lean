set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 227.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 227, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 227 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 227.  For the 4 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ227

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










/-- Cell 0 at j = 227: u = 0 + 227*2 = 454, B = 261586, arrivals 107/107. -/
theorem cell0_arrivals :
    iter 107 261586 = 1 ∧ iter 107 2354273 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 261586 ↔ P 2354273 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 41, value 47. -/
theorem cell0_meet : iter 41 261586 = iter 41 2354273 := by
  decide +kernel
/-- Cell 1 at j = 227: u = 1 + 227*4 = 909, B = 523666, arrivals 54/108. -/
theorem cell1_arrivals :
    iter 54 523666 = 1 ∧ iter 108 4712993 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 523666 ↔ P 4712993 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 107, value 2. -/
theorem cell1_meet : iter 107 523666 = iter 107 4712993 := by
  decide +kernel
/-- Cell 2 at j = 227: u = 7 + 227*8 = 1823, B = 1050130, arrivals 63/155. -/
theorem cell2_arrivals :
    iter 63 1050130 = 1 ∧ iter 155 9451169 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1050130 ↔ P 9451169 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 154, value 2. -/
theorem cell2_meet : iter 154 1050130 = iter 154 9451169 := by
  decide +kernel
/-- Cell 3 at j = 227: u = 11 + 227*16 = 3643, B = 2098450, arrivals 72/194. -/
theorem cell3_arrivals :
    iter 72 2098450 = 1 ∧ iter 194 18886049 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2098450 ↔ P 18886049 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 193, value 2. -/
theorem cell3_meet : iter 193 2098450 = iter 193 18886049 := by
  decide +kernel
/-- Cell 4 at j = 227: u = 19 + 227*32 = 7283, B = 4195090, arrivals 73/73. -/
theorem cell4_arrivals :
    iter 73 4195090 = 1 ∧ iter 73 37755809 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4195090 ↔ P 37755809 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 48, value 12629. -/
theorem cell4_meet : iter 48 4195090 = iter 48 37755809 := by
  decide +kernel
/-- Cell 5 at j = 227: u = 3 + 227*64 = 14531, B = 8369938, arrivals 112/96. -/
theorem cell5_arrivals :
    iter 112 8369938 = 1 ∧ iter 96 75329441 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8369938 ↔ P 75329441 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 111, value 2. -/
theorem cell5_meet : iter 111 8369938 = iter 111 75329441 := by
  decide +kernel
/-- Cell 6 at j = 227: u = 99 + 227*128 = 29155, B = 16793362, arrivals 178/178. -/
theorem cell6_arrivals :
    iter 178 16793362 = 1 ∧ iter 178 151140257 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16793362 ↔ P 151140257 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 26, value 1196894. -/
theorem cell6_meet : iter 26 16793362 = iter 26 151140257 := by
  decide +kernel
/-- Cell 7 at j = 227: u = 35 + 227*256 = 58147, B = 33492754, arrivals 125/125. -/
theorem cell7_arrivals :
    iter 125 33492754 = 1 ∧ iter 125 301434785 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 33492754 ↔ P 301434785 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 26, value 2387090. -/
theorem cell7_meet : iter 26 33492754 = iter 26 301434785 := by
  decide +kernel
/-- Cell 8 at j = 227: u = 419 + 227*512 = 116643, B = 67186450, arrivals 153/123. -/
theorem cell8_arrivals :
    iter 153 67186450 = 1 ∧ iter 123 604678049 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 67186450 ↔ P 604678049 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 152, value 2. -/
theorem cell8_meet : iter 152 67186450 = iter 152 604678049 := by
  decide +kernel
/-- Cell 9 at j = 227: u = 675 + 227*1024 = 233123, B = 134278930, arrivals 135/127. -/
theorem cell9_arrivals :
    iter 135 134278930 = 1 ∧ iter 127 1208510369 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 134278930 ↔ P 1208510369 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 134, value 2. -/
theorem cell9_meet : iter 134 134278930 = iter 134 1208510369 := by
  decide +kernel
/-- Cell 10 at j = 227: u = 163 + 227*2048 = 465059, B = 267874066, arrivals 136/136. -/
theorem cell10_arrivals :
    iter 136 267874066 = 1 ∧ iter 136 2410866593 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 267874066 ↔ P 2410866593 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 66, value 60545. -/
theorem cell10_meet : iter 66 267874066 = iter 66 2410866593 := by
  decide +kernel
/-- Cell 11 at j = 227: u = 1187 + 227*4096 = 930979, B = 536243986, arrivals 126/102. -/
theorem cell11_arrivals :
    iter 126 536243986 = 1 ∧ iter 102 4826195873 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 536243986 ↔ P 4826195873 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 125, value 2. -/
theorem cell11_meet : iter 125 536243986 = iter 125 4826195873 := by
  decide +kernel
/-- Cell 12 at j = 227: u = 7331 + 227*8192 = 1866915, B = 1075343122, arrivals 222/241. -/
theorem cell12_arrivals :
    iter 222 1075343122 = 1 ∧ iter 241 9678088097 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1075343122 ↔ P 9678088097 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 1075343122 ≠ iter k 9678088097 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 227: u = 3235 + 227*16384 = 3722403, B = 2144104210, arrivals 177/177. -/
theorem cell13_arrivals :
    iter 177 2144104210 = 1 ∧ iter 177 19296937889 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2144104210 ↔ P 19296937889 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 114, value 1460. -/
theorem cell13_meet : iter 114 2144104210 = iter 114 19296937889 := by
  decide +kernel
/-- Cell 14 at j = 227: u = 11427 + 227*32768 = 7449763, B = 4291063570, arrivals 129/132. -/
theorem cell14_arrivals :
    iter 129 4291063570 = 1 ∧ iter 132 38619572129 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4291063570 ↔ P 38619572129 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 4291063570 ≠ iter k 38619572129 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 227: u = 27811 + 227*131072 = 29781155, B = 17153945362, arrivals 180/180. -/
theorem cell16_arrivals :
    iter 180 17153945362 = 1 ∧ iter 180 154385508257 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17153945362 ↔ P 154385508257 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 29, value 50941352. -/
theorem cell16_meet : iter 29 17153945362 = iter 29 154385508257 := by
  decide +kernel
/-- Cell 17 at j = 227: u = 224419 + 227*262144 = 59731107, B = 34405117714, arrivals 105/208. -/
theorem cell17_arrivals :
    iter 105 34405117714 = 1 ∧ iter 208 309646059425 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 34405117714 ↔ P 309646059425 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 34405117714 ≠ iter k 309646059425 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 227: u = 93347 + 227*524288 = 119106723, B = 68605472530, arrivals 171/182. -/
theorem cell18_arrivals :
    iter 171 68605472530 = 1 ∧ iter 182 617449252769 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 68605472530 ↔ P 617449252769 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 68605472530 ≠ iter k 617449252769 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 227: u = 409824419 + 227*452984832 = 103237381283, B = 59464731619090, arrivals 279/233. -/
theorem cell28_arrivals :
    iter 279 59464731619090 = 1 ∧ iter 233 535182584571809 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 59464731619090 ↔ P 535182584571809 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 278, value 2. -/
theorem cell28_meet : iter 278 59464731619090 = iter 278 535182584571809 := by
  decide +kernel
/-- The 4 opposite-parity cells at j = 227: [12, 14, 17, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 1075343122 ≠ iter k 9678088097 ∧
    iter k 4291063570 ≠ iter k 38619572129 ∧
    iter k 34405117714 ≠ iter k 309646059425 ∧
    iter k 68605472530 ≠ iter k 617449252769 :=
  ⟨cell12_never_meet k, cell14_never_meet k, cell17_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ227
