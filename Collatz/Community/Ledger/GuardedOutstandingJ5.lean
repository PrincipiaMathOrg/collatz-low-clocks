set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 5.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 5, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 5 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 5.  For the 10 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ5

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



/-- Cell 0 at j = 5: u = 0 + 5*2 = 10, B = 5842, arrivals 54/46. -/
theorem cell0_arrivals :
    iter 54 5842 = 1 ∧ iter 46 52577 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5842 ↔ P 52577 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 53, value 2. -/
theorem cell0_meet : iter 53 5842 = iter 53 52577 := by
  decide +kernel
/-- Cell 1 at j = 5: u = 1 + 5*4 = 21, B = 12178, arrivals 44/93. -/
theorem cell1_arrivals :
    iter 44 12178 = 1 ∧ iter 93 109601 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12178 ↔ P 109601 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 12178 ≠ iter k 109601 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 5: u = 7 + 5*8 = 47, B = 27154, arrivals 61/156. -/
theorem cell2_arrivals :
    iter 61 27154 = 1 ∧ iter 156 244385 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 27154 ↔ P 244385 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 27154 ≠ iter k 244385 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 5: u = 11 + 5*16 = 91, B = 52498, arrivals 73/54. -/
theorem cell3_arrivals :
    iter 73 52498 = 1 ∧ iter 54 472481 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 52498 ↔ P 472481 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 52498 ≠ iter k 472481 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 5: u = 19 + 5*32 = 179, B = 103186, arrivals 93/150. -/
theorem cell4_arrivals :
    iter 93 103186 = 1 ∧ iter 150 928673 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 103186 ↔ P 928673 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 103186 ≠ iter k 928673 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 5: u = 3 + 5*64 = 323, B = 186130, arrivals 78/78. -/
theorem cell5_arrivals :
    iter 78 186130 = 1 ∧ iter 78 1675169 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 186130 ↔ P 1675169 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 37, value 42500. -/
theorem cell5_meet : iter 37 186130 = iter 37 1675169 := by
  decide +kernel
/-- Cell 6 at j = 5: u = 99 + 5*128 = 739, B = 425746, arrivals 141/76. -/
theorem cell6_arrivals :
    iter 141 425746 = 1 ∧ iter 76 3831713 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 425746 ↔ P 3831713 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 425746 ≠ iter k 3831713 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 5: u = 35 + 5*256 = 1315, B = 757522, arrivals 88/145. -/
theorem cell7_arrivals :
    iter 88 757522 = 1 ∧ iter 145 6817697 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 757522 ↔ P 6817697 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 757522 ≠ iter k 6817697 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 5: u = 419 + 5*512 = 2979, B = 1715986, arrivals 54/124. -/
theorem cell8_arrivals :
    iter 54 1715986 = 1 ∧ iter 124 15443873 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1715986 ↔ P 15443873 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 123, value 2. -/
theorem cell8_meet : iter 123 1715986 = iter 123 15443873 := by
  decide +kernel
/-- Cell 9 at j = 5: u = 675 + 5*1024 = 5795, B = 3338002, arrivals 63/93. -/
theorem cell9_arrivals :
    iter 63 3338002 = 1 ∧ iter 93 30042017 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3338002 ↔ P 30042017 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 92, value 2. -/
theorem cell9_meet : iter 92 3338002 = iter 92 30042017 := by
  decide +kernel
/-- Cell 10 at j = 5: u = 163 + 5*2048 = 10403, B = 5992210, arrivals 78/167. -/
theorem cell10_arrivals :
    iter 78 5992210 = 1 ∧ iter 167 53929889 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5992210 ↔ P 53929889 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 5992210 ≠ iter k 53929889 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 5: u = 1187 + 5*4096 = 21667, B = 12480274, arrivals 122/106. -/
theorem cell11_arrivals :
    iter 122 12480274 = 1 ∧ iter 106 112322465 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12480274 ↔ P 112322465 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 121, value 2. -/
theorem cell11_meet : iter 121 12480274 = iter 121 112322465 := by
  decide +kernel
/-- Cell 12 at j = 5: u = 7331 + 5*8192 = 48291, B = 27815698, arrivals 128/155. -/
theorem cell12_arrivals :
    iter 128 27815698 = 1 ∧ iter 155 250341281 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 27815698 ↔ P 250341281 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 27815698 ≠ iter k 250341281 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 5: u = 3235 + 5*16384 = 85155, B = 49049362, arrivals 75/235. -/
theorem cell13_arrivals :
    iter 75 49049362 = 1 ∧ iter 235 441444257 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 49049362 ↔ P 441444257 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 234, value 2. -/
theorem cell13_meet : iter 234 49049362 = iter 234 441444257 := by
  decide +kernel
/-- Cell 14 at j = 5: u = 11427 + 5*32768 = 175267, B = 100953874, arrivals 90/152. -/
theorem cell14_arrivals :
    iter 90 100953874 = 1 ∧ iter 152 908584865 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 100953874 ↔ P 908584865 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 151, value 2. -/
theorem cell14_meet : iter 151 100953874 = iter 151 908584865 := by
  decide +kernel
/-- Cell 16 at j = 5: u = 27811 + 5*131072 = 683171, B = 393506578, arrivals 81/154. -/
theorem cell16_arrivals :
    iter 81 393506578 = 1 ∧ iter 154 3541559201 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 393506578 ↔ P 3541559201 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 393506578 ≠ iter k 3541559201 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 5: u = 224419 + 5*262144 = 1535139, B = 884240146, arrivals 79/114. -/
theorem cell17_arrivals :
    iter 79 884240146 = 1 ∧ iter 114 7958161313 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 884240146 ↔ P 7958161313 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 884240146 ≠ iter k 7958161313 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 5: u = 93347 + 5*524288 = 2714787, B = 1563717394, arrivals 137/183. -/
theorem cell18_arrivals :
    iter 137 1563717394 = 1 ∧ iter 183 14073456545 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1563717394 ↔ P 14073456545 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 182, value 2. -/
theorem cell18_meet : iter 182 1563717394 = iter 182 14073456545 := by
  decide +kernel
/-- Cell 28 at j = 5: u = 409824419 + 5*452984832 = 2674748579, B = 1540655181586, arrivals 231/231. -/
theorem cell28_arrivals :
    iter 231 1540655181586 = 1 ∧ iter 231 13865896634273 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1540655181586 ↔ P 13865896634273 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 42, value 135715115. -/
theorem cell28_meet : iter 42 1540655181586 = iter 42 13865896634273 := by
  decide +kernel
/-- The ten opposite-parity cells at j = 5: [1, 2, 3, 4, 6, 7, 10, 12, 16, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 12178 ≠ iter k 109601 ∧
    iter k 27154 ≠ iter k 244385 ∧
    iter k 52498 ≠ iter k 472481 ∧
    iter k 103186 ≠ iter k 928673 ∧
    iter k 425746 ≠ iter k 3831713 ∧
    iter k 757522 ≠ iter k 6817697 ∧
    iter k 5992210 ≠ iter k 53929889 ∧
    iter k 27815698 ≠ iter k 250341281 ∧
    iter k 393506578 ≠ iter k 3541559201 ∧
    iter k 884240146 ≠ iter k 7958161313 :=
  ⟨cell1_never_meet k, cell2_never_meet k, cell3_never_meet k, cell4_never_meet k, cell6_never_meet k, cell7_never_meet k, cell10_never_meet k, cell12_never_meet k, cell16_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ5
