set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2124.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2124, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2124 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2124.  For the 9 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2124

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










/-- Cell 0 at j = 2124: u = 0 + 2124*2 = 4248, B = 2446930, arrivals 118/153. -/
theorem cell0_arrivals :
    iter 118 2446930 = 1 ∧ iter 153 22022369 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2446930 ↔ P 22022369 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 2446930 ≠ iter k 22022369 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 2124: u = 1 + 2124*4 = 8497, B = 4894354, arrivals 97/127. -/
theorem cell1_arrivals :
    iter 97 4894354 = 1 ∧ iter 127 44049185 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4894354 ↔ P 44049185 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 126, value 2. -/
theorem cell1_meet : iter 126 4894354 = iter 126 44049185 := by
  decide +kernel
/-- Cell 2 at j = 2124: u = 7 + 2124*8 = 16999, B = 9791506, arrivals 79/128. -/
theorem cell2_arrivals :
    iter 79 9791506 = 1 ∧ iter 128 88123553 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9791506 ↔ P 88123553 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 9791506 ≠ iter k 88123553 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 2124: u = 11 + 2124*16 = 33995, B = 19581202, arrivals 129/175. -/
theorem cell3_arrivals :
    iter 129 19581202 = 1 ∧ iter 175 176230817 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19581202 ↔ P 176230817 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 174, value 2. -/
theorem cell3_meet : iter 174 19581202 = iter 174 176230817 := by
  decide +kernel
/-- Cell 4 at j = 2124: u = 19 + 2124*32 = 67987, B = 39160594, arrivals 73/138. -/
theorem cell4_arrivals :
    iter 73 39160594 = 1 ∧ iter 138 352445345 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 39160594 ↔ P 352445345 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 39160594 ≠ iter k 352445345 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 2124: u = 3 + 2124*64 = 135939, B = 78300946, arrivals 123/112. -/
theorem cell5_arrivals :
    iter 123 78300946 = 1 ∧ iter 112 704708513 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 78300946 ↔ P 704708513 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 78300946 ≠ iter k 704708513 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 2124: u = 99 + 2124*128 = 271971, B = 156655378, arrivals 197/132. -/
theorem cell6_arrivals :
    iter 197 156655378 = 1 ∧ iter 132 1409898401 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 156655378 ↔ P 1409898401 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 156655378 ≠ iter k 1409898401 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 2124: u = 35 + 2124*256 = 543779, B = 313216786, arrivals 125/125. -/
theorem cell7_arrivals :
    iter 125 313216786 = 1 ∧ iter 125 2818951073 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 313216786 ↔ P 2818951073 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 31357046. -/
theorem cell7_meet : iter 16 313216786 = iter 16 2818951073 := by
  decide +kernel
/-- Cell 8 at j = 2124: u = 419 + 2124*512 = 1087907, B = 626634514, arrivals 142/180. -/
theorem cell8_arrivals :
    iter 142 626634514 = 1 ∧ iter 180 5639710625 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 626634514 ↔ P 5639710625 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 179, value 2. -/
theorem cell8_meet : iter 179 626634514 = iter 179 5639710625 := by
  decide +kernel
/-- Cell 9 at j = 2124: u = 675 + 2124*1024 = 2175651, B = 1253175058, arrivals 124/124. -/
theorem cell9_arrivals :
    iter 124 1253175058 = 1 ∧ iter 124 11278575521 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1253175058 ↔ P 11278575521 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 52, value 78590. -/
theorem cell9_meet : iter 52 1253175058 = iter 52 11278575521 := by
  decide +kernel
/-- Cell 10 at j = 2124: u = 163 + 2124*2048 = 4350115, B = 2505666322, arrivals 128/128. -/
theorem cell10_arrivals :
    iter 128 2505666322 = 1 ∧ iter 128 22550996897 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2505666322 ↔ P 22550996897 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 103, value 4790. -/
theorem cell10_meet : iter 103 2505666322 = iter 103 22550996897 := by
  decide +kernel
/-- Cell 11 at j = 2124: u = 1187 + 2124*4096 = 8701091, B = 5011828498, arrivals 126/107. -/
theorem cell11_arrivals :
    iter 126 5011828498 = 1 ∧ iter 107 45106456481 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5011828498 ↔ P 45106456481 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 5011828498 ≠ iter k 45106456481 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 2124: u = 7331 + 2124*8192 = 17407139, B = 10026512146, arrivals 146/184. -/
theorem cell12_arrivals :
    iter 146 10026512146 = 1 ∧ iter 184 90238609313 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10026512146 ↔ P 90238609313 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 183, value 2. -/
theorem cell12_meet : iter 183 10026512146 = iter 183 90238609313 := by
  decide +kernel
/-- Cell 13 at j = 2124: u = 3235 + 2124*16384 = 34802851, B = 20046442258, arrivals 109/204. -/
theorem cell13_arrivals :
    iter 109 20046442258 = 1 ∧ iter 204 180417980321 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 20046442258 ↔ P 180417980321 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 20046442258 ≠ iter k 180417980321 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 2124: u = 11427 + 2124*32768 = 69610659, B = 40095739666, arrivals 186/167. -/
theorem cell14_arrivals :
    iter 186 40095739666 = 1 ∧ iter 167 360861656993 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 40095739666 ↔ P 360861656993 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 40095739666 ≠ iter k 360861656993 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 2124: u = 27811 + 2124*131072 = 278424739, B = 160372649746, arrivals 131/207. -/
theorem cell16_arrivals :
    iter 131 160372649746 = 1 ∧ iter 207 1443353847713 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 160372649746 ↔ P 1443353847713 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 206, value 2. -/
theorem cell16_meet : iter 206 160372649746 = iter 206 1443353847713 := by
  decide +kernel
/-- Cell 17 at j = 2124: u = 224419 + 2124*262144 = 557018275, B = 320842526482, arrivals 151/208. -/
theorem cell17_arrivals :
    iter 151 320842526482 = 1 ∧ iter 208 2887582738337 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 320842526482 ↔ P 2887582738337 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 320842526482 ≠ iter k 2887582738337 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 2124: u = 93347 + 2124*524288 = 1113681059, B = 641480290066, arrivals 209/209. -/
theorem cell18_arrivals :
    iter 209 641480290066 = 1 ∧ iter 209 5773322610593 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 641480290066 ↔ P 5773322610593 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 109, value 1551764. -/
theorem cell18_meet : iter 109 641480290066 = iter 109 5773322610593 := by
  decide +kernel
/-- Cell 28 at j = 2124: u = 409824419 + 2124*452984832 = 962549607587, B = 554428573970194, arrivals 222/138. -/
theorem cell28_arrivals :
    iter 222 554428573970194 = 1 ∧ iter 138 4989857165731745 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 554428573970194 ↔ P 4989857165731745 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 221, value 2. -/
theorem cell28_meet : iter 221 554428573970194 = iter 221 4989857165731745 := by
  decide +kernel
/-- The 9 opposite-parity cells at j = 2124: [0, 2, 4, 5, 6, 11, 13, 14, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 2446930 ≠ iter k 22022369 ∧
    iter k 9791506 ≠ iter k 88123553 ∧
    iter k 39160594 ≠ iter k 352445345 ∧
    iter k 78300946 ≠ iter k 704708513 ∧
    iter k 156655378 ≠ iter k 1409898401 ∧
    iter k 5011828498 ≠ iter k 45106456481 ∧
    iter k 20046442258 ≠ iter k 180417980321 ∧
    iter k 40095739666 ≠ iter k 360861656993 ∧
    iter k 320842526482 ≠ iter k 2887582738337 :=
  ⟨cell0_never_meet k, cell2_never_meet k, cell4_never_meet k, cell5_never_meet k, cell6_never_meet k, cell11_never_meet k, cell13_never_meet k, cell14_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ2124
