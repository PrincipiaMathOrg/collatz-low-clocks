set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 806.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 806, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 806 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 806.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ806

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










/-- Cell 0 at j = 806: u = 0 + 806*2 = 1612, B = 928594, arrivals 93/131. -/
theorem cell0_arrivals :
    iter 93 928594 = 1 ∧ iter 131 8357345 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 928594 ↔ P 8357345 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 130, value 2. -/
theorem cell0_meet : iter 130 928594 = iter 130 8357345 := by
  decide +kernel
/-- Cell 1 at j = 806: u = 1 + 806*4 = 3225, B = 1857682, arrivals 124/94. -/
theorem cell1_arrivals :
    iter 124 1857682 = 1 ∧ iter 94 16719137 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1857682 ↔ P 16719137 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 123, value 2. -/
theorem cell1_meet : iter 123 1857682 = iter 123 16719137 := by
  decide +kernel
/-- Cell 2 at j = 806: u = 7 + 806*8 = 6455, B = 3718162, arrivals 133/133. -/
theorem cell2_arrivals :
    iter 133 3718162 = 1 ∧ iter 133 33463457 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3718162 ↔ P 33463457 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 64, value 125. -/
theorem cell2_meet : iter 64 3718162 = iter 64 33463457 := by
  decide +kernel
/-- Cell 3 at j = 806: u = 11 + 806*16 = 12907, B = 7434514, arrivals 123/123. -/
theorem cell3_arrivals :
    iter 123 7434514 = 1 ∧ iter 123 66910625 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7434514 ↔ P 66910625 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 81, value 1010. -/
theorem cell3_meet : iter 81 7434514 = iter 81 66910625 := by
  decide +kernel
/-- Cell 4 at j = 806: u = 19 + 806*32 = 25811, B = 14867218, arrivals 135/124. -/
theorem cell4_arrivals :
    iter 135 14867218 = 1 ∧ iter 124 133804961 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14867218 ↔ P 133804961 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 14867218 ≠ iter k 133804961 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 806: u = 3 + 806*64 = 51587, B = 29714194, arrivals 98/98. -/
theorem cell5_arrivals :
    iter 98 29714194 = 1 ∧ iter 98 267427745 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 29714194 ↔ P 267427745 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 21, value 2509967. -/
theorem cell5_meet : iter 21 29714194 = iter 21 267427745 := by
  decide +kernel
/-- Cell 6 at j = 806: u = 99 + 806*128 = 103267, B = 59481874, arrivals 126/145. -/
theorem cell6_arrivals :
    iter 126 59481874 = 1 ∧ iter 145 535336865 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 59481874 ↔ P 535336865 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 59481874 ≠ iter k 535336865 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 806: u = 35 + 806*256 = 206371, B = 118869778, arrivals 157/100. -/
theorem cell7_arrivals :
    iter 157 118869778 = 1 ∧ iter 100 1069828001 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 118869778 ↔ P 1069828001 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 118869778 ≠ iter k 1069828001 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 806: u = 419 + 806*512 = 413091, B = 237940498, arrivals 288/128. -/
theorem cell8_arrivals :
    iter 288 237940498 = 1 ∧ iter 128 2141464481 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 237940498 ↔ P 2141464481 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 287, value 2. -/
theorem cell8_meet : iter 287 237940498 = iter 287 2141464481 := by
  decide +kernel
/-- Cell 9 at j = 806: u = 675 + 806*1024 = 826019, B = 475787026, arrivals 102/102. -/
theorem cell9_arrivals :
    iter 102 475787026 = 1 ∧ iter 102 4282083233 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 475787026 ↔ P 4282083233 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 50, value 1074152. -/
theorem cell9_meet : iter 50 475787026 = iter 50 4282083233 := by
  decide +kernel
/-- Cell 10 at j = 806: u = 163 + 806*2048 = 1650851, B = 950890258, arrivals 114/114. -/
theorem cell10_arrivals :
    iter 114 950890258 = 1 ∧ iter 114 8558012321 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 950890258 ↔ P 8558012321 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 39, value 670106. -/
theorem cell10_meet : iter 39 950890258 = iter 39 8558012321 := by
  decide +kernel
/-- Cell 11 at j = 806: u = 1187 + 806*4096 = 3302563, B = 1902276370, arrivals 115/115. -/
theorem cell11_arrivals :
    iter 115 1902276370 = 1 ∧ iter 115 17120487329 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1902276370 ↔ P 17120487329 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 51, value 238592. -/
theorem cell11_meet : iter 51 1902276370 = iter 51 17120487329 := by
  decide +kernel
/-- Cell 12 at j = 806: u = 7331 + 806*8192 = 6610083, B = 3807407890, arrivals 132/132. -/
theorem cell12_arrivals :
    iter 132 3807407890 = 1 ∧ iter 132 34266671009 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3807407890 ↔ P 34266671009 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 73, value 60509. -/
theorem cell12_meet : iter 73 3807407890 = iter 73 34266671009 := by
  decide +kernel
/-- Cell 13 at j = 806: u = 3235 + 806*16384 = 13208739, B = 7608233746, arrivals 133/136. -/
theorem cell13_arrivals :
    iter 133 7608233746 = 1 ∧ iter 136 68474103713 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7608233746 ↔ P 68474103713 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 7608233746 ≠ iter k 68474103713 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 806: u = 11427 + 806*32768 = 26422435, B = 15219322642, arrivals 229/156. -/
theorem cell14_arrivals :
    iter 229 15219322642 = 1 ∧ iter 156 136973903777 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15219322642 ↔ P 136973903777 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 15219322642 ≠ iter k 136973903777 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 806: u = 27811 + 806*131072 = 105671843, B = 60866981650, arrivals 109/166. -/
theorem cell16_arrivals :
    iter 109 60866981650 = 1 ∧ iter 166 547802834849 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 60866981650 ↔ P 547802834849 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 60866981650 ≠ iter k 547802834849 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 806: u = 224419 + 806*262144 = 211512483, B = 121831190290, arrivals 148/137. -/
theorem cell17_arrivals :
    iter 148 121831190290 = 1 ∧ iter 137 1096480712609 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 121831190290 ↔ P 1096480712609 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 121831190290 ≠ iter k 1096480712609 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 806: u = 93347 + 806*524288 = 422669475, B = 243457617682, arrivals 214/214. -/
theorem cell18_arrivals :
    iter 214 243457617682 = 1 ∧ iter 214 2191118559137 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 243457617682 ↔ P 2191118559137 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 208, value 20. -/
theorem cell18_meet : iter 208 243457617682 = iter 208 2191118559137 := by
  decide +kernel
/-- Cell 28 at j = 806: u = 409824419 + 806*452984832 = 365515599011, B = 210536985030418, arrivals 165/257. -/
theorem cell28_arrivals :
    iter 165 210536985030418 = 1 ∧ iter 257 1894832865273761 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 210536985030418 ↔ P 1894832865273761 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 256, value 2. -/
theorem cell28_meet : iter 256 210536985030418 = iter 256 1894832865273761 := by
  decide +kernel
/-- The 7 opposite-parity cells at j = 806: [4, 6, 7, 13, 14, 16, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 14867218 ≠ iter k 133804961 ∧
    iter k 59481874 ≠ iter k 535336865 ∧
    iter k 118869778 ≠ iter k 1069828001 ∧
    iter k 7608233746 ≠ iter k 68474103713 ∧
    iter k 15219322642 ≠ iter k 136973903777 ∧
    iter k 60866981650 ≠ iter k 547802834849 ∧
    iter k 121831190290 ≠ iter k 1096480712609 :=
  ⟨cell4_never_meet k, cell6_never_meet k, cell7_never_meet k, cell13_never_meet k, cell14_never_meet k, cell16_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ806
