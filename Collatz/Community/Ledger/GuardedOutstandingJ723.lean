set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 723.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 723, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 723 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 723.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ723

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










/-- Cell 0 at j = 723: u = 0 + 723*2 = 1446, B = 832978, arrivals 107/180. -/
theorem cell0_arrivals :
    iter 107 832978 = 1 ∧ iter 180 7496801 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 832978 ↔ P 7496801 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 832978 ≠ iter k 7496801 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 723: u = 1 + 723*4 = 2893, B = 1666450, arrivals 92/92. -/
theorem cell1_arrivals :
    iter 92 1666450 = 1 ∧ iter 92 14998049 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1666450 ↔ P 14998049 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 23, value 35192. -/
theorem cell1_meet : iter 23 1666450 = iter 23 14998049 := by
  decide +kernel
/-- Cell 2 at j = 723: u = 7 + 723*8 = 5791, B = 3335698, arrivals 93/93. -/
theorem cell2_arrivals :
    iter 93 3335698 = 1 ∧ iter 93 30021281 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3335698 ↔ P 30021281 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 82, value 227. -/
theorem cell2_meet : iter 82 3335698 = iter 82 30021281 := by
  decide +kernel
/-- Cell 3 at j = 723: u = 11 + 723*16 = 11579, B = 6669586, arrivals 94/110. -/
theorem cell3_arrivals :
    iter 94 6669586 = 1 ∧ iter 110 60026273 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6669586 ↔ P 60026273 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 109, value 2. -/
theorem cell3_meet : iter 109 6669586 = iter 109 60026273 := by
  decide +kernel
/-- Cell 4 at j = 723: u = 19 + 723*32 = 23155, B = 13337362, arrivals 95/165. -/
theorem cell4_arrivals :
    iter 95 13337362 = 1 ∧ iter 165 120036257 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13337362 ↔ P 120036257 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 164, value 2. -/
theorem cell4_meet : iter 164 13337362 = iter 164 120036257 := by
  decide +kernel
/-- Cell 5 at j = 723: u = 3 + 723*64 = 46275, B = 26654482, arrivals 150/128. -/
theorem cell5_arrivals :
    iter 150 26654482 = 1 ∧ iter 128 239890337 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 26654482 ↔ P 239890337 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 149, value 2. -/
theorem cell5_meet : iter 149 26654482 = iter 149 239890337 := by
  decide +kernel
/-- Cell 6 at j = 723: u = 99 + 723*128 = 92643, B = 53362450, arrivals 129/83. -/
theorem cell6_arrivals :
    iter 129 53362450 = 1 ∧ iter 83 480262049 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 53362450 ↔ P 480262049 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 128, value 2. -/
theorem cell6_meet : iter 128 53362450 = iter 128 480262049 := by
  decide +kernel
/-- Cell 7 at j = 723: u = 35 + 723*256 = 185123, B = 106630930, arrivals 130/130. -/
theorem cell7_arrivals :
    iter 130 106630930 = 1 ∧ iter 130 959678369 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 106630930 ↔ P 959678369 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 19, value 36028577. -/
theorem cell7_meet : iter 19 106630930 = iter 19 959678369 := by
  decide +kernel
/-- Cell 8 at j = 723: u = 419 + 723*512 = 370595, B = 213462802, arrivals 123/99. -/
theorem cell8_arrivals :
    iter 123 213462802 = 1 ∧ iter 99 1921165217 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 213462802 ↔ P 1921165217 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 122, value 2. -/
theorem cell8_meet : iter 122 213462802 = iter 122 1921165217 := by
  decide +kernel
/-- Cell 9 at j = 723: u = 675 + 723*1024 = 741027, B = 426831634, arrivals 151/151. -/
theorem cell9_arrivals :
    iter 151 426831634 = 1 ∧ iter 151 3841484705 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 426831634 ↔ P 3841484705 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 33, value 237665. -/
theorem cell9_meet : iter 33 426831634 = iter 33 3841484705 := by
  decide +kernel
/-- Cell 10 at j = 723: u = 163 + 723*2048 = 1480867, B = 852979474, arrivals 217/101. -/
theorem cell10_arrivals :
    iter 217 852979474 = 1 ∧ iter 101 7676815265 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 852979474 ↔ P 7676815265 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 216, value 2. -/
theorem cell10_meet : iter 216 852979474 = iter 216 7676815265 := by
  decide +kernel
/-- Cell 11 at j = 723: u = 1187 + 723*4096 = 2962595, B = 1706454802, arrivals 88/191. -/
theorem cell11_arrivals :
    iter 88 1706454802 = 1 ∧ iter 191 15358093217 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1706454802 ↔ P 15358093217 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 1706454802 ≠ iter k 15358093217 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 723: u = 7331 + 723*8192 = 5930147, B = 3415764754, arrivals 103/154. -/
theorem cell12_arrivals :
    iter 103 3415764754 = 1 ∧ iter 154 30741882785 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3415764754 ↔ P 30741882785 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 3415764754 ≠ iter k 30741882785 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 723: u = 3235 + 723*16384 = 11848867, B = 6824947474, arrivals 93/120. -/
theorem cell13_arrivals :
    iter 93 6824947474 = 1 ∧ iter 120 61424527265 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6824947474 ↔ P 61424527265 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 6824947474 ≠ iter k 61424527265 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 723: u = 11427 + 723*32768 = 23702691, B = 13652750098, arrivals 194/286. -/
theorem cell14_arrivals :
    iter 194 13652750098 = 1 ∧ iter 286 122874750881 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13652750098 ↔ P 122874750881 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 285, value 2. -/
theorem cell14_meet : iter 285 13652750098 = iter 285 122874750881 := by
  decide +kernel
/-- Cell 16 at j = 723: u = 27811 + 723*131072 = 94792867, B = 54600691474, arrivals 96/96. -/
theorem cell16_arrivals :
    iter 96 54600691474 = 1 ∧ iter 96 491406223265 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 54600691474 ↔ P 491406223265 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 30, value 243218072. -/
theorem cell16_meet : iter 30 54600691474 = iter 30 491406223265 := by
  decide +kernel
/-- Cell 17 at j = 723: u = 224419 + 723*262144 = 189754531, B = 109298609938, arrivals 108/162. -/
theorem cell17_arrivals :
    iter 108 109298609938 = 1 ∧ iter 162 983687489441 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 109298609938 ↔ P 983687489441 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 161, value 2. -/
theorem cell17_meet : iter 161 109298609938 = iter 161 983687489441 := by
  decide +kernel
/-- Cell 18 at j = 723: u = 93347 + 723*524288 = 379153571, B = 218392456978, arrivals 98/141. -/
theorem cell18_arrivals :
    iter 98 218392456978 = 1 ∧ iter 141 1965532112801 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 218392456978 ↔ P 1965532112801 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 218392456978 ≠ iter k 1965532112801 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 723: u = 409824419 + 723*452984832 = 327917857955, B = 188880686182162, arrivals 306/295. -/
theorem cell28_arrivals :
    iter 306 188880686182162 = 1 ∧ iter 295 1699926175639457 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 188880686182162 ↔ P 1699926175639457 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 188880686182162 ≠ iter k 1699926175639457 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 6 opposite-parity cells at j = 723: [0, 11, 12, 13, 18, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 832978 ≠ iter k 7496801 ∧
    iter k 1706454802 ≠ iter k 15358093217 ∧
    iter k 3415764754 ≠ iter k 30741882785 ∧
    iter k 6824947474 ≠ iter k 61424527265 ∧
    iter k 218392456978 ≠ iter k 1965532112801 ∧
    iter k 188880686182162 ≠ iter k 1699926175639457 :=
  ⟨cell0_never_meet k, cell11_never_meet k, cell12_never_meet k, cell13_never_meet k, cell18_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ723
