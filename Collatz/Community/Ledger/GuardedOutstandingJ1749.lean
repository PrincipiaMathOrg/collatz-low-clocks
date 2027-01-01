set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1749.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1749, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1749 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1749.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1749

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










/-- Cell 0 at j = 1749: u = 0 + 1749*2 = 3498, B = 2014930, arrivals 67/67. -/
theorem cell0_arrivals :
    iter 67 2014930 = 1 ∧ iter 67 18134369 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2014930 ↔ P 18134369 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 51, value 6824. -/
theorem cell0_meet : iter 51 2014930 = iter 51 18134369 := by
  decide +kernel
/-- Cell 1 at j = 1749: u = 1 + 1749*4 = 6997, B = 4030354, arrivals 65/141. -/
theorem cell1_arrivals :
    iter 65 4030354 = 1 ∧ iter 141 36273185 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4030354 ↔ P 36273185 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 140, value 2. -/
theorem cell1_meet : iter 140 4030354 = iter 140 36273185 := by
  decide +kernel
/-- Cell 2 at j = 1749: u = 7 + 1749*8 = 13999, B = 8063506, arrivals 96/96. -/
theorem cell2_arrivals :
    iter 96 8063506 = 1 ∧ iter 96 72571553 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8063506 ↔ P 72571553 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 43, value 86303. -/
theorem cell2_meet : iter 43 8063506 = iter 43 72571553 := by
  decide +kernel
/-- Cell 3 at j = 1749: u = 11 + 1749*16 = 27995, B = 16125202, arrivals 208/67. -/
theorem cell3_arrivals :
    iter 208 16125202 = 1 ∧ iter 67 145126817 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16125202 ↔ P 145126817 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 16125202 ≠ iter k 145126817 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 1749: u = 19 + 1749*32 = 55987, B = 32248594, arrivals 68/133. -/
theorem cell4_arrivals :
    iter 68 32248594 = 1 ∧ iter 133 290237345 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 32248594 ↔ P 290237345 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 32248594 ≠ iter k 290237345 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 1749: u = 3 + 1749*64 = 111939, B = 64476946, arrivals 191/72. -/
theorem cell5_arrivals :
    iter 191 64476946 = 1 ∧ iter 72 580292513 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 64476946 ↔ P 580292513 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 64476946 ≠ iter k 580292513 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 1749: u = 99 + 1749*128 = 223971, B = 129007378, arrivals 211/211. -/
theorem cell6_arrivals :
    iter 211 129007378 = 1 ∧ iter 211 1161066401 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 129007378 ↔ P 1161066401 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 93, value 9353. -/
theorem cell6_meet : iter 93 129007378 = iter 93 1161066401 := by
  decide +kernel
/-- Cell 7 at j = 1749: u = 35 + 1749*256 = 447779, B = 257920786, arrivals 120/109. -/
theorem cell7_arrivals :
    iter 120 257920786 = 1 ∧ iter 109 2321287073 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 257920786 ↔ P 2321287073 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 257920786 ≠ iter k 2321287073 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 1749: u = 419 + 1749*512 = 895907, B = 516042514, arrivals 221/137. -/
theorem cell8_arrivals :
    iter 221 516042514 = 1 ∧ iter 137 4644382625 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 516042514 ↔ P 4644382625 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 220, value 2. -/
theorem cell8_meet : iter 220 516042514 = iter 220 4644382625 := by
  decide +kernel
/-- Cell 9 at j = 1749: u = 675 + 1749*1024 = 1791651, B = 1031991058, arrivals 168/168. -/
theorem cell9_arrivals :
    iter 168 1031991058 = 1 ∧ iter 168 9287919521 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1031991058 ↔ P 9287919521 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 23, value 21793142. -/
theorem cell9_meet : iter 23 1031991058 = iter 23 9287919521 := by
  decide +kernel
/-- Cell 10 at j = 1749: u = 163 + 1749*2048 = 3582115, B = 2063298322, arrivals 139/123. -/
theorem cell10_arrivals :
    iter 139 2063298322 = 1 ∧ iter 123 18569684897 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2063298322 ↔ P 18569684897 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 138, value 2. -/
theorem cell10_meet : iter 138 2063298322 = iter 138 18569684897 := by
  decide +kernel
/-- Cell 11 at j = 1749: u = 1187 + 1749*4096 = 7165091, B = 4127092498, arrivals 140/102. -/
theorem cell11_arrivals :
    iter 140 4127092498 = 1 ∧ iter 102 37143832481 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4127092498 ↔ P 37143832481 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 139, value 2. -/
theorem cell11_meet : iter 139 4127092498 = iter 139 37143832481 := by
  decide +kernel
/-- Cell 12 at j = 1749: u = 7331 + 1749*8192 = 14335139, B = 8257040146, arrivals 106/244. -/
theorem cell12_arrivals :
    iter 106 8257040146 = 1 ∧ iter 244 74313361313 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8257040146 ↔ P 74313361313 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 243, value 2. -/
theorem cell12_meet : iter 243 8257040146 = iter 243 74313361313 := by
  decide +kernel
/-- Cell 13 at j = 1749: u = 3235 + 1749*16384 = 28658851, B = 16507498258, arrivals 115/115. -/
theorem cell13_arrivals :
    iter 115 16507498258 = 1 ∧ iter 115 148567484321 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16507498258 ↔ P 148567484321 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 52, value 1035218. -/
theorem cell13_meet : iter 52 16507498258 = iter 52 148567484321 := by
  decide +kernel
/-- Cell 14 at j = 1749: u = 11427 + 1749*32768 = 57322659, B = 33017851666, arrivals 173/303. -/
theorem cell14_arrivals :
    iter 173 33017851666 = 1 ∧ iter 303 297160664993 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 33017851666 ↔ P 297160664993 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 302, value 2. -/
theorem cell14_meet : iter 302 33017851666 = iter 302 297160664993 := by
  decide +kernel
/-- Cell 16 at j = 1749: u = 27811 + 1749*131072 = 229272739, B = 132061097746, arrivals 107/145. -/
theorem cell16_arrivals :
    iter 107 132061097746 = 1 ∧ iter 145 1188549879713 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 132061097746 ↔ P 1188549879713 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 144, value 2. -/
theorem cell16_meet : iter 144 132061097746 = iter 144 1188549879713 := by
  decide +kernel
/-- Cell 17 at j = 1749: u = 224419 + 1749*262144 = 458714275, B = 264219422482, arrivals 222/176. -/
theorem cell17_arrivals :
    iter 222 264219422482 = 1 ∧ iter 176 2377974802337 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 264219422482 ↔ P 2377974802337 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 221, value 2. -/
theorem cell17_meet : iter 221 264219422482 = iter 221 2377974802337 := by
  decide +kernel
/-- Cell 18 at j = 1749: u = 93347 + 1749*524288 = 917073059, B = 528234082066, arrivals 131/166. -/
theorem cell18_arrivals :
    iter 131 528234082066 = 1 ∧ iter 166 4754106738593 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 528234082066 ↔ P 4754106738593 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 528234082066 ≠ iter k 4754106738593 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 1749: u = 409824419 + 1749*452984832 = 792680295587, B = 456583850258194, arrivals 182/255. -/
theorem cell28_arrivals :
    iter 182 456583850258194 = 1 ∧ iter 255 4109254652323745 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 456583850258194 ↔ P 4109254652323745 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 456583850258194 ≠ iter k 4109254652323745 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 6 opposite-parity cells at j = 1749: [3, 4, 5, 7, 18, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 16125202 ≠ iter k 145126817 ∧
    iter k 32248594 ≠ iter k 290237345 ∧
    iter k 64476946 ≠ iter k 580292513 ∧
    iter k 257920786 ≠ iter k 2321287073 ∧
    iter k 528234082066 ≠ iter k 4754106738593 ∧
    iter k 456583850258194 ≠ iter k 4109254652323745 :=
  ⟨cell3_never_meet k, cell4_never_meet k, cell5_never_meet k, cell7_never_meet k, cell18_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ1749
