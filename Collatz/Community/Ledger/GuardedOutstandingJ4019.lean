set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 4019.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 4019, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 4019 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 4019.  For the 4 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ4019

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










/-- Cell 0 at j = 4019: u = 0 + 4019*2 = 8038, B = 4629970, arrivals 73/127. -/
theorem cell0_arrivals :
    iter 73 4629970 = 1 ∧ iter 127 41669729 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4629970 ↔ P 41669729 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 126, value 2. -/
theorem cell0_meet : iter 126 4629970 = iter 126 41669729 := by
  decide +kernel
/-- Cell 1 at j = 4019: u = 1 + 4019*4 = 16077, B = 9260434, arrivals 63/155. -/
theorem cell1_arrivals :
    iter 63 9260434 = 1 ∧ iter 155 83343905 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9260434 ↔ P 83343905 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 154, value 2. -/
theorem cell1_meet : iter 154 9260434 = iter 154 83343905 := by
  decide +kernel
/-- Cell 2 at j = 4019: u = 7 + 4019*8 = 32159, B = 18523666, arrivals 278/156. -/
theorem cell2_arrivals :
    iter 278 18523666 = 1 ∧ iter 156 166712993 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18523666 ↔ P 166712993 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 277, value 2. -/
theorem cell2_meet : iter 277 18523666 = iter 277 166712993 := by
  decide +kernel
/-- Cell 3 at j = 4019: u = 11 + 4019*16 = 64315, B = 37045522, arrivals 176/157. -/
theorem cell3_arrivals :
    iter 176 37045522 = 1 ∧ iter 157 333409697 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 37045522 ↔ P 333409697 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 37045522 ≠ iter k 333409697 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 4019: u = 19 + 4019*32 = 128627, B = 74089234, arrivals 177/93. -/
theorem cell4_arrivals :
    iter 177 74089234 = 1 ∧ iter 93 666803105 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 74089234 ↔ P 666803105 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 176, value 2. -/
theorem cell4_meet : iter 176 74089234 = iter 176 666803105 := by
  decide +kernel
/-- Cell 5 at j = 4019: u = 3 + 4019*64 = 257219, B = 148158226, arrivals 113/235. -/
theorem cell5_arrivals :
    iter 113 148158226 = 1 ∧ iter 235 1333424033 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 148158226 ↔ P 1333424033 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 234, value 2. -/
theorem cell5_meet : iter 234 148158226 = iter 234 1333424033 := by
  decide +kernel
/-- Cell 6 at j = 4019: u = 99 + 4019*128 = 514531, B = 296369938, arrivals 179/133. -/
theorem cell6_arrivals :
    iter 179 296369938 = 1 ∧ iter 133 2667329441 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 296369938 ↔ P 2667329441 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 178, value 2. -/
theorem cell6_meet : iter 178 296369938 = iter 178 2667329441 := by
  decide +kernel
/-- Cell 7 at j = 4019: u = 35 + 4019*256 = 1028899, B = 592645906, arrivals 80/80. -/
theorem cell7_arrivals :
    iter 80 592645906 = 1 ∧ iter 80 5333813153 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 592645906 ↔ P 5333813153 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 19, value 200243846. -/
theorem cell7_meet : iter 19 592645906 = iter 19 5333813153 := by
  decide +kernel
/-- Cell 8 at j = 4019: u = 419 + 4019*512 = 2058147, B = 1185492754, arrivals 173/211. -/
theorem cell8_arrivals :
    iter 173 1185492754 = 1 ∧ iter 211 10669434785 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1185492754 ↔ P 10669434785 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 210, value 2. -/
theorem cell8_meet : iter 210 1185492754 = iter 210 10669434785 := by
  decide +kernel
/-- Cell 9 at j = 4019: u = 675 + 4019*1024 = 4116131, B = 2370891538, arrivals 98/182. -/
theorem cell9_arrivals :
    iter 98 2370891538 = 1 ∧ iter 182 21338023841 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2370891538 ↔ P 21338023841 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 181, value 2. -/
theorem cell9_meet : iter 181 2370891538 = iter 181 21338023841 := by
  decide +kernel
/-- Cell 10 at j = 4019: u = 163 + 4019*2048 = 8231075, B = 4741099282, arrivals 148/148. -/
theorem cell10_arrivals :
    iter 148 4741099282 = 1 ∧ iter 148 42669893537 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4741099282 ↔ P 42669893537 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 65, value 714383. -/
theorem cell10_meet : iter 65 4741099282 = iter 65 42669893537 := by
  decide +kernel
/-- Cell 11 at j = 4019: u = 1187 + 4019*4096 = 16463011, B = 9482694418, arrivals 119/222. -/
theorem cell11_arrivals :
    iter 119 9482694418 = 1 ∧ iter 222 85344249761 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9482694418 ↔ P 85344249761 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 9482694418 ≠ iter k 85344249761 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 4019: u = 7331 + 4019*8192 = 32930979, B = 18968243986, arrivals 166/177. -/
theorem cell12_arrivals :
    iter 166 18968243986 = 1 ∧ iter 177 170714195873 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18968243986 ↔ P 170714195873 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 18968243986 ≠ iter k 170714195873 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 4019: u = 3235 + 4019*16384 = 65850531, B = 37929905938, arrivals 151/167. -/
theorem cell13_arrivals :
    iter 151 37929905938 = 1 ∧ iter 167 341369153441 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 37929905938 ↔ P 341369153441 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 166, value 2. -/
theorem cell13_meet : iter 166 37929905938 = iter 166 341369153441 := by
  decide +kernel
/-- Cell 14 at j = 4019: u = 11427 + 4019*32768 = 131706019, B = 75862667026, arrivals 198/198. -/
theorem cell14_arrivals :
    iter 198 75862667026 = 1 ∧ iter 198 682764003233 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 75862667026 ↔ P 682764003233 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 49, value 4228886. -/
theorem cell14_meet : iter 49 75862667026 = iter 49 682764003233 := by
  decide +kernel
/-- Cell 16 at j = 4019: u = 27811 + 4019*131072 = 526806179, B = 303440359186, arrivals 162/170. -/
theorem cell16_arrivals :
    iter 162 303440359186 = 1 ∧ iter 170 2730963232673 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 303440359186 ↔ P 2730963232673 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 169, value 2. -/
theorem cell16_meet : iter 169 303440359186 = iter 169 2730963232673 := by
  decide +kernel
/-- Cell 17 at j = 4019: u = 224419 + 4019*262144 = 1053781155, B = 606977945362, arrivals 155/171. -/
theorem cell17_arrivals :
    iter 155 606977945362 = 1 ∧ iter 171 5462801508257 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 606977945362 ↔ P 5462801508257 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 170, value 2. -/
theorem cell17_meet : iter 170 606977945362 = iter 170 5462801508257 := by
  decide +kernel
/-- Cell 18 at j = 4019: u = 93347 + 4019*524288 = 2107206819, B = 1213751127826, arrivals 110/267. -/
theorem cell18_arrivals :
    iter 110 1213751127826 = 1 ∧ iter 267 10923760150433 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1213751127826 ↔ P 10923760150433 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 1213751127826 ≠ iter k 10923760150433 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 4019: u = 409824419 + 4019*452984832 = 1820955864227, B = 1048870577794834, arrivals 245/245. -/
theorem cell28_arrivals :
    iter 245 1048870577794834 = 1 ∧ iter 245 9439835200153505 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1048870577794834 ↔ P 9439835200153505 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 80, value 1172006255. -/
theorem cell28_meet : iter 80 1048870577794834 = iter 80 9439835200153505 := by
  decide +kernel
/-- The 4 opposite-parity cells at j = 4019: [3, 11, 12, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 37045522 ≠ iter k 333409697 ∧
    iter k 9482694418 ≠ iter k 85344249761 ∧
    iter k 18968243986 ≠ iter k 170714195873 ∧
    iter k 1213751127826 ≠ iter k 10923760150433 :=
  ⟨cell3_never_meet k, cell11_never_meet k, cell12_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ4019
