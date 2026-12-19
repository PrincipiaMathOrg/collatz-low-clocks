set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 437.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 437, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 437 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 437.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ437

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










/-- Cell 0 at j = 437: u = 0 + 437*2 = 874, B = 503506, arrivals 119/100. -/
theorem cell0_arrivals :
    iter 119 503506 = 1 ∧ iter 100 4531553 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 503506 ↔ P 4531553 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 503506 ≠ iter k 4531553 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 437: u = 1 + 437*4 = 1749, B = 1007506, arrivals 128/128. -/
theorem cell1_arrivals :
    iter 128 1007506 = 1 ∧ iter 128 9067553 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1007506 ↔ P 9067553 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 40, value 86267. -/
theorem cell1_meet : iter 40 1007506 = iter 40 9067553 := by
  decide +kernel
/-- Cell 2 at j = 437: u = 7 + 437*8 = 3503, B = 2017810, arrivals 129/167. -/
theorem cell2_arrivals :
    iter 129 2017810 = 1 ∧ iter 167 18160289 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2017810 ↔ P 18160289 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 166, value 2. -/
theorem cell2_meet : iter 166 2017810 = iter 166 18160289 := by
  decide +kernel
/-- Cell 3 at j = 437: u = 11 + 437*16 = 7003, B = 4033810, arrivals 122/92. -/
theorem cell3_arrivals :
    iter 122 4033810 = 1 ∧ iter 92 36304289 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4033810 ↔ P 36304289 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 121, value 2. -/
theorem cell3_meet : iter 121 4033810 = iter 121 36304289 := by
  decide +kernel
/-- Cell 4 at j = 437: u = 19 + 437*32 = 14003, B = 8065810, arrivals 150/169. -/
theorem cell4_arrivals :
    iter 150 8065810 = 1 ∧ iter 169 72592289 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8065810 ↔ P 72592289 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 8065810 ≠ iter k 72592289 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 437: u = 3 + 437*64 = 27971, B = 16111378, arrivals 170/105. -/
theorem cell5_arrivals :
    iter 170 16111378 = 1 ∧ iter 105 145002401 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16111378 ↔ P 145002401 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 16111378 ≠ iter k 145002401 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 437: u = 99 + 437*128 = 56035, B = 32276242, arrivals 133/133. -/
theorem cell6_arrivals :
    iter 133 32276242 = 1 ∧ iter 133 290486177 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 32276242 ↔ P 290486177 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 68, value 147725. -/
theorem cell6_meet : iter 68 32276242 = iter 68 290486177 := by
  decide +kernel
/-- Cell 7 at j = 437: u = 35 + 437*256 = 111907, B = 64458514, arrivals 99/69. -/
theorem cell7_arrivals :
    iter 99 64458514 = 1 ∧ iter 69 580126625 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 64458514 ↔ P 580126625 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 98, value 2. -/
theorem cell7_meet : iter 98 64458514 = iter 98 580126625 := by
  decide +kernel
/-- Cell 8 at j = 437: u = 419 + 437*512 = 224163, B = 129117970, arrivals 97/97. -/
theorem cell8_arrivals :
    iter 97 129117970 = 1 ∧ iter 97 1162061729 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 129117970 ↔ P 1162061729 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 26, value 27607412. -/
theorem cell8_meet : iter 26 129117970 = iter 26 1162061729 := by
  decide +kernel
/-- Cell 9 at j = 437: u = 675 + 437*1024 = 448163, B = 258141970, arrivals 174/174. -/
theorem cell9_arrivals :
    iter 174 258141970 = 1 ∧ iter 174 2323277729 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 258141970 ↔ P 2323277729 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 24, value 8176997. -/
theorem cell9_meet : iter 24 258141970 = iter 24 2323277729 := by
  decide +kernel
/-- Cell 10 at j = 437: u = 163 + 437*2048 = 895139, B = 515600146, arrivals 110/110. -/
theorem cell10_arrivals :
    iter 110 515600146 = 1 ∧ iter 110 4640401313 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 515600146 ↔ P 4640401313 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 47, value 3104093. -/
theorem cell10_meet : iter 47 515600146 = iter 47 4640401313 := by
  decide +kernel
/-- Cell 11 at j = 437: u = 1187 + 437*4096 = 1791139, B = 1031696146, arrivals 138/138. -/
theorem cell11_arrivals :
    iter 138 1031696146 = 1 ∧ iter 138 9285265313 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1031696146 ↔ P 9285265313 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 28, value 18382709. -/
theorem cell11_meet : iter 28 1031696146 = iter 28 9285265313 := by
  decide +kernel
/-- Cell 12 at j = 437: u = 7331 + 437*8192 = 3587235, B = 2066247442, arrivals 101/131. -/
theorem cell12_arrivals :
    iter 101 2066247442 = 1 ∧ iter 131 18596226977 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2066247442 ↔ P 18596226977 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 130, value 2. -/
theorem cell12_meet : iter 130 2066247442 = iter 130 18596226977 := by
  decide +kernel
/-- Cell 13 at j = 437: u = 3235 + 437*16384 = 7163043, B = 4125912850, arrivals 178/243. -/
theorem cell13_arrivals :
    iter 178 4125912850 = 1 ∧ iter 243 37133215649 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4125912850 ↔ P 37133215649 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 4125912850 ≠ iter k 37133215649 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 437: u = 11427 + 437*32768 = 14331043, B = 8254680850, arrivals 141/171. -/
theorem cell14_arrivals :
    iter 141 8254680850 = 1 ∧ iter 171 74292127649 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8254680850 ↔ P 74292127649 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 170, value 2. -/
theorem cell14_meet : iter 170 8254680850 = iter 170 74292127649 := by
  decide +kernel
/-- Cell 16 at j = 437: u = 27811 + 437*131072 = 57306275, B = 33008414482, arrivals 135/143. -/
theorem cell16_arrivals :
    iter 135 33008414482 = 1 ∧ iter 143 297075730337 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 33008414482 ↔ P 297075730337 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 142, value 2. -/
theorem cell16_meet : iter 142 33008414482 = iter 142 297075730337 := by
  decide +kernel
/-- Cell 17 at j = 437: u = 224419 + 437*262144 = 114781347, B = 66114055954, arrivals 109/144. -/
theorem cell17_arrivals :
    iter 109 66114055954 = 1 ∧ iter 144 595026503585 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 66114055954 ↔ P 595026503585 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 66114055954 ≠ iter k 595026503585 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 437: u = 93347 + 437*524288 = 229207203, B = 132023349010, arrivals 118/202. -/
theorem cell18_arrivals :
    iter 118 132023349010 = 1 ∧ iter 202 1188210141089 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 132023349010 ↔ P 1188210141089 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 201, value 2. -/
theorem cell18_meet : iter 201 132023349010 = iter 201 1188210141089 := by
  decide +kernel
/-- Cell 28 at j = 437: u = 409824419 + 437*452984832 = 198364196003, B = 114257776897810, arrivals 142/169. -/
theorem cell28_arrivals :
    iter 142 114257776897810 = 1 ∧ iter 169 1028319992080289 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 114257776897810 ↔ P 1028319992080289 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 114257776897810 ≠ iter k 1028319992080289 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 6 opposite-parity cells at j = 437: [0, 4, 5, 13, 17, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 503506 ≠ iter k 4531553 ∧
    iter k 8065810 ≠ iter k 72592289 ∧
    iter k 16111378 ≠ iter k 145002401 ∧
    iter k 4125912850 ≠ iter k 37133215649 ∧
    iter k 66114055954 ≠ iter k 595026503585 ∧
    iter k 114257776897810 ≠ iter k 1028319992080289 :=
  ⟨cell0_never_meet k, cell4_never_meet k, cell5_never_meet k, cell13_never_meet k, cell17_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ437
