set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2070.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2070, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2070 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2070.  For the 5 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2070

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










/-- Cell 0 at j = 2070: u = 0 + 2070*2 = 4140, B = 2384722, arrivals 69/96. -/
theorem cell0_arrivals :
    iter 69 2384722 = 1 ∧ iter 96 21462497 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2384722 ↔ P 21462497 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 2384722 ≠ iter k 21462497 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 2070: u = 1 + 2070*4 = 8281, B = 4769938, arrivals 173/173. -/
theorem cell1_arrivals :
    iter 173 4769938 = 1 ∧ iter 173 42929441 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4769938 ↔ P 42929441 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 16, value 477533. -/
theorem cell1_meet : iter 16 4769938 = iter 16 42929441 := by
  decide +kernel
/-- Cell 2 at j = 2070: u = 7 + 2070*8 = 16567, B = 9542674, arrivals 71/120. -/
theorem cell2_arrivals :
    iter 71 9542674 = 1 ∧ iter 120 85884065 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9542674 ↔ P 85884065 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 9542674 ≠ iter k 85884065 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 2070: u = 11 + 2070*16 = 33131, B = 19083538, arrivals 148/156. -/
theorem cell3_arrivals :
    iter 148 19083538 = 1 ∧ iter 156 171751841 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19083538 ↔ P 171751841 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 155, value 2. -/
theorem cell3_meet : iter 155 19083538 = iter 155 171751841 := by
  decide +kernel
/-- Cell 4 at j = 2070: u = 19 + 2070*32 = 66259, B = 38165266, arrivals 73/119. -/
theorem cell4_arrivals :
    iter 73 38165266 = 1 ∧ iter 119 343487393 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 38165266 ↔ P 343487393 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 118, value 2. -/
theorem cell4_meet : iter 118 38165266 = iter 118 343487393 := by
  decide +kernel
/-- Cell 5 at j = 2070: u = 3 + 2070*64 = 132483, B = 76310290, arrivals 104/104. -/
theorem cell5_arrivals :
    iter 104 76310290 = 1 ∧ iter 104 686792609 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 76310290 ↔ P 686792609 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 61, value 61325. -/
theorem cell5_meet : iter 61 76310290 = iter 61 686792609 := by
  decide +kernel
/-- Cell 6 at j = 2070: u = 99 + 2070*128 = 265059, B = 152674066, arrivals 124/262. -/
theorem cell6_arrivals :
    iter 124 152674066 = 1 ∧ iter 262 1374066593 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 152674066 ↔ P 1374066593 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 261, value 2. -/
theorem cell6_meet : iter 261 152674066 = iter 261 1374066593 := by
  decide +kernel
/-- Cell 7 at j = 2070: u = 35 + 2070*256 = 529955, B = 305254162, arrivals 171/103. -/
theorem cell7_arrivals :
    iter 171 305254162 = 1 ∧ iter 103 2747287457 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 305254162 ↔ P 2747287457 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 170, value 2. -/
theorem cell7_meet : iter 170 305254162 = iter 170 2747287457 := by
  decide +kernel
/-- Cell 8 at j = 2070: u = 419 + 2070*512 = 1060259, B = 610709266, arrivals 188/188. -/
theorem cell8_arrivals :
    iter 188 610709266 = 1 ∧ iter 188 5496383393 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 610709266 ↔ P 5496383393 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 47, value 408521. -/
theorem cell8_meet : iter 47 610709266 = iter 47 5496383393 := by
  decide +kernel
/-- Cell 9 at j = 2070: u = 675 + 2070*1024 = 2120355, B = 1221324562, arrivals 246/181. -/
theorem cell9_arrivals :
    iter 246 1221324562 = 1 ∧ iter 181 10991921057 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1221324562 ↔ P 10991921057 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 1221324562 ≠ iter k 10991921057 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 2070: u = 163 + 2070*2048 = 4239523, B = 2441965330, arrivals 109/174. -/
theorem cell10_arrivals :
    iter 109 2441965330 = 1 ∧ iter 174 21977687969 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2441965330 ↔ P 21977687969 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 2441965330 ≠ iter k 21977687969 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 2070: u = 1187 + 2070*4096 = 8479907, B = 4884426514, arrivals 129/183. -/
theorem cell11_arrivals :
    iter 129 4884426514 = 1 ∧ iter 183 43959838625 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4884426514 ↔ P 43959838625 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 182, value 2. -/
theorem cell11_meet : iter 182 4884426514 = iter 182 43959838625 := by
  decide +kernel
/-- Cell 12 at j = 2070: u = 7331 + 2070*8192 = 16964771, B = 9771708178, arrivals 108/108. -/
theorem cell12_arrivals :
    iter 108 9771708178 = 1 ∧ iter 108 87945373601 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9771708178 ↔ P 87945373601 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 42, value 7747040. -/
theorem cell12_meet : iter 42 9771708178 = iter 42 87945373601 := by
  decide +kernel
/-- Cell 13 at j = 2070: u = 3235 + 2070*16384 = 33918115, B = 19536834322, arrivals 204/204. -/
theorem cell13_arrivals :
    iter 204 19536834322 = 1 ∧ iter 204 175831508897 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19536834322 ↔ P 175831508897 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 56, value 6202541. -/
theorem cell13_meet : iter 56 19536834322 = iter 56 175831508897 := by
  decide +kernel
/-- Cell 14 at j = 2070: u = 11427 + 2070*32768 = 67841187, B = 39076523794, arrivals 110/194. -/
theorem cell14_arrivals :
    iter 110 39076523794 = 1 ∧ iter 194 351688714145 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 39076523794 ↔ P 351688714145 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 193, value 2. -/
theorem cell14_meet : iter 193 39076523794 = iter 193 351688714145 := by
  decide +kernel
/-- Cell 16 at j = 2070: u = 27811 + 2070*131072 = 271346851, B = 156295786258, arrivals 169/169. -/
theorem cell16_arrivals :
    iter 169 156295786258 = 1 ∧ iter 169 1406662076321 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 156295786258 ↔ P 1406662076321 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 75, value 68996. -/
theorem cell16_meet : iter 75 156295786258 = iter 75 1406662076321 := by
  decide +kernel
/-- Cell 17 at j = 2070: u = 224419 + 2070*262144 = 542862499, B = 312688799506, arrivals 124/200. -/
theorem cell17_arrivals :
    iter 124 312688799506 = 1 ∧ iter 200 2814199195553 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 312688799506 ↔ P 2814199195553 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 199, value 2. -/
theorem cell17_meet : iter 199 312688799506 = iter 199 2814199195553 := by
  decide +kernel
/-- Cell 18 at j = 2070: u = 93347 + 2070*524288 = 1085369507, B = 625172836114, arrivals 125/125. -/
theorem cell18_arrivals :
    iter 125 625172836114 = 1 ∧ iter 125 5626555525025 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 625172836114 ↔ P 5626555525025 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 80, value 6287105. -/
theorem cell18_meet : iter 80 625172836114 = iter 80 5626555525025 := by
  decide +kernel
/-- Cell 28 at j = 2070: u = 409824419 + 2070*452984832 = 938088426659, B = 540338933755666, arrivals 176/241. -/
theorem cell28_arrivals :
    iter 176 540338933755666 = 1 ∧ iter 241 4863050403800993 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 540338933755666 ↔ P 4863050403800993 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 540338933755666 ≠ iter k 4863050403800993 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 5 opposite-parity cells at j = 2070: [0, 2, 9, 10, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 2384722 ≠ iter k 21462497 ∧
    iter k 9542674 ≠ iter k 85884065 ∧
    iter k 1221324562 ≠ iter k 10991921057 ∧
    iter k 2441965330 ≠ iter k 21977687969 ∧
    iter k 540338933755666 ≠ iter k 4863050403800993 :=
  ⟨cell0_never_meet k, cell2_never_meet k, cell9_never_meet k, cell10_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ2070
