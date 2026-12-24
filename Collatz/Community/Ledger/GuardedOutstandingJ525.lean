set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 525.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 525, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 525 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 525.  For the 9 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ525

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










/-- Cell 0 at j = 525: u = 0 + 525*2 = 1050, B = 604882, arrivals 124/124. -/
theorem cell0_arrivals :
    iter 124 604882 = 1 ∧ iter 124 5443937 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 604882 ↔ P 5443937 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 32, value 18188. -/
theorem cell0_meet : iter 32 604882 = iter 32 5443937 := by
  decide +kernel
/-- Cell 1 at j = 525: u = 1 + 525*4 = 2101, B = 1210258, arrivals 125/236. -/
theorem cell1_arrivals :
    iter 125 1210258 = 1 ∧ iter 236 10892321 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1210258 ↔ P 10892321 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 1210258 ≠ iter k 10892321 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 525: u = 7 + 525*8 = 4207, B = 2423314, arrivals 69/107. -/
theorem cell2_arrivals :
    iter 69 2423314 = 1 ∧ iter 107 21809825 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2423314 ↔ P 21809825 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 106, value 2. -/
theorem cell2_meet : iter 106 2423314 = iter 106 21809825 := by
  decide +kernel
/-- Cell 3 at j = 525: u = 11 + 525*16 = 8411, B = 4844818, arrivals 154/146. -/
theorem cell3_arrivals :
    iter 154 4844818 = 1 ∧ iter 146 43603361 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4844818 ↔ P 43603361 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 153, value 2. -/
theorem cell3_meet : iter 153 4844818 = iter 153 43603361 := by
  decide +kernel
/-- Cell 4 at j = 525: u = 19 + 525*32 = 16819, B = 9687826, arrivals 136/155. -/
theorem cell4_arrivals :
    iter 136 9687826 = 1 ∧ iter 155 87190433 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9687826 ↔ P 87190433 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 9687826 ≠ iter k 87190433 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 525: u = 3 + 525*64 = 33603, B = 19355410, arrivals 91/156. -/
theorem cell5_arrivals :
    iter 91 19355410 = 1 ∧ iter 156 174198689 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19355410 ↔ P 174198689 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 19355410 ≠ iter k 174198689 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 525: u = 99 + 525*128 = 67299, B = 38764306, arrivals 157/157. -/
theorem cell6_arrivals :
    iter 157 38764306 = 1 ∧ iter 157 348878753 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 38764306 ↔ P 348878753 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 66, value 974. -/
theorem cell6_meet : iter 66 38764306 = iter 66 348878753 := by
  decide +kernel
/-- Cell 7 at j = 525: u = 35 + 525*256 = 134435, B = 77434642, arrivals 120/104. -/
theorem cell7_arrivals :
    iter 120 77434642 = 1 ∧ iter 104 696911777 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 77434642 ↔ P 696911777 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 119, value 2. -/
theorem cell7_meet : iter 119 77434642 = iter 119 696911777 := by
  decide +kernel
/-- Cell 8 at j = 525: u = 419 + 525*512 = 269219, B = 155070226, arrivals 140/159. -/
theorem cell8_arrivals :
    iter 140 155070226 = 1 ∧ iter 159 1395632033 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 155070226 ↔ P 1395632033 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 155070226 ≠ iter k 1395632033 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 525: u = 675 + 525*1024 = 538275, B = 310046482, arrivals 84/198. -/
theorem cell9_arrivals :
    iter 84 310046482 = 1 ∧ iter 198 2790418337 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 310046482 ↔ P 2790418337 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 197, value 2. -/
theorem cell9_meet : iter 197 310046482 = iter 197 2790418337 := by
  decide +kernel
/-- Cell 10 at j = 525: u = 163 + 525*2048 = 1075363, B = 619409170, arrivals 88/245. -/
theorem cell10_arrivals :
    iter 88 619409170 = 1 ∧ iter 245 5574682529 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 619409170 ↔ P 5574682529 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 619409170 ≠ iter k 5574682529 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 525: u = 1187 + 525*4096 = 2151587, B = 1239314194, arrivals 246/246. -/
theorem cell11_arrivals :
    iter 246 1239314194 = 1 ∧ iter 246 11153827745 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1239314194 ↔ P 11153827745 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 77, value 897356. -/
theorem cell11_meet : iter 77 1239314194 = iter 77 11153827745 := by
  decide +kernel
/-- Cell 12 at j = 525: u = 7331 + 525*8192 = 4308131, B = 2481483538, arrivals 125/117. -/
theorem cell12_arrivals :
    iter 125 2481483538 = 1 ∧ iter 117 22333351841 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2481483538 ↔ P 22333351841 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 124, value 2. -/
theorem cell12_meet : iter 124 2481483538 = iter 124 22333351841 := by
  decide +kernel
/-- Cell 13 at j = 525: u = 3235 + 525*16384 = 8604835, B = 4956385042, arrivals 91/126. -/
theorem cell13_arrivals :
    iter 91 4956385042 = 1 ∧ iter 126 44607465377 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4956385042 ↔ P 44607465377 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 4956385042 ≠ iter k 44607465377 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 525: u = 11427 + 525*32768 = 17214627, B = 9915625234, arrivals 127/287. -/
theorem cell14_arrivals :
    iter 127 9915625234 = 1 ∧ iter 287 89240627105 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9915625234 ↔ P 89240627105 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 286, value 2. -/
theorem cell14_meet : iter 286 9915625234 = iter 286 89240627105 := by
  decide +kernel
/-- Cell 16 at j = 525: u = 27811 + 525*131072 = 68840611, B = 39652192018, arrivals 148/205. -/
theorem cell16_arrivals :
    iter 148 39652192018 = 1 ∧ iter 205 356869728161 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 39652192018 ↔ P 356869728161 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 39652192018 ≠ iter k 356869728161 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 525: u = 224419 + 525*262144 = 137850019, B = 79401611026, arrivals 149/160. -/
theorem cell17_arrivals :
    iter 149 79401611026 = 1 ∧ iter 160 714614499233 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 79401611026 ↔ P 714614499233 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 79401611026 ≠ iter k 714614499233 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 525: u = 93347 + 525*524288 = 275344547, B = 158598459154, arrivals 150/229. -/
theorem cell18_arrivals :
    iter 150 158598459154 = 1 ∧ iter 229 1427386132385 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 158598459154 ↔ P 1427386132385 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 158598459154 ≠ iter k 1427386132385 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 525: u = 409824419 + 525*452984832 = 238226861219, B = 137218672062226, arrivals 258/250. -/
theorem cell28_arrivals :
    iter 258 137218672062226 = 1 ∧ iter 250 1234968048560033 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 137218672062226 ↔ P 1234968048560033 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 257, value 2. -/
theorem cell28_meet : iter 257 137218672062226 = iter 257 1234968048560033 := by
  decide +kernel
/-- The 9 opposite-parity cells at j = 525: [1, 4, 5, 8, 10, 13, 16, 17, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 1210258 ≠ iter k 10892321 ∧
    iter k 9687826 ≠ iter k 87190433 ∧
    iter k 19355410 ≠ iter k 174198689 ∧
    iter k 155070226 ≠ iter k 1395632033 ∧
    iter k 619409170 ≠ iter k 5574682529 ∧
    iter k 4956385042 ≠ iter k 44607465377 ∧
    iter k 39652192018 ≠ iter k 356869728161 ∧
    iter k 79401611026 ≠ iter k 714614499233 ∧
    iter k 158598459154 ≠ iter k 1427386132385 :=
  ⟨cell1_never_meet k, cell4_never_meet k, cell5_never_meet k, cell8_never_meet k, cell10_never_meet k, cell13_never_meet k, cell16_never_meet k, cell17_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ525
