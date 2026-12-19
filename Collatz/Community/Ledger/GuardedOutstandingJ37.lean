set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 37.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 37, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 37 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 37.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ37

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










/-- Cell 0 at j = 37: u = 0 + 37*2 = 74, B = 42706, arrivals 36/125. -/
theorem cell0_arrivals :
    iter 36 42706 = 1 ∧ iter 125 384353 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 42706 ↔ P 384353 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 42706 ≠ iter k 384353 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 37: u = 1 + 37*4 = 149, B = 85906, arrivals 37/69. -/
theorem cell1_arrivals :
    iter 37 85906 = 1 ∧ iter 69 773153 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 85906 ↔ P 773153 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 68, value 2. -/
theorem cell1_meet : iter 68 85906 = iter 68 773153 := by
  decide +kernel
/-- Cell 2 at j = 37: u = 7 + 37*8 = 303, B = 174610, arrivals 54/192. -/
theorem cell2_arrivals :
    iter 54 174610 = 1 ∧ iter 192 1571489 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 174610 ↔ P 1571489 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 191, value 2. -/
theorem cell2_meet : iter 191 174610 = iter 191 1571489 := by
  decide +kernel
/-- Cell 3 at j = 37: u = 11 + 37*16 = 603, B = 347410, arrivals 136/136. -/
theorem cell3_arrivals :
    iter 136 347410 = 1 ∧ iter 136 3126689 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 347410 ↔ P 3126689 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 34, value 23510. -/
theorem cell3_meet : iter 34 347410 = iter 34 3126689 := by
  decide +kernel
/-- Cell 4 at j = 37: u = 19 + 37*32 = 1203, B = 693010, arrivals 102/121. -/
theorem cell4_arrivals :
    iter 102 693010 = 1 ∧ iter 121 6237089 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 693010 ↔ P 6237089 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 693010 ≠ iter k 6237089 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 37: u = 3 + 37*64 = 2371, B = 1365778, arrivals 168/130. -/
theorem cell5_arrivals :
    iter 168 1365778 = 1 ∧ iter 130 12292001 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1365778 ↔ P 12292001 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 167, value 2. -/
theorem cell5_meet : iter 167 1365778 = iter 167 12292001 := by
  decide +kernel
/-- Cell 6 at j = 37: u = 99 + 37*128 = 4835, B = 2785042, arrivals 123/123. -/
theorem cell6_arrivals :
    iter 123 2785042 = 1 ∧ iter 123 25065377 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2785042 ↔ P 25065377 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 24, value 793982. -/
theorem cell6_meet : iter 24 2785042 = iter 24 25065377 := by
  decide +kernel
/-- Cell 7 at j = 37: u = 35 + 37*256 = 9507, B = 5476114, arrivals 78/78. -/
theorem cell7_arrivals :
    iter 78 5476114 = 1 ∧ iter 78 49285025 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5476114 ↔ P 49285025 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 62, value 245. -/
theorem cell7_meet : iter 62 5476114 = iter 62 49285025 := by
  decide +kernel
/-- Cell 8 at j = 37: u = 419 + 37*512 = 19363, B = 11153170, arrivals 133/133. -/
theorem cell8_arrivals :
    iter 133 11153170 = 1 ∧ iter 133 100378529 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11153170 ↔ P 100378529 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 64, value 125. -/
theorem cell8_meet : iter 64 11153170 = iter 64 100378529 := by
  decide +kernel
/-- Cell 9 at j = 37: u = 675 + 37*1024 = 38563, B = 22212370, arrivals 96/302. -/
theorem cell9_arrivals :
    iter 96 22212370 = 1 ∧ iter 302 199911329 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 22212370 ↔ P 199911329 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 301, value 2. -/
theorem cell9_meet : iter 301 22212370 = iter 301 199911329 := by
  decide +kernel
/-- Cell 10 at j = 37: u = 163 + 37*2048 = 75939, B = 43740946, arrivals 146/130. -/
theorem cell10_arrivals :
    iter 146 43740946 = 1 ∧ iter 130 393668513 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 43740946 ↔ P 393668513 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 145, value 2. -/
theorem cell10_meet : iter 145 43740946 = iter 145 393668513 := by
  decide +kernel
/-- Cell 11 at j = 37: u = 1187 + 37*4096 = 152739, B = 87977746, arrivals 117/117. -/
theorem cell11_arrivals :
    iter 117 87977746 = 1 ∧ iter 117 791799713 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 87977746 ↔ P 791799713 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 42, value 1883225. -/
theorem cell11_meet : iter 42 87977746 = iter 42 791799713 := by
  decide +kernel
/-- Cell 12 at j = 37: u = 7331 + 37*8192 = 310435, B = 178810642, arrivals 64/221. -/
theorem cell12_arrivals :
    iter 64 178810642 = 1 ∧ iter 221 1609295777 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 178810642 ↔ P 1609295777 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 178810642 ≠ iter k 1609295777 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 37: u = 3235 + 37*16384 = 609443, B = 351039250, arrivals 176/103. -/
theorem cell13_arrivals :
    iter 176 351039250 = 1 ∧ iter 103 3159353249 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 351039250 ↔ P 3159353249 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 351039250 ≠ iter k 3159353249 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 37: u = 11427 + 37*32768 = 1223843, B = 704933650, arrivals 82/120. -/
theorem cell14_arrivals :
    iter 82 704933650 = 1 ∧ iter 120 6344402849 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 704933650 ↔ P 6344402849 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 119, value 2. -/
theorem cell14_meet : iter 119 704933650 = iter 119 6344402849 := by
  decide +kernel
/-- Cell 16 at j = 37: u = 27811 + 37*131072 = 4877475, B = 2809425682, arrivals 168/122. -/
theorem cell16_arrivals :
    iter 168 2809425682 = 1 ∧ iter 122 25284831137 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2809425682 ↔ P 25284831137 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 167, value 2. -/
theorem cell16_meet : iter 167 2809425682 = iter 167 25284831137 := by
  decide +kernel
/-- Cell 17 at j = 37: u = 224419 + 37*262144 = 9923747, B = 5716078354, arrivals 104/134. -/
theorem cell17_arrivals :
    iter 104 5716078354 = 1 ∧ iter 134 51444705185 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5716078354 ↔ P 51444705185 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 133, value 2. -/
theorem cell17_meet : iter 133 5716078354 = iter 133 51444705185 := by
  decide +kernel
/-- Cell 18 at j = 37: u = 93347 + 37*524288 = 19492003, B = 11227393810, arrivals 108/265. -/
theorem cell18_arrivals :
    iter 108 11227393810 = 1 ∧ iter 265 101046544289 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11227393810 ↔ P 101046544289 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 11227393810 ≠ iter k 101046544289 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 37: u = 409824419 + 37*452984832 = 17170263203, B = 9890071605010, arrivals 213/194. -/
theorem cell28_arrivals :
    iter 213 9890071605010 = 1 ∧ iter 194 89010644445089 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9890071605010 ↔ P 89010644445089 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 9890071605010 ≠ iter k 89010644445089 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 6 opposite-parity cells at j = 37: [0, 4, 12, 13, 18, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 42706 ≠ iter k 384353 ∧
    iter k 693010 ≠ iter k 6237089 ∧
    iter k 178810642 ≠ iter k 1609295777 ∧
    iter k 351039250 ≠ iter k 3159353249 ∧
    iter k 11227393810 ≠ iter k 101046544289 ∧
    iter k 9890071605010 ≠ iter k 89010644445089 :=
  ⟨cell0_never_meet k, cell4_never_meet k, cell12_never_meet k, cell13_never_meet k, cell18_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ37
