set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3562.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3562, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3562 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3562.  For the 10 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3562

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










/-- Cell 0 at j = 3562: u = 0 + 3562*2 = 7124, B = 4103506, arrivals 84/241. -/
theorem cell0_arrivals :
    iter 84 4103506 = 1 ∧ iter 241 36931553 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4103506 ↔ P 36931553 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 4103506 ≠ iter k 36931553 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 3562: u = 1 + 3562*4 = 14249, B = 8207506, arrivals 77/142. -/
theorem cell1_arrivals :
    iter 77 8207506 = 1 ∧ iter 142 73867553 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8207506 ↔ P 73867553 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 8207506 ≠ iter k 73867553 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 3562: u = 7 + 3562*8 = 28503, B = 16417810, arrivals 86/124. -/
theorem cell2_arrivals :
    iter 86 16417810 = 1 ∧ iter 124 147760289 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16417810 ↔ P 147760289 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 123, value 2. -/
theorem cell2_meet : iter 123 16417810 = iter 123 147760289 := by
  decide +kernel
/-- Cell 3 at j = 3562: u = 11 + 3562*16 = 57003, B = 32833810, arrivals 125/144. -/
theorem cell3_arrivals :
    iter 125 32833810 = 1 ∧ iter 144 295504289 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 32833810 ↔ P 295504289 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 32833810 ≠ iter k 295504289 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 3562: u = 19 + 3562*32 = 114003, B = 65665810, arrivals 218/129. -/
theorem cell4_arrivals :
    iter 218 65665810 = 1 ∧ iter 129 590992289 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 65665810 ↔ P 590992289 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 65665810 ≠ iter k 590992289 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 3562: u = 3 + 3562*64 = 227971, B = 131311378, arrivals 89/146. -/
theorem cell5_arrivals :
    iter 89 131311378 = 1 ∧ iter 146 1181802401 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 131311378 ↔ P 1181802401 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 131311378 ≠ iter k 1181802401 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 3562: u = 99 + 3562*128 = 456035, B = 262676242, arrivals 120/63. -/
theorem cell6_arrivals :
    iter 120 262676242 = 1 ∧ iter 63 2364086177 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 262676242 ↔ P 2364086177 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 262676242 ≠ iter k 2364086177 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 3562: u = 35 + 3562*256 = 911907, B = 525258514, arrivals 121/148. -/
theorem cell7_arrivals :
    iter 121 525258514 = 1 ∧ iter 148 4727326625 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 525258514 ↔ P 4727326625 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 525258514 ≠ iter k 4727326625 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 3562: u = 419 + 3562*512 = 1824163, B = 1050717970, arrivals 100/100. -/
theorem cell8_arrivals :
    iter 100 1050717970 = 1 ∧ iter 100 9456461729 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1050717970 ↔ P 9456461729 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 21, value 266263301. -/
theorem cell8_meet : iter 21 1050717970 = iter 21 9456461729 := by
  decide +kernel
/-- Cell 9 at j = 3562: u = 675 + 3562*1024 = 3648163, B = 2101341970, arrivals 123/123. -/
theorem cell9_arrivals :
    iter 123 2101341970 = 1 ∧ iter 123 18912077729 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2101341970 ↔ P 18912077729 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 37, value 5923379. -/
theorem cell9_meet : iter 37 2101341970 = iter 37 18912077729 := by
  decide +kernel
/-- Cell 10 at j = 3562: u = 163 + 3562*2048 = 7295139, B = 4202000146, arrivals 67/159. -/
theorem cell10_arrivals :
    iter 67 4202000146 = 1 ∧ iter 159 37818001313 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4202000146 ↔ P 37818001313 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 158, value 2. -/
theorem cell10_meet : iter 158 4202000146 = iter 158 37818001313 := by
  decide +kernel
/-- Cell 11 at j = 3562: u = 1187 + 3562*4096 = 14591139, B = 8404496146, arrivals 122/122. -/
theorem cell11_arrivals :
    iter 122 8404496146 = 1 ∧ iter 122 75640465313 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8404496146 ↔ P 75640465313 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 45, value 202391957. -/
theorem cell11_meet : iter 45 8404496146 = iter 45 75640465313 := by
  decide +kernel
/-- Cell 12 at j = 3562: u = 7331 + 3562*8192 = 29187235, B = 16811847442, arrivals 161/126. -/
theorem cell12_arrivals :
    iter 161 16811847442 = 1 ∧ iter 126 151306626977 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16811847442 ↔ P 151306626977 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 16811847442 ≠ iter k 151306626977 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 3562: u = 3235 + 3562*16384 = 58363043, B = 33617112850, arrivals 254/254. -/
theorem cell13_arrivals :
    iter 254 33617112850 = 1 ∧ iter 254 302554015649 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 33617112850 ↔ P 302554015649 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 64, value 1125641. -/
theorem cell13_meet : iter 64 33617112850 = iter 64 302554015649 := by
  decide +kernel
/-- Cell 14 at j = 3562: u = 11427 + 3562*32768 = 116731043, B = 67237080850, arrivals 171/255. -/
theorem cell14_arrivals :
    iter 171 67237080850 = 1 ∧ iter 255 605133727649 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 67237080850 ↔ P 605133727649 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 254, value 2. -/
theorem cell14_meet : iter 254 67237080850 = iter 254 605133727649 := by
  decide +kernel
/-- Cell 16 at j = 3562: u = 27811 + 3562*131072 = 466906275, B = 268938014482, arrivals 257/257. -/
theorem cell16_arrivals :
    iter 257 268938014482 = 1 ∧ iter 257 2420442130337 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 268938014482 ↔ P 2420442130337 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 54, value 12649223. -/
theorem cell16_meet : iter 54 268938014482 = iter 54 2420442130337 := by
  decide +kernel
/-- Cell 17 at j = 3562: u = 224419 + 3562*262144 = 933981347, B = 537973255954, arrivals 109/142. -/
theorem cell17_arrivals :
    iter 109 537973255954 = 1 ∧ iter 142 4841759303585 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 537973255954 ↔ P 4841759303585 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 537973255954 ≠ iter k 4841759303585 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 3562: u = 93347 + 3562*524288 = 1867607203, B = 1075741749010, arrivals 132/259. -/
theorem cell18_arrivals :
    iter 132 1075741749010 = 1 ∧ iter 259 9681675741089 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1075741749010 ↔ P 9681675741089 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 1075741749010 ≠ iter k 9681675741089 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 3562: u = 409824419 + 3562*452984832 = 1613941796003, B = 929630474497810, arrivals 180/172. -/
theorem cell28_arrivals :
    iter 180 929630474497810 = 1 ∧ iter 172 8366674270480289 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 929630474497810 ↔ P 8366674270480289 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 179, value 2. -/
theorem cell28_meet : iter 179 929630474497810 = iter 179 8366674270480289 := by
  decide +kernel
/-- The 10 opposite-parity cells at j = 3562: [0, 1, 3, 4, 5, 6, 7, 12, 17, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 4103506 ≠ iter k 36931553 ∧
    iter k 8207506 ≠ iter k 73867553 ∧
    iter k 32833810 ≠ iter k 295504289 ∧
    iter k 65665810 ≠ iter k 590992289 ∧
    iter k 131311378 ≠ iter k 1181802401 ∧
    iter k 262676242 ≠ iter k 2364086177 ∧
    iter k 525258514 ≠ iter k 4727326625 ∧
    iter k 16811847442 ≠ iter k 151306626977 ∧
    iter k 537973255954 ≠ iter k 4841759303585 ∧
    iter k 1075741749010 ≠ iter k 9681675741089 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell3_never_meet k, cell4_never_meet k, cell5_never_meet k, cell6_never_meet k, cell7_never_meet k, cell12_never_meet k, cell17_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ3562
