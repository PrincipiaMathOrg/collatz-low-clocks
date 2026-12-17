set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 103.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 103, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 103 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 103.  For the 9 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ103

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










/-- Cell 0 at j = 103: u = 0 + 103*2 = 206, B = 118738, arrivals 52/55. -/
theorem cell0_arrivals :
    iter 52 118738 = 1 ∧ iter 55 1068641 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 118738 ↔ P 1068641 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 118738 ≠ iter k 1068641 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 103: u = 1 + 103*4 = 413, B = 237970, arrivals 37/156. -/
theorem cell1_arrivals :
    iter 37 237970 = 1 ∧ iter 156 2141729 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 237970 ↔ P 2141729 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 237970 ≠ iter k 2141729 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 103: u = 7 + 103*8 = 831, B = 478738, arrivals 84/133. -/
theorem cell2_arrivals :
    iter 84 478738 = 1 ∧ iter 133 4308641 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 478738 ↔ P 4308641 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 478738 ≠ iter k 4308641 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 103: u = 11 + 103*16 = 1659, B = 955666, arrivals 93/120. -/
theorem cell3_arrivals :
    iter 93 955666 = 1 ∧ iter 120 8600993 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 955666 ↔ P 8600993 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 955666 ≠ iter k 8600993 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 103: u = 19 + 103*32 = 3315, B = 1909522, arrivals 105/86. -/
theorem cell4_arrivals :
    iter 105 1909522 = 1 ∧ iter 86 17185697 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1909522 ↔ P 17185697 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 1909522 ≠ iter k 17185697 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 103: u = 3 + 103*64 = 6595, B = 3798802, arrivals 95/187. -/
theorem cell5_arrivals :
    iter 95 3798802 = 1 ∧ iter 187 34189217 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3798802 ↔ P 34189217 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 186, value 2. -/
theorem cell5_meet : iter 186 3798802 = iter 186 34189217 := by
  decide +kernel
/-- Cell 6 at j = 103: u = 99 + 103*128 = 13283, B = 7651090, arrivals 161/85. -/
theorem cell6_arrivals :
    iter 161 7651090 = 1 ∧ iter 85 68859809 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7651090 ↔ P 68859809 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 160, value 2. -/
theorem cell6_meet : iter 160 7651090 = iter 160 68859809 := by
  decide +kernel
/-- Cell 7 at j = 103: u = 35 + 103*256 = 26403, B = 15208210, arrivals 162/127. -/
theorem cell7_arrivals :
    iter 162 15208210 = 1 ∧ iter 127 136873889 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15208210 ↔ P 136873889 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 15208210 ≠ iter k 136873889 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 103: u = 419 + 103*512 = 53155, B = 30617362, arrivals 87/163. -/
theorem cell8_arrivals :
    iter 87 30617362 = 1 ∧ iter 163 275556257 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 30617362 ↔ P 275556257 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 162, value 2. -/
theorem cell8_meet : iter 162 30617362 = iter 162 275556257 := by
  decide +kernel
/-- Cell 9 at j = 103: u = 675 + 103*1024 = 106147, B = 61140754, arrivals 61/91. -/
theorem cell9_arrivals :
    iter 61 61140754 = 1 ∧ iter 91 550266785 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 61140754 ↔ P 550266785 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 90, value 2. -/
theorem cell9_meet : iter 90 61140754 = iter 90 550266785 := by
  decide +kernel
/-- Cell 10 at j = 103: u = 163 + 103*2048 = 211107, B = 121597714, arrivals 108/192. -/
theorem cell10_arrivals :
    iter 108 121597714 = 1 ∧ iter 192 1094379425 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 121597714 ↔ P 1094379425 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 191, value 2. -/
theorem cell10_meet : iter 191 121597714 = iter 191 1094379425 := by
  decide +kernel
/-- Cell 11 at j = 103: u = 1187 + 103*4096 = 423075, B = 243691282, arrivals 93/109. -/
theorem cell11_arrivals :
    iter 93 243691282 = 1 ∧ iter 109 2193221537 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 243691282 ↔ P 2193221537 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 108, value 2. -/
theorem cell11_meet : iter 108 243691282 = iter 108 2193221537 := by
  decide +kernel
/-- Cell 12 at j = 103: u = 7331 + 103*8192 = 851107, B = 490237714, arrivals 121/94. -/
theorem cell12_arrivals :
    iter 121 490237714 = 1 ∧ iter 94 4412139425 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 490237714 ↔ P 4412139425 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 490237714 ≠ iter k 4412139425 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 103: u = 3235 + 103*16384 = 1690787, B = 973893394, arrivals 79/130. -/
theorem cell13_arrivals :
    iter 79 973893394 = 1 ∧ iter 130 8765040545 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 973893394 ↔ P 8765040545 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 973893394 ≠ iter k 8765040545 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 103: u = 11427 + 103*32768 = 3386531, B = 1950641938, arrivals 272/188. -/
theorem cell14_arrivals :
    iter 272 1950641938 = 1 ∧ iter 188 17555777441 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1950641938 ↔ P 17555777441 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 271, value 2. -/
theorem cell14_meet : iter 271 1950641938 = iter 271 17555777441 := by
  decide +kernel
/-- Cell 16 at j = 103: u = 27811 + 103*131072 = 13528227, B = 7792258834, arrivals 209/68. -/
theorem cell16_arrivals :
    iter 209 7792258834 = 1 ∧ iter 68 70130329505 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7792258834 ↔ P 70130329505 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 7792258834 ≠ iter k 70130329505 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 103: u = 224419 + 103*262144 = 27225251, B = 15681744658, arrivals 218/218. -/
theorem cell17_arrivals :
    iter 218 15681744658 = 1 ∧ iter 218 141135701921 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15681744658 ↔ P 141135701921 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 70, value 664568. -/
theorem cell17_meet : iter 70 15681744658 = iter 70 141135701921 := by
  decide +kernel
/-- Cell 18 at j = 103: u = 93347 + 103*524288 = 54095011, B = 31158726418, arrivals 173/257. -/
theorem cell18_arrivals :
    iter 173 31158726418 = 1 ∧ iter 257 280428537761 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 31158726418 ↔ P 280428537761 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 256, value 2. -/
theorem cell18_meet : iter 256 31158726418 = iter 256 280428537761 := by
  decide +kernel
/-- Cell 28 at j = 103: u = 409824419 + 103*452984832 = 47067262115, B = 27110742978322, arrivals 132/132. -/
theorem cell28_arrivals :
    iter 132 27110742978322 = 1 ∧ iter 132 243996686804897 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 27110742978322 ↔ P 243996686804897 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 55, value 212520962. -/
theorem cell28_meet : iter 55 27110742978322 = iter 55 243996686804897 := by
  decide +kernel
/-- The 9 opposite-parity cells at j = 103: [0, 1, 2, 3, 4, 7, 12, 13, 16]. -/
theorem never_meet_cells (k : Nat) :
    iter k 118738 ≠ iter k 1068641 ∧
    iter k 237970 ≠ iter k 2141729 ∧
    iter k 478738 ≠ iter k 4308641 ∧
    iter k 955666 ≠ iter k 8600993 ∧
    iter k 1909522 ≠ iter k 17185697 ∧
    iter k 15208210 ≠ iter k 136873889 ∧
    iter k 490237714 ≠ iter k 4412139425 ∧
    iter k 973893394 ≠ iter k 8765040545 ∧
    iter k 7792258834 ≠ iter k 70130329505 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell2_never_meet k, cell3_never_meet k, cell4_never_meet k, cell7_never_meet k, cell12_never_meet k, cell13_never_meet k, cell16_never_meet k⟩

end GuardedOutstandingJ103
