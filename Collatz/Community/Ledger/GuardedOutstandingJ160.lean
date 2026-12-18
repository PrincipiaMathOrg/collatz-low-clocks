set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 160.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 160, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 160 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 160.  For the 9 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ160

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










/-- Cell 0 at j = 160: u = 0 + 160*2 = 320, B = 184402, arrivals 70/154. -/
theorem cell0_arrivals :
    iter 70 184402 = 1 ∧ iter 154 1659617 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 184402 ↔ P 1659617 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 153, value 2. -/
theorem cell0_meet : iter 153 184402 = iter 153 1659617 := by
  decide +kernel
/-- Cell 1 at j = 160: u = 1 + 160*4 = 641, B = 369298, arrivals 44/79. -/
theorem cell1_arrivals :
    iter 44 369298 = 1 ∧ iter 79 3323681 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 369298 ↔ P 3323681 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 369298 ≠ iter k 3323681 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 160: u = 7 + 160*8 = 1287, B = 741394, arrivals 80/80. -/
theorem cell2_arrivals :
    iter 80 741394 = 1 ∧ iter 80 6672545 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 741394 ↔ P 6672545 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 70, value 11. -/
theorem cell2_meet : iter 70 741394 = iter 70 6672545 := by
  decide +kernel
/-- Cell 3 at j = 160: u = 11 + 160*16 = 2571, B = 1480978, arrivals 111/92. -/
theorem cell3_arrivals :
    iter 111 1480978 = 1 ∧ iter 92 13328801 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1480978 ↔ P 13328801 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 1480978 ≠ iter k 13328801 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 160: u = 19 + 160*32 = 5139, B = 2960146, arrivals 82/101. -/
theorem cell4_arrivals :
    iter 82 2960146 = 1 ∧ iter 101 26641313 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2960146 ↔ P 26641313 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 2960146 ≠ iter k 26641313 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 160: u = 3 + 160*64 = 10243, B = 5900050, arrivals 102/113. -/
theorem cell5_arrivals :
    iter 102 5900050 = 1 ∧ iter 113 53100449 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5900050 ↔ P 53100449 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 5900050 ≠ iter k 53100449 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 160: u = 99 + 160*128 = 20579, B = 11853586, arrivals 168/195. -/
theorem cell6_arrivals :
    iter 168 11853586 = 1 ∧ iter 195 106682273 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11853586 ↔ P 106682273 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 11853586 ≠ iter k 106682273 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 160: u = 35 + 160*256 = 40995, B = 23613202, arrivals 77/77. -/
theorem cell7_arrivals :
    iter 77 23613202 = 1 ∧ iter 77 212518817 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 23613202 ↔ P 212518817 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 2363987. -/
theorem cell7_meet : iter 16 23613202 = iter 16 212518817 := by
  decide +kernel
/-- Cell 8 at j = 160: u = 419 + 160*512 = 82339, B = 47427346, arrivals 100/100. -/
theorem cell8_arrivals :
    iter 100 47427346 = 1 ∧ iter 100 426846113 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 47427346 ↔ P 426846113 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 18, value 3561068. -/
theorem cell8_meet : iter 18 47427346 = iter 18 426846113 := by
  decide +kernel
/-- Cell 9 at j = 160: u = 675 + 160*1024 = 164515, B = 94760722, arrivals 90/117. -/
theorem cell9_arrivals :
    iter 90 94760722 = 1 ∧ iter 117 852846497 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 94760722 ↔ P 852846497 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 94760722 ≠ iter k 852846497 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 160: u = 163 + 160*2048 = 327843, B = 188837650, arrivals 53/210. -/
theorem cell10_arrivals :
    iter 53 188837650 = 1 ∧ iter 210 1699538849 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 188837650 ↔ P 1699538849 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 188837650 ≠ iter k 1699538849 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 160: u = 1187 + 160*4096 = 656547, B = 378171154, arrivals 165/89. -/
theorem cell11_arrivals :
    iter 165 378171154 = 1 ∧ iter 89 3403540385 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 378171154 ↔ P 3403540385 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 164, value 2. -/
theorem cell11_meet : iter 164 378171154 = iter 164 3403540385 := by
  decide +kernel
/-- Cell 12 at j = 160: u = 7331 + 160*8192 = 1318051, B = 759197458, arrivals 90/109. -/
theorem cell12_arrivals :
    iter 90 759197458 = 1 ∧ iter 109 6832777121 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 759197458 ↔ P 6832777121 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 759197458 ≠ iter k 6832777121 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 160: u = 3235 + 160*16384 = 2624675, B = 1511812882, arrivals 105/232. -/
theorem cell13_arrivals :
    iter 105 1511812882 = 1 ∧ iter 232 13606315937 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1511812882 ↔ P 13606315937 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 1511812882 ≠ iter k 13606315937 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 160: u = 11427 + 160*32768 = 5254307, B = 3026480914, arrivals 168/84. -/
theorem cell14_arrivals :
    iter 168 3026480914 = 1 ∧ iter 84 27238328225 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3026480914 ↔ P 27238328225 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 167, value 2. -/
theorem cell14_meet : iter 167 3026480914 = iter 167 27238328225 := by
  decide +kernel
/-- Cell 16 at j = 160: u = 27811 + 160*131072 = 20999331, B = 12095614738, arrivals 140/140. -/
theorem cell16_arrivals :
    iter 140 12095614738 = 1 ∧ iter 140 108860532641 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12095614738 ↔ P 108860532641 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 59, value 12960362. -/
theorem cell16_meet : iter 59 12095614738 = iter 59 108860532641 := by
  decide +kernel
/-- Cell 17 at j = 160: u = 224419 + 160*262144 = 42167459, B = 24288456466, arrivals 125/109. -/
theorem cell17_arrivals :
    iter 125 24288456466 = 1 ∧ iter 109 218596108193 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 24288456466 ↔ P 218596108193 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 124, value 2. -/
theorem cell17_meet : iter 124 24288456466 = iter 124 218596108193 := by
  decide +kernel
/-- Cell 18 at j = 160: u = 93347 + 160*524288 = 83979427, B = 48372150034, arrivals 142/210. -/
theorem cell18_arrivals :
    iter 142 48372150034 = 1 ∧ iter 210 435349350305 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 48372150034 ↔ P 435349350305 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 209, value 2. -/
theorem cell18_meet : iter 209 48372150034 = iter 209 435349350305 := by
  decide +kernel
/-- Cell 28 at j = 160: u = 409824419 + 160*452984832 = 72887397539, B = 41983140982546, arrivals 231/231. -/
theorem cell28_arrivals :
    iter 231 41983140982546 = 1 ∧ iter 231 377848268842913 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 41983140982546 ↔ P 377848268842913 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 44, value 8321089871. -/
theorem cell28_meet : iter 44 41983140982546 = iter 44 377848268842913 := by
  decide +kernel
/-- The 9 opposite-parity cells at j = 160: [1, 3, 4, 5, 6, 9, 10, 12, 13]. -/
theorem never_meet_cells (k : Nat) :
    iter k 369298 ≠ iter k 3323681 ∧
    iter k 1480978 ≠ iter k 13328801 ∧
    iter k 2960146 ≠ iter k 26641313 ∧
    iter k 5900050 ≠ iter k 53100449 ∧
    iter k 11853586 ≠ iter k 106682273 ∧
    iter k 94760722 ≠ iter k 852846497 ∧
    iter k 188837650 ≠ iter k 1699538849 ∧
    iter k 759197458 ≠ iter k 6832777121 ∧
    iter k 1511812882 ≠ iter k 13606315937 :=
  ⟨cell1_never_meet k, cell3_never_meet k, cell4_never_meet k, cell5_never_meet k, cell6_never_meet k, cell9_never_meet k, cell10_never_meet k, cell12_never_meet k, cell13_never_meet k⟩

end GuardedOutstandingJ160
