set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1304.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1304, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1304 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1304.  For the 4 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1304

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










/-- Cell 0 at j = 1304: u = 0 + 1304*2 = 2608, B = 1502290, arrivals 165/165. -/
theorem cell0_arrivals :
    iter 165 1502290 = 1 ∧ iter 165 13520609 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1502290 ↔ P 13520609 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 58, value 86933. -/
theorem cell0_meet : iter 58 1502290 = iter 58 13520609 := by
  decide +kernel
/-- Cell 1 at j = 1304: u = 1 + 1304*4 = 5217, B = 3005074, arrivals 109/109. -/
theorem cell1_arrivals :
    iter 109 3005074 = 1 ∧ iter 109 27045665 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3005074 ↔ P 27045665 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 53, value 7634. -/
theorem cell1_meet : iter 53 3005074 = iter 53 27045665 := by
  decide +kernel
/-- Cell 2 at j = 1304: u = 7 + 1304*8 = 10439, B = 6012946, arrivals 64/78. -/
theorem cell2_arrivals :
    iter 64 6012946 = 1 ∧ iter 78 54116513 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6012946 ↔ P 54116513 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 77, value 2. -/
theorem cell2_meet : iter 77 6012946 = iter 77 54116513 := by
  decide +kernel
/-- Cell 3 at j = 1304: u = 11 + 1304*16 = 20875, B = 12024082, arrivals 84/187. -/
theorem cell3_arrivals :
    iter 84 12024082 = 1 ∧ iter 187 108216737 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12024082 ↔ P 108216737 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 12024082 ≠ iter k 108216737 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 1304: u = 19 + 1304*32 = 41747, B = 24046354, arrivals 96/96. -/
theorem cell4_arrivals :
    iter 96 24046354 = 1 ∧ iter 96 216417185 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 24046354 ↔ P 216417185 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 21, value 2031203. -/
theorem cell4_meet : iter 21 24046354 = iter 21 216417185 := by
  decide +kernel
/-- Cell 5 at j = 1304: u = 3 + 1304*64 = 83459, B = 48072466, arrivals 227/170. -/
theorem cell5_arrivals :
    iter 227 48072466 = 1 ∧ iter 170 432652193 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 48072466 ↔ P 432652193 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 48072466 ≠ iter k 432652193 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 1304: u = 99 + 1304*128 = 167011, B = 96198418, arrivals 198/68. -/
theorem cell6_arrivals :
    iter 198 96198418 = 1 ∧ iter 68 865785761 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 96198418 ↔ P 865785761 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 197, value 2. -/
theorem cell6_meet : iter 197 96198418 = iter 197 865785761 := by
  decide +kernel
/-- Cell 7 at j = 1304: u = 35 + 1304*256 = 333859, B = 192302866, arrivals 153/153. -/
theorem cell7_arrivals :
    iter 153 192302866 = 1 ∧ iter 153 1730725793 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 192302866 ↔ P 1730725793 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 19252001. -/
theorem cell7_meet : iter 16 192302866 = iter 16 1730725793 := by
  decide +kernel
/-- Cell 8 at j = 1304: u = 419 + 1304*512 = 668067, B = 384806674, arrivals 84/84. -/
theorem cell8_arrivals :
    iter 84 384806674 = 1 ∧ iter 84 3463260065 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 384806674 ↔ P 3463260065 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 18, value 28893089. -/
theorem cell8_meet : iter 18 384806674 = iter 18 3463260065 := by
  decide +kernel
/-- Cell 9 at j = 1304: u = 675 + 1304*1024 = 1335971, B = 769519378, arrivals 90/90. -/
theorem cell9_arrivals :
    iter 90 769519378 = 1 ∧ iter 90 6925674401 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 769519378 ↔ P 6925674401 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 25, value 12187784. -/
theorem cell9_meet : iter 25 769519378 = iter 25 6925674401 := by
  decide +kernel
/-- Cell 10 at j = 1304: u = 163 + 1304*2048 = 2670755, B = 1538354962, arrivals 140/221. -/
theorem cell10_arrivals :
    iter 140 1538354962 = 1 ∧ iter 221 13845194657 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1538354962 ↔ P 13845194657 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 1538354962 ≠ iter k 13845194657 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 1304: u = 1187 + 1304*4096 = 5342371, B = 3077205778, arrivals 119/119. -/
theorem cell11_arrivals :
    iter 119 3077205778 = 1 ∧ iter 119 27694852001 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3077205778 ↔ P 27694852001 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 56, value 12062. -/
theorem cell11_meet : iter 56 3077205778 = iter 56 27694852001 := by
  decide +kernel
/-- Cell 12 at j = 1304: u = 7331 + 1304*8192 = 10689699, B = 6157266706, arrivals 177/93. -/
theorem cell12_arrivals :
    iter 177 6157266706 = 1 ∧ iter 93 55415400353 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6157266706 ↔ P 55415400353 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 176, value 2. -/
theorem cell12_meet : iter 176 6157266706 = iter 176 55415400353 := by
  decide +kernel
/-- Cell 13 at j = 1304: u = 3235 + 1304*16384 = 21367971, B = 12307951378, arrivals 224/224. -/
theorem cell13_arrivals :
    iter 224 12307951378 = 1 ∧ iter 224 110771562401 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12307951378 ↔ P 110771562401 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 71, value 782399. -/
theorem cell13_meet : iter 71 12307951378 = iter 71 110771562401 := by
  decide +kernel
/-- Cell 14 at j = 1304: u = 11427 + 1304*32768 = 42740899, B = 24618757906, arrivals 122/122. -/
theorem cell14_arrivals :
    iter 122 24618757906 = 1 ∧ iter 122 221568821153 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 24618757906 ↔ P 221568821153 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 67, value 103043. -/
theorem cell14_meet : iter 67 24618757906 = iter 67 221568821153 := by
  decide +kernel
/-- Cell 16 at j = 1304: u = 27811 + 1304*131072 = 170945699, B = 98464722706, arrivals 143/143. -/
theorem cell16_arrivals :
    iter 143 98464722706 = 1 ∧ iter 143 886182504353 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 98464722706 ↔ P 886182504353 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 62, value 1465337. -/
theorem cell16_meet : iter 62 98464722706 = iter 62 886182504353 := by
  decide +kernel
/-- Cell 17 at j = 1304: u = 224419 + 1304*262144 = 342060195, B = 197026672402, arrivals 98/209. -/
theorem cell17_arrivals :
    iter 98 197026672402 = 1 ∧ iter 209 1773240051617 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 197026672402 ↔ P 1773240051617 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 197026672402 ≠ iter k 1773240051617 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 1304: u = 93347 + 1304*524288 = 683764899, B = 393848581906, arrivals 183/145. -/
theorem cell18_arrivals :
    iter 183 393848581906 = 1 ∧ iter 145 3544637237153 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 393848581906 ↔ P 3544637237153 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 182, value 2. -/
theorem cell18_meet : iter 182 393848581906 = iter 182 3544637237153 := by
  decide +kernel
/-- Cell 28 at j = 1304: u = 409824419 + 1304*452984832 = 591102045347, B = 340474778119954, arrivals 215/215. -/
theorem cell28_arrivals :
    iter 215 340474778119954 = 1 ∧ iter 215 3064273003079585 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 340474778119954 ↔ P 3064273003079585 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 45, value 101223532622. -/
theorem cell28_meet : iter 45 340474778119954 = iter 45 3064273003079585 := by
  decide +kernel
/-- The 4 opposite-parity cells at j = 1304: [3, 5, 10, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 12024082 ≠ iter k 108216737 ∧
    iter k 48072466 ≠ iter k 432652193 ∧
    iter k 1538354962 ≠ iter k 13845194657 ∧
    iter k 197026672402 ≠ iter k 1773240051617 :=
  ⟨cell3_never_meet k, cell5_never_meet k, cell10_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ1304
