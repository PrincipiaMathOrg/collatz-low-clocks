set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2395.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2395, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2395 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2395.  For the 9 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2395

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










/-- Cell 0 at j = 2395: u = 0 + 2395*2 = 4790, B = 2759122, arrivals 93/112. -/
theorem cell0_arrivals :
    iter 93 2759122 = 1 ∧ iter 112 24832097 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2759122 ↔ P 24832097 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 2759122 ≠ iter k 24832097 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 2395: u = 1 + 2395*4 = 9581, B = 5518738, arrivals 59/170. -/
theorem cell1_arrivals :
    iter 59 5518738 = 1 ∧ iter 170 49668641 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5518738 ↔ P 49668641 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 5518738 ≠ iter k 49668641 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 2395: u = 7 + 2395*8 = 19167, B = 11040274, arrivals 68/95. -/
theorem cell2_arrivals :
    iter 68 11040274 = 1 ∧ iter 95 99362465 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11040274 ↔ P 99362465 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 11040274 ≠ iter k 99362465 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 2395: u = 11 + 2395*16 = 38331, B = 22078738, arrivals 172/180. -/
theorem cell3_arrivals :
    iter 172 22078738 = 1 ∧ iter 180 198708641 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 22078738 ↔ P 198708641 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 179, value 2. -/
theorem cell3_meet : iter 179 22078738 = iter 179 198708641 := by
  decide +kernel
/-- Cell 4 at j = 2395: u = 19 + 2395*32 = 76659, B = 44155666, arrivals 116/135. -/
theorem cell4_arrivals :
    iter 116 44155666 = 1 ∧ iter 135 397400993 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 44155666 ↔ P 397400993 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 44155666 ≠ iter k 397400993 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 2395: u = 3 + 2395*64 = 153283, B = 88291090, arrivals 144/98. -/
theorem cell5_arrivals :
    iter 144 88291090 = 1 ∧ iter 98 794619809 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 88291090 ↔ P 794619809 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 143, value 2. -/
theorem cell5_meet : iter 143 88291090 = iter 143 794619809 := by
  decide +kernel
/-- Cell 6 at j = 2395: u = 99 + 2395*128 = 306659, B = 176635666, arrivals 221/175. -/
theorem cell6_arrivals :
    iter 221 176635666 = 1 ∧ iter 175 1589720993 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 176635666 ↔ P 1589720993 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 220, value 2. -/
theorem cell6_meet : iter 220 176635666 = iter 220 1589720993 := by
  decide +kernel
/-- Cell 7 at j = 2395: u = 35 + 2395*256 = 613155, B = 353177362, arrivals 138/73. -/
theorem cell7_arrivals :
    iter 138 353177362 = 1 ∧ iter 73 3178596257 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 353177362 ↔ P 3178596257 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 353177362 ≠ iter k 3178596257 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 2395: u = 419 + 2395*512 = 1226659, B = 706555666, arrivals 101/85. -/
theorem cell8_arrivals :
    iter 101 706555666 = 1 ∧ iter 85 6359000993 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 706555666 ↔ P 6359000993 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 100, value 2. -/
theorem cell8_meet : iter 100 706555666 = iter 100 6359000993 := by
  decide +kernel
/-- Cell 9 at j = 2395: u = 675 + 2395*1024 = 2453155, B = 1413017362, arrivals 75/151. -/
theorem cell9_arrivals :
    iter 75 1413017362 = 1 ∧ iter 151 12717156257 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1413017362 ↔ P 12717156257 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 150, value 2. -/
theorem cell9_meet : iter 150 1413017362 = iter 150 12717156257 := by
  decide +kernel
/-- Cell 10 at j = 2395: u = 163 + 2395*2048 = 4905123, B = 2825350930, arrivals 103/206. -/
theorem cell10_arrivals :
    iter 103 2825350930 = 1 ∧ iter 206 25428158369 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2825350930 ↔ P 25428158369 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 2825350930 ≠ iter k 25428158369 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 2395: u = 1187 + 2395*4096 = 9811107, B = 5651197714, arrivals 123/104. -/
theorem cell11_arrivals :
    iter 123 5651197714 = 1 ∧ iter 104 50860779425 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5651197714 ↔ P 50860779425 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 5651197714 ≠ iter k 50860779425 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 2395: u = 7331 + 2395*8192 = 19627171, B = 11305250578, arrivals 189/181. -/
theorem cell12_arrivals :
    iter 189 11305250578 = 1 ∧ iter 181 101747255201 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11305250578 ↔ P 101747255201 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 188, value 2. -/
theorem cell12_meet : iter 188 11305250578 = iter 188 101747255201 := by
  decide +kernel
/-- Cell 13 at j = 2395: u = 3235 + 2395*16384 = 39242915, B = 22603919122, arrivals 125/204. -/
theorem cell13_arrivals :
    iter 125 22603919122 = 1 ∧ iter 204 203435272097 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 22603919122 ↔ P 203435272097 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 22603919122 ≠ iter k 203435272097 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 2395: u = 11427 + 2395*32768 = 78490787, B = 45210693394, arrivals 221/221. -/
theorem cell14_arrivals :
    iter 221 45210693394 = 1 ∧ iter 221 406896240545 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 45210693394 ↔ P 406896240545 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 64, value 40873715. -/
theorem cell14_meet : iter 64 45210693394 = iter 64 406896240545 := by
  decide +kernel
/-- Cell 16 at j = 2395: u = 27811 + 2395*131072 = 313945251, B = 180832464658, arrivals 109/109. -/
theorem cell16_arrivals :
    iter 109 180832464658 = 1 ∧ iter 109 1627492181921 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 180832464658 ↔ P 1627492181921 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 28, value 358007051. -/
theorem cell16_meet : iter 28 180832464658 = iter 28 1627492181921 := by
  decide +kernel
/-- Cell 17 at j = 2395: u = 224419 + 2395*262144 = 628059299, B = 361762156306, arrivals 194/208. -/
theorem cell17_arrivals :
    iter 194 361762156306 = 1 ∧ iter 208 3255859406753 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 361762156306 ↔ P 3255859406753 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 207, value 2. -/
theorem cell17_meet : iter 207 361762156306 = iter 207 3255859406753 := by
  decide +kernel
/-- Cell 18 at j = 2395: u = 93347 + 2395*524288 = 1255763107, B = 723319549714, arrivals 233/382. -/
theorem cell18_arrivals :
    iter 233 723319549714 = 1 ∧ iter 382 6509875947425 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 723319549714 ↔ P 6509875947425 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 723319549714 ≠ iter k 6509875947425 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 2395: u = 409824419 + 2395*452984832 = 1085308497059, B = 625137694306066, arrivals 230/200. -/
theorem cell28_arrivals :
    iter 230 625137694306066 = 1 ∧ iter 200 5626239248754593 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 625137694306066 ↔ P 5626239248754593 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 229, value 2. -/
theorem cell28_meet : iter 229 625137694306066 = iter 229 5626239248754593 := by
  decide +kernel
/-- The 9 opposite-parity cells at j = 2395: [0, 1, 2, 4, 7, 10, 11, 13, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 2759122 ≠ iter k 24832097 ∧
    iter k 5518738 ≠ iter k 49668641 ∧
    iter k 11040274 ≠ iter k 99362465 ∧
    iter k 44155666 ≠ iter k 397400993 ∧
    iter k 353177362 ≠ iter k 3178596257 ∧
    iter k 2825350930 ≠ iter k 25428158369 ∧
    iter k 5651197714 ≠ iter k 50860779425 ∧
    iter k 22603919122 ≠ iter k 203435272097 ∧
    iter k 723319549714 ≠ iter k 6509875947425 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell2_never_meet k, cell4_never_meet k, cell7_never_meet k, cell10_never_meet k, cell11_never_meet k, cell13_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ2395
