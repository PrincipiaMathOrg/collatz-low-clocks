set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 4160.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 4160, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 4160 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 4160.  For the 11 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ4160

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










/-- Cell 0 at j = 4160: u = 0 + 4160*2 = 8320, B = 4792402, arrivals 81/81. -/
theorem cell0_arrivals :
    iter 81 4792402 = 1 ∧ iter 81 43131617 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4792402 ↔ P 43131617 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 50, value 10820. -/
theorem cell0_meet : iter 50 4792402 = iter 50 43131617 := by
  decide +kernel
/-- Cell 1 at j = 4160: u = 1 + 4160*4 = 16641, B = 9585298, arrivals 101/101. -/
theorem cell1_arrivals :
    iter 101 9585298 = 1 ∧ iter 101 86267681 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9585298 ↔ P 86267681 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 76, value 4628. -/
theorem cell1_meet : iter 76 9585298 = iter 76 86267681 := by
  decide +kernel
/-- Cell 2 at j = 4160: u = 7 + 4160*8 = 33287, B = 19173394, arrivals 83/148. -/
theorem cell2_arrivals :
    iter 83 19173394 = 1 ∧ iter 148 172560545 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19173394 ↔ P 172560545 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 19173394 ≠ iter k 172560545 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 4160: u = 11 + 4160*16 = 66571, B = 38344978, arrivals 195/84. -/
theorem cell3_arrivals :
    iter 195 38344978 = 1 ∧ iter 84 345104801 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 38344978 ↔ P 345104801 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 38344978 ≠ iter k 345104801 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 4160: u = 19 + 4160*32 = 133139, B = 76688146, arrivals 74/177. -/
theorem cell4_arrivals :
    iter 74 76688146 = 1 ∧ iter 177 690193313 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 76688146 ↔ P 690193313 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 76688146 ≠ iter k 690193313 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 4160: u = 3 + 4160*64 = 266243, B = 153356050, arrivals 86/86. -/
theorem cell5_arrivals :
    iter 86 153356050 = 1 ∧ iter 86 1380204449 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 153356050 ↔ P 1380204449 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 19, value 17272037. -/
theorem cell5_meet : iter 19 153356050 = iter 19 1380204449 := by
  decide +kernel
/-- Cell 6 at j = 4160: u = 99 + 4160*128 = 532579, B = 306765586, arrivals 152/87. -/
theorem cell6_arrivals :
    iter 152 306765586 = 1 ∧ iter 87 2760890273 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 306765586 ↔ P 2760890273 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 306765586 ≠ iter k 2760890273 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 4160: u = 35 + 4160*256 = 1064995, B = 613437202, arrivals 72/72. -/
theorem cell7_arrivals :
    iter 72 613437202 = 1 ∧ iter 72 5520934817 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 613437202 ↔ P 5520934817 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 61412987. -/
theorem cell7_meet : iter 16 613437202 = iter 16 5520934817 := by
  decide +kernel
/-- Cell 8 at j = 4160: u = 419 + 4160*512 = 2130339, B = 1227075346, arrivals 200/200. -/
theorem cell8_arrivals :
    iter 200 1227075346 = 1 ∧ iter 200 11043678113 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1227075346 ↔ P 11043678113 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 18, value 92134568. -/
theorem cell8_meet : iter 18 1227075346 = iter 18 11043678113 := by
  decide +kernel
/-- Cell 9 at j = 4160: u = 675 + 4160*1024 = 4260515, B = 2454056722, arrivals 90/163. -/
theorem cell9_arrivals :
    iter 90 2454056722 = 1 ∧ iter 163 22086510497 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2454056722 ↔ P 22086510497 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 2454056722 ≠ iter k 22086510497 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 4160: u = 163 + 4160*2048 = 8519843, B = 4907429650, arrivals 91/210. -/
theorem cell10_arrivals :
    iter 91 4907429650 = 1 ∧ iter 210 44166866849 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4907429650 ↔ P 44166866849 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 4907429650 ≠ iter k 44166866849 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 4160: u = 1187 + 4160*4096 = 17040547, B = 9815355154, arrivals 76/249. -/
theorem cell11_arrivals :
    iter 76 9815355154 = 1 ∧ iter 249 88338196385 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9815355154 ↔ P 88338196385 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 9815355154 ≠ iter k 88338196385 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 4160: u = 7331 + 4160*8192 = 34086051, B = 19633565458, arrivals 101/158. -/
theorem cell12_arrivals :
    iter 101 19633565458 = 1 ∧ iter 158 176702089121 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19633565458 ↔ P 176702089121 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 19633565458 ≠ iter k 176702089121 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 4160: u = 3235 + 4160*16384 = 68160675, B = 39260548882, arrivals 113/148. -/
theorem cell13_arrivals :
    iter 113 39260548882 = 1 ∧ iter 148 353344939937 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 39260548882 ↔ P 353344939937 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 39260548882 ≠ iter k 353344939937 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 4160: u = 11427 + 4160*32768 = 136326307, B = 78523952914, arrivals 114/179. -/
theorem cell14_arrivals :
    iter 114 78523952914 = 1 ∧ iter 179 706715576225 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 78523952914 ↔ P 706715576225 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 78523952914 ≠ iter k 706715576225 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 4160: u = 27811 + 4160*131072 = 545287331, B = 314085502738, arrivals 170/254. -/
theorem cell16_arrivals :
    iter 170 314085502738 = 1 ∧ iter 254 2826769524641 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 314085502738 ↔ P 2826769524641 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 253, value 2. -/
theorem cell16_meet : iter 253 314085502738 = iter 253 2826769524641 := by
  decide +kernel
/-- Cell 17 at j = 4160: u = 224419 + 4160*262144 = 1090743459, B = 628268232466, arrivals 98/236. -/
theorem cell17_arrivals :
    iter 98 628268232466 = 1 ∧ iter 236 5654414092193 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 628268232466 ↔ P 5654414092193 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 235, value 2. -/
theorem cell17_meet : iter 235 628268232466 = iter 235 5654414092193 := by
  decide +kernel
/-- Cell 18 at j = 4160: u = 93347 + 4160*524288 = 2181131427, B = 1256331702034, arrivals 191/267. -/
theorem cell18_arrivals :
    iter 191 1256331702034 = 1 ∧ iter 267 11306985318305 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1256331702034 ↔ P 11306985318305 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 266, value 2. -/
theorem cell18_meet : iter 266 1256331702034 = iter 266 11306985318305 := by
  decide +kernel
/-- Cell 28 at j = 4160: u = 409824419 + 4160*452984832 = 1884826725539, B = 1085660193910546, arrivals 207/256. -/
theorem cell28_arrivals :
    iter 207 1085660193910546 = 1 ∧ iter 256 9770941745194913 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1085660193910546 ↔ P 9770941745194913 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 1085660193910546 ≠ iter k 9770941745194913 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 11 opposite-parity cells at j = 4160: [2, 3, 4, 6, 9, 10, 11, 12, 13, 14, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 19173394 ≠ iter k 172560545 ∧
    iter k 38344978 ≠ iter k 345104801 ∧
    iter k 76688146 ≠ iter k 690193313 ∧
    iter k 306765586 ≠ iter k 2760890273 ∧
    iter k 2454056722 ≠ iter k 22086510497 ∧
    iter k 4907429650 ≠ iter k 44166866849 ∧
    iter k 9815355154 ≠ iter k 88338196385 ∧
    iter k 19633565458 ≠ iter k 176702089121 ∧
    iter k 39260548882 ≠ iter k 353344939937 ∧
    iter k 78523952914 ≠ iter k 706715576225 ∧
    iter k 1085660193910546 ≠ iter k 9770941745194913 :=
  ⟨cell2_never_meet k, cell3_never_meet k, cell4_never_meet k, cell6_never_meet k, cell9_never_meet k, cell10_never_meet k, cell11_never_meet k, cell12_never_meet k, cell13_never_meet k, cell14_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ4160
