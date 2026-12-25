set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2726.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2726, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2726 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2726.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2726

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










/-- Cell 0 at j = 2726: u = 0 + 2726*2 = 5452, B = 3140434, arrivals 155/90. -/
theorem cell0_arrivals :
    iter 155 3140434 = 1 ∧ iter 90 28263905 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3140434 ↔ P 28263905 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 3140434 ≠ iter k 28263905 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 2726: u = 1 + 2726*4 = 10905, B = 6281362, arrivals 72/194. -/
theorem cell1_arrivals :
    iter 72 6281362 = 1 ∧ iter 194 56532257 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6281362 ↔ P 56532257 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 193, value 2. -/
theorem cell1_meet : iter 193 6281362 = iter 193 56532257 := by
  decide +kernel
/-- Cell 2 at j = 2726: u = 7 + 2726*8 = 21815, B = 12565522, arrivals 92/157. -/
theorem cell2_arrivals :
    iter 92 12565522 = 1 ∧ iter 157 113089697 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12565522 ↔ P 113089697 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 12565522 ≠ iter k 113089697 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 2726: u = 11 + 2726*16 = 43627, B = 25129234, arrivals 120/169. -/
theorem cell3_arrivals :
    iter 120 25129234 = 1 ∧ iter 169 226163105 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 25129234 ↔ P 226163105 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 25129234 ≠ iter k 226163105 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 2726: u = 19 + 2726*32 = 87251, B = 50256658, arrivals 159/94. -/
theorem cell4_arrivals :
    iter 159 50256658 = 1 ∧ iter 94 452309921 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 50256658 ↔ P 452309921 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 50256658 ≠ iter k 452309921 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 2726: u = 3 + 2726*64 = 174467, B = 100493074, arrivals 95/95. -/
theorem cell5_arrivals :
    iter 95 100493074 = 1 ∧ iter 95 904437665 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 100493074 ↔ P 904437665 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 80, value 38. -/
theorem cell5_meet : iter 80 100493074 = iter 80 904437665 := by
  decide +kernel
/-- Cell 6 at j = 2726: u = 99 + 2726*128 = 349027, B = 201039634, arrivals 172/172. -/
theorem cell6_arrivals :
    iter 172 201039634 = 1 ∧ iter 172 1809356705 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 201039634 ↔ P 1809356705 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 60, value 323129. -/
theorem cell6_meet : iter 60 201039634 = iter 60 1809356705 := by
  decide +kernel
/-- Cell 7 at j = 2726: u = 35 + 2726*256 = 697891, B = 401985298, arrivals 162/62. -/
theorem cell7_arrivals :
    iter 162 401985298 = 1 ∧ iter 62 3617867681 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 401985298 ↔ P 3617867681 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 161, value 2. -/
theorem cell7_meet : iter 161 401985298 = iter 161 3617867681 := by
  decide +kernel
/-- Cell 8 at j = 2726: u = 419 + 2726*512 = 1396131, B = 804171538, arrivals 163/79. -/
theorem cell8_arrivals :
    iter 163 804171538 = 1 ∧ iter 79 7237543841 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 804171538 ↔ P 7237543841 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 162, value 2. -/
theorem cell8_meet : iter 162 804171538 = iter 162 7237543841 := by
  decide +kernel
/-- Cell 9 at j = 2726: u = 675 + 2726*1024 = 2792099, B = 1608249106, arrivals 102/164. -/
theorem cell9_arrivals :
    iter 102 1608249106 = 1 ∧ iter 164 14474241953 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1608249106 ↔ P 14474241953 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 163, value 2. -/
theorem cell9_meet : iter 163 1608249106 = iter 163 14474241953 := by
  decide +kernel
/-- Cell 10 at j = 2726: u = 163 + 2726*2048 = 5583011, B = 3215814418, arrivals 165/138. -/
theorem cell10_arrivals :
    iter 165 3215814418 = 1 ∧ iter 138 28942329761 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3215814418 ↔ P 28942329761 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 3215814418 ≠ iter k 28942329761 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 2726: u = 1187 + 2726*4096 = 11166883, B = 6432124690, arrivals 215/223. -/
theorem cell11_arrivals :
    iter 215 6432124690 = 1 ∧ iter 223 57889122209 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6432124690 ↔ P 57889122209 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 222, value 2. -/
theorem cell11_meet : iter 222 6432124690 = iter 222 57889122209 := by
  decide +kernel
/-- Cell 12 at j = 2726: u = 7331 + 2726*8192 = 22338723, B = 12867104530, arrivals 167/167. -/
theorem cell12_arrivals :
    iter 167 12867104530 = 1 ∧ iter 167 115803940769 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12867104530 ↔ P 115803940769 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 140, value 209. -/
theorem cell12_meet : iter 140 12867104530 = iter 140 115803940769 := by
  decide +kernel
/-- Cell 13 at j = 2726: u = 3235 + 2726*16384 = 44666019, B = 25727627026, arrivals 168/168. -/
theorem cell13_arrivals :
    iter 168 25727627026 = 1 ∧ iter 168 231548643233 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 25727627026 ↔ P 231548643233 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 132, value 1316. -/
theorem cell13_meet : iter 132 25727627026 = iter 132 231548643233 := by
  decide +kernel
/-- Cell 14 at j = 2726: u = 11427 + 2726*32768 = 89336995, B = 51458109202, arrivals 169/207. -/
theorem cell14_arrivals :
    iter 169 51458109202 = 1 ∧ iter 207 463122982817 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 51458109202 ↔ P 463122982817 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 206, value 2. -/
theorem cell14_meet : iter 206 51458109202 = iter 206 463122982817 := by
  decide +kernel
/-- Cell 16 at j = 2726: u = 27811 + 2726*131072 = 357330083, B = 205822127890, arrivals 247/247. -/
theorem cell16_arrivals :
    iter 247 205822127890 = 1 ∧ iter 247 1852399151009 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 205822127890 ↔ P 1852399151009 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 68, value 3876626. -/
theorem cell16_meet : iter 68 205822127890 = iter 68 1852399151009 := by
  decide +kernel
/-- Cell 17 at j = 2726: u = 224419 + 2726*262144 = 714828963, B = 411741482770, arrivals 145/172. -/
theorem cell17_arrivals :
    iter 145 411741482770 = 1 ∧ iter 172 3705673344929 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 411741482770 ↔ P 3705673344929 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 411741482770 ≠ iter k 3705673344929 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 2726: u = 93347 + 2726*524288 = 1429302435, B = 823278202642, arrivals 192/230. -/
theorem cell18_arrivals :
    iter 192 823278202642 = 1 ∧ iter 230 7409503823777 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 823278202642 ↔ P 7409503823777 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 229, value 2. -/
theorem cell18_meet : iter 229 823278202642 = iter 229 7409503823777 := by
  decide +kernel
/-- Cell 28 at j = 2726: u = 409824419 + 2726*452984832 = 1235246476451, B = 711501970435858, arrivals 178/300. -/
theorem cell28_arrivals :
    iter 178 711501970435858 = 1 ∧ iter 300 6403517733922721 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 711501970435858 ↔ P 6403517733922721 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 299, value 2. -/
theorem cell28_meet : iter 299 711501970435858 = iter 299 6403517733922721 := by
  decide +kernel
/-- The 6 opposite-parity cells at j = 2726: [0, 2, 3, 4, 10, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 3140434 ≠ iter k 28263905 ∧
    iter k 12565522 ≠ iter k 113089697 ∧
    iter k 25129234 ≠ iter k 226163105 ∧
    iter k 50256658 ≠ iter k 452309921 ∧
    iter k 3215814418 ≠ iter k 28942329761 ∧
    iter k 411741482770 ≠ iter k 3705673344929 :=
  ⟨cell0_never_meet k, cell2_never_meet k, cell3_never_meet k, cell4_never_meet k, cell10_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ2726
