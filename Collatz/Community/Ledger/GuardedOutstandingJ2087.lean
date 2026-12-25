set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2087.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2087, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2087 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2087.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2087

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










/-- Cell 0 at j = 2087: u = 0 + 2087*2 = 4174, B = 2404306, arrivals 118/80. -/
theorem cell0_arrivals :
    iter 118 2404306 = 1 ∧ iter 80 21638753 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2404306 ↔ P 21638753 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 117, value 2. -/
theorem cell0_meet : iter 117 2404306 = iter 117 21638753 := by
  decide +kernel
/-- Cell 1 at j = 2087: u = 1 + 2087*4 = 8349, B = 4809106, arrivals 89/97. -/
theorem cell1_arrivals :
    iter 89 4809106 = 1 ∧ iter 97 43281953 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4809106 ↔ P 43281953 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 96, value 2. -/
theorem cell1_meet : iter 96 4809106 = iter 96 43281953 := by
  decide +kernel
/-- Cell 2 at j = 2087: u = 7 + 2087*8 = 16703, B = 9621010, arrivals 155/98. -/
theorem cell2_arrivals :
    iter 155 9621010 = 1 ∧ iter 98 86589089 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9621010 ↔ P 86589089 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 9621010 ≠ iter k 86589089 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 2087: u = 11 + 2087*16 = 33403, B = 19240210, arrivals 56/194. -/
theorem cell3_arrivals :
    iter 56 19240210 = 1 ∧ iter 194 173161889 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19240210 ↔ P 173161889 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 193, value 2. -/
theorem cell3_meet : iter 193 19240210 = iter 193 173161889 := by
  decide +kernel
/-- Cell 4 at j = 2087: u = 19 + 2087*32 = 66803, B = 38478610, arrivals 84/222. -/
theorem cell4_arrivals :
    iter 84 38478610 = 1 ∧ iter 222 346307489 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 38478610 ↔ P 346307489 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 221, value 2. -/
theorem cell4_meet : iter 221 38478610 = iter 221 346307489 := by
  decide +kernel
/-- Cell 5 at j = 2087: u = 3 + 2087*64 = 133571, B = 76936978, arrivals 123/123. -/
theorem cell5_arrivals :
    iter 123 76936978 = 1 ∧ iter 123 692432801 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 76936978 ↔ P 692432801 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 49, value 28138637. -/
theorem cell5_meet : iter 49 76936978 = iter 49 692432801 := by
  decide +kernel
/-- Cell 6 at j = 2087: u = 99 + 2087*128 = 267235, B = 153927442, arrivals 102/159. -/
theorem cell6_arrivals :
    iter 102 153927442 = 1 ∧ iter 159 1385346977 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 153927442 ↔ P 1385346977 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 153927442 ≠ iter k 1385346977 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 2087: u = 35 + 2087*256 = 534307, B = 307760914, arrivals 125/125. -/
theorem cell7_arrivals :
    iter 125 307760914 = 1 ∧ iter 125 2769848225 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 307760914 ↔ P 2769848225 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 45, value 2470439. -/
theorem cell7_meet : iter 45 307760914 = iter 45 2769848225 := by
  decide +kernel
/-- Cell 8 at j = 2087: u = 419 + 2087*512 = 1068963, B = 615722770, arrivals 188/104. -/
theorem cell8_arrivals :
    iter 188 615722770 = 1 ∧ iter 104 5541504929 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 615722770 ↔ P 5541504929 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 187, value 2. -/
theorem cell8_meet : iter 187 615722770 = iter 187 5541504929 := by
  decide +kernel
/-- Cell 9 at j = 2087: u = 675 + 2087*1024 = 2137763, B = 1231351570, arrivals 162/189. -/
theorem cell9_arrivals :
    iter 162 1231351570 = 1 ∧ iter 189 11082164129 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1231351570 ↔ P 11082164129 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 1231351570 ≠ iter k 11082164129 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 2087: u = 163 + 2087*2048 = 4274339, B = 2462019346, arrivals 106/109. -/
theorem cell10_arrivals :
    iter 106 2462019346 = 1 ∧ iter 109 22158174113 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2462019346 ↔ P 22158174113 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 2462019346 ≠ iter k 22158174113 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 2087: u = 1187 + 2087*4096 = 8549539, B = 4924534546, arrivals 191/191. -/
theorem cell11_arrivals :
    iter 191 4924534546 = 1 ∧ iter 191 44320810913 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4924534546 ↔ P 44320810913 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 34, value 111052397. -/
theorem cell11_meet : iter 34 4924534546 = iter 34 44320810913 := by
  decide +kernel
/-- Cell 12 at j = 2087: u = 7331 + 2087*8192 = 17104035, B = 9851924242, arrivals 108/165. -/
theorem cell12_arrivals :
    iter 108 9851924242 = 1 ∧ iter 165 88667318177 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9851924242 ↔ P 88667318177 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 9851924242 ≠ iter k 88667318177 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 2087: u = 3235 + 2087*16384 = 34196643, B = 19697266450, arrivals 101/193. -/
theorem cell13_arrivals :
    iter 101 19697266450 = 1 ∧ iter 193 177275398049 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19697266450 ↔ P 177275398049 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 192, value 2. -/
theorem cell13_meet : iter 192 19697266450 = iter 192 177275398049 := by
  decide +kernel
/-- Cell 14 at j = 2087: u = 11427 + 2087*32768 = 68398243, B = 39397388050, arrivals 167/186. -/
theorem cell14_arrivals :
    iter 167 39397388050 = 1 ∧ iter 186 354576492449 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 39397388050 ↔ P 354576492449 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 39397388050 ≠ iter k 354576492449 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 2087: u = 27811 + 2087*131072 = 273575075, B = 157579243282, arrivals 150/150. -/
theorem cell16_arrivals :
    iter 150 157579243282 = 1 ∧ iter 150 1418213189537 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 157579243282 ↔ P 1418213189537 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 30, value 233978231. -/
theorem cell16_meet : iter 30 157579243282 = iter 30 1418213189537 := by
  decide +kernel
/-- Cell 17 at j = 2087: u = 224419 + 2087*262144 = 547318947, B = 315255713554, arrivals 162/165. -/
theorem cell17_arrivals :
    iter 162 315255713554 = 1 ∧ iter 165 2837301421985 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 315255713554 ↔ P 2837301421985 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 315255713554 ≠ iter k 2837301421985 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 2087: u = 93347 + 2087*524288 = 1094282403, B = 630306664210, arrivals 114/198. -/
theorem cell18_arrivals :
    iter 114 630306664210 = 1 ∧ iter 198 5672759977889 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 630306664210 ↔ P 5672759977889 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 197, value 2. -/
theorem cell18_meet : iter 197 630306664210 = iter 197 5672759977889 := by
  decide +kernel
/-- Cell 28 at j = 2087: u = 409824419 + 2087*452984832 = 945789168803, B = 544774561230610, arrivals 195/195. -/
theorem cell28_arrivals :
    iter 195 544774561230610 = 1 ∧ iter 195 4902971051075489 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 544774561230610 ↔ P 4902971051075489 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 52, value 102491633063. -/
theorem cell28_meet : iter 52 544774561230610 = iter 52 4902971051075489 := by
  decide +kernel
/-- The 7 opposite-parity cells at j = 2087: [2, 6, 9, 10, 12, 14, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 9621010 ≠ iter k 86589089 ∧
    iter k 153927442 ≠ iter k 1385346977 ∧
    iter k 1231351570 ≠ iter k 11082164129 ∧
    iter k 2462019346 ≠ iter k 22158174113 ∧
    iter k 9851924242 ≠ iter k 88667318177 ∧
    iter k 39397388050 ≠ iter k 354576492449 ∧
    iter k 315255713554 ≠ iter k 2837301421985 :=
  ⟨cell2_never_meet k, cell6_never_meet k, cell9_never_meet k, cell10_never_meet k, cell12_never_meet k, cell14_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ2087
