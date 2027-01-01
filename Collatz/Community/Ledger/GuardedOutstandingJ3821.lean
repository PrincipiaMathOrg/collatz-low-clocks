set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3821.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3821, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3821 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3821.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3821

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










/-- Cell 0 at j = 3821: u = 0 + 3821*2 = 7642, B = 4401874, arrivals 62/138. -/
theorem cell0_arrivals :
    iter 62 4401874 = 1 ∧ iter 138 39616865 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4401874 ↔ P 39616865 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 137, value 2. -/
theorem cell0_meet : iter 137 4401874 = iter 137 39616865 := by
  decide +kernel
/-- Cell 1 at j = 3821: u = 1 + 3821*4 = 15285, B = 8804242, arrivals 112/101. -/
theorem cell1_arrivals :
    iter 112 8804242 = 1 ∧ iter 101 79238177 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8804242 ↔ P 79238177 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 8804242 ≠ iter k 79238177 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 3821: u = 7 + 3821*8 = 30575, B = 17611282, arrivals 113/159. -/
theorem cell2_arrivals :
    iter 113 17611282 = 1 ∧ iter 159 158501537 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17611282 ↔ P 158501537 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 158, value 2. -/
theorem cell2_meet : iter 158 17611282 = iter 158 158501537 := by
  decide +kernel
/-- Cell 3 at j = 3821: u = 11 + 3821*16 = 61147, B = 35220754, arrivals 160/160. -/
theorem cell3_arrivals :
    iter 160 35220754 = 1 ∧ iter 160 316986785 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 35220754 ↔ P 316986785 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 22, value 4462661. -/
theorem cell3_meet : iter 22 35220754 = iter 22 316986785 := by
  decide +kernel
/-- Cell 4 at j = 3821: u = 19 + 3821*32 = 122291, B = 70439698, arrivals 134/134. -/
theorem cell4_arrivals :
    iter 134 70439698 = 1 ∧ iter 134 633957281 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 70439698 ↔ P 633957281 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 74, value 15113. -/
theorem cell4_meet : iter 74 70439698 = iter 74 633957281 := by
  decide +kernel
/-- Cell 5 at j = 3821: u = 3 + 3821*64 = 244547, B = 140859154, arrivals 208/135. -/
theorem cell5_arrivals :
    iter 208 140859154 = 1 ∧ iter 135 1267732385 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 140859154 ↔ P 1267732385 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 140859154 ≠ iter k 1267732385 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 3821: u = 99 + 3821*128 = 489187, B = 281771794, arrivals 209/209. -/
theorem cell6_arrivals :
    iter 209 281771794 = 1 ∧ iter 209 2535946145 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 281771794 ↔ P 2535946145 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 52, value 1431308. -/
theorem cell6_meet : iter 52 281771794 = iter 52 2535946145 := by
  decide +kernel
/-- Cell 7 at j = 3821: u = 35 + 3821*256 = 978211, B = 563449618, arrivals 107/145. -/
theorem cell7_arrivals :
    iter 107 563449618 = 1 ∧ iter 145 5071046561 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 563449618 ↔ P 5071046561 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 144, value 2. -/
theorem cell7_meet : iter 144 563449618 = iter 144 5071046561 := by
  decide +kernel
/-- Cell 8 at j = 3821: u = 419 + 3821*512 = 1956771, B = 1127100178, arrivals 165/119. -/
theorem cell8_arrivals :
    iter 165 1127100178 = 1 ∧ iter 119 10143901601 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1127100178 ↔ P 10143901601 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 164, value 2. -/
theorem cell8_meet : iter 164 1127100178 = iter 164 10143901601 := by
  decide +kernel
/-- Cell 9 at j = 3821: u = 675 + 3821*1024 = 3913379, B = 2254106386, arrivals 147/155. -/
theorem cell9_arrivals :
    iter 147 2254106386 = 1 ∧ iter 155 20286957473 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2254106386 ↔ P 20286957473 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 154, value 2. -/
theorem cell9_meet : iter 154 2254106386 = iter 154 20286957473 := by
  decide +kernel
/-- Cell 10 at j = 3821: u = 163 + 3821*2048 = 7825571, B = 4507528978, arrivals 213/156. -/
theorem cell10_arrivals :
    iter 213 4507528978 = 1 ∧ iter 156 40567760801 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4507528978 ↔ P 40567760801 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 4507528978 ≠ iter k 40567760801 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 3821: u = 1187 + 3821*4096 = 15652003, B = 9015553810, arrivals 214/111. -/
theorem cell11_arrivals :
    iter 214 9015553810 = 1 ∧ iter 111 81139984289 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9015553810 ↔ P 81139984289 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 9015553810 ≠ iter k 81139984289 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 3821: u = 7331 + 3821*8192 = 31308963, B = 18033962770, arrivals 169/169. -/
theorem cell12_arrivals :
    iter 169 18033962770 = 1 ∧ iter 169 162305664929 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18033962770 ↔ P 162305664929 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 51, value 2261891. -/
theorem cell12_meet : iter 51 18033962770 = iter 51 162305664929 := by
  decide +kernel
/-- Cell 13 at j = 3821: u = 3235 + 3821*16384 = 62606499, B = 36061343506, arrivals 113/208. -/
theorem cell13_arrivals :
    iter 113 36061343506 = 1 ∧ iter 208 324552091553 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 36061343506 ↔ P 324552091553 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 36061343506 ≠ iter k 324552091553 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 3821: u = 11427 + 3821*32768 = 125217955, B = 72125542162, arrivals 217/160. -/
theorem cell14_arrivals :
    iter 217 72125542162 = 1 ∧ iter 160 649129879457 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 72125542162 ↔ P 649129879457 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 72125542162 ≠ iter k 649129879457 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 3821: u = 27811 + 3821*131072 = 500853923, B = 288491859730, arrivals 146/146. -/
theorem cell16_arrivals :
    iter 146 288491859730 = 1 ∧ iter 146 2596426737569 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 288491859730 ↔ P 2596426737569 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 34, value 80317703. -/
theorem cell16_meet : iter 34 288491859730 = iter 34 2596426737569 := by
  decide +kernel
/-- Cell 17 at j = 3821: u = 224419 + 3821*262144 = 1001876643, B = 577080946450, arrivals 174/174. -/
theorem cell17_arrivals :
    iter 174 577080946450 = 1 ∧ iter 174 5193728518049 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 577080946450 ↔ P 5193728518049 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 97, value 1196. -/
theorem cell17_meet : iter 97 577080946450 = iter 97 5193728518049 := by
  decide +kernel
/-- Cell 18 at j = 3821: u = 93347 + 3821*524288 = 2003397795, B = 1153957130002, arrivals 202/202. -/
theorem cell18_arrivals :
    iter 202 1153957130002 = 1 ∧ iter 202 10385614170017 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1153957130002 ↔ P 10385614170017 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 180, value 533. -/
theorem cell18_meet : iter 180 1153957130002 = iter 180 10385614170017 := by
  decide +kernel
/-- Cell 28 at j = 3821: u = 409824419 + 3821*452984832 = 1731264867491, B = 997208563674898, arrivals 226/226. -/
theorem cell28_arrivals :
    iter 226 997208563674898 = 1 ∧ iter 226 8974877073074081 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 997208563674898 ↔ P 8974877073074081 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 104, value 3921812. -/
theorem cell28_meet : iter 104 997208563674898 = iter 104 8974877073074081 := by
  decide +kernel
/-- The 6 opposite-parity cells at j = 3821: [1, 5, 10, 11, 13, 14]. -/
theorem never_meet_cells (k : Nat) :
    iter k 8804242 ≠ iter k 79238177 ∧
    iter k 140859154 ≠ iter k 1267732385 ∧
    iter k 4507528978 ≠ iter k 40567760801 ∧
    iter k 9015553810 ≠ iter k 81139984289 ∧
    iter k 36061343506 ≠ iter k 324552091553 ∧
    iter k 72125542162 ≠ iter k 649129879457 :=
  ⟨cell1_never_meet k, cell5_never_meet k, cell10_never_meet k, cell11_never_meet k, cell13_never_meet k, cell14_never_meet k⟩

end GuardedOutstandingJ3821
