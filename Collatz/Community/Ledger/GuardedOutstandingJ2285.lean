set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2285.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2285, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2285 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2285.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2285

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










/-- Cell 0 at j = 2285: u = 0 + 2285*2 = 4570, B = 2632402, arrivals 50/115. -/
theorem cell0_arrivals :
    iter 50 2632402 = 1 ∧ iter 115 23691617 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2632402 ↔ P 23691617 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 2632402 ≠ iter k 23691617 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 2285: u = 1 + 2285*4 = 9141, B = 5265298, arrivals 97/116. -/
theorem cell1_arrivals :
    iter 97 5265298 = 1 ∧ iter 116 47387681 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5265298 ↔ P 47387681 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 5265298 ≠ iter k 47387681 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 2285: u = 7 + 2285*8 = 18287, B = 10533394, arrivals 101/117. -/
theorem cell2_arrivals :
    iter 101 10533394 = 1 ∧ iter 117 94800545 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10533394 ↔ P 94800545 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 116, value 2. -/
theorem cell2_meet : iter 116 10533394 = iter 116 94800545 := by
  decide +kernel
/-- Cell 3 at j = 2285: u = 11 + 2285*16 = 36571, B = 21064978, arrivals 88/88. -/
theorem cell3_arrivals :
    iter 88 21064978 = 1 ∧ iter 88 189584801 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 21064978 ↔ P 189584801 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 21, value 1779365. -/
theorem cell3_meet : iter 21 21064978 = iter 21 189584801 := by
  decide +kernel
/-- Cell 4 at j = 2285: u = 19 + 2285*32 = 73139, B = 42128146, arrivals 192/62. -/
theorem cell4_arrivals :
    iter 192 42128146 = 1 ∧ iter 62 379153313 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 42128146 ↔ P 379153313 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 191, value 2. -/
theorem cell4_meet : iter 191 42128146 = iter 191 379153313 := by
  decide +kernel
/-- Cell 5 at j = 2285: u = 3 + 2285*64 = 146243, B = 84236050, arrivals 128/120. -/
theorem cell5_arrivals :
    iter 128 84236050 = 1 ∧ iter 120 758124449 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 84236050 ↔ P 758124449 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 127, value 2. -/
theorem cell5_meet : iter 127 84236050 = iter 127 758124449 := by
  decide +kernel
/-- Cell 6 at j = 2285: u = 99 + 2285*128 = 292579, B = 168525586, arrivals 91/194. -/
theorem cell6_arrivals :
    iter 91 168525586 = 1 ∧ iter 194 1516730273 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 168525586 ↔ P 1516730273 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 168525586 ≠ iter k 1516730273 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 2285: u = 35 + 2285*256 = 584995, B = 336957202, arrivals 122/95. -/
theorem cell7_arrivals :
    iter 122 336957202 = 1 ∧ iter 95 3032614817 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 336957202 ↔ P 3032614817 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 336957202 ≠ iter k 3032614817 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 2285: u = 419 + 2285*512 = 1170339, B = 674115346, arrivals 123/123. -/
theorem cell8_arrivals :
    iter 123 674115346 = 1 ∧ iter 123 6067038113 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 674115346 ↔ P 6067038113 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 34, value 5067290. -/
theorem cell8_meet : iter 34 674115346 = iter 34 6067038113 := by
  decide +kernel
/-- Cell 9 at j = 2285: u = 675 + 2285*1024 = 2340515, B = 1348136722, arrivals 97/216. -/
theorem cell9_arrivals :
    iter 97 1348136722 = 1 ∧ iter 216 12133230497 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1348136722 ↔ P 12133230497 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 1348136722 ≠ iter k 12133230497 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 2285: u = 163 + 2285*2048 = 4679843, B = 2695589650, arrivals 141/225. -/
theorem cell10_arrivals :
    iter 141 2695589650 = 1 ∧ iter 225 24260306849 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2695589650 ↔ P 24260306849 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 224, value 2. -/
theorem cell10_meet : iter 224 2695589650 = iter 224 24260306849 := by
  decide +kernel
/-- Cell 11 at j = 2285: u = 1187 + 2285*4096 = 9360547, B = 5391675154, arrivals 226/142. -/
theorem cell11_arrivals :
    iter 226 5391675154 = 1 ∧ iter 142 48525076385 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5391675154 ↔ P 48525076385 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 225, value 2. -/
theorem cell11_meet : iter 225 5391675154 = iter 225 48525076385 := by
  decide +kernel
/-- Cell 12 at j = 2285: u = 7331 + 2285*8192 = 18726051, B = 10786205458, arrivals 200/227. -/
theorem cell12_arrivals :
    iter 200 10786205458 = 1 ∧ iter 227 97075849121 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10786205458 ↔ P 97075849121 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 10786205458 ≠ iter k 97075849121 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 2285: u = 3235 + 2285*16384 = 37440675, B = 21565828882, arrivals 166/144. -/
theorem cell13_arrivals :
    iter 166 21565828882 = 1 ∧ iter 144 194092459937 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 21565828882 ↔ P 194092459937 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 165, value 2. -/
theorem cell13_meet : iter 165 21565828882 = iter 165 194092459937 := by
  decide +kernel
/-- Cell 14 at j = 2285: u = 11427 + 2285*32768 = 74886307, B = 43134512914, arrivals 167/145. -/
theorem cell14_arrivals :
    iter 167 43134512914 = 1 ∧ iter 145 388210616225 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 43134512914 ↔ P 388210616225 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 166, value 2. -/
theorem cell14_meet : iter 166 43134512914 = iter 166 388210616225 := by
  decide +kernel
/-- Cell 16 at j = 2285: u = 27811 + 2285*131072 = 299527331, B = 172527742738, arrivals 115/115. -/
theorem cell16_arrivals :
    iter 115 172527742738 = 1 ∧ iter 115 1552749684641 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 172527742738 ↔ P 1552749684641 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 74, value 1370900. -/
theorem cell16_meet : iter 74 172527742738 = iter 74 1552749684641 := by
  decide +kernel
/-- Cell 17 at j = 2285: u = 224419 + 2285*262144 = 599223459, B = 345152712466, arrivals 205/132. -/
theorem cell17_arrivals :
    iter 205 345152712466 = 1 ∧ iter 132 3106374412193 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 345152712466 ↔ P 3106374412193 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 345152712466 ≠ iter k 3106374412193 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 2285: u = 93347 + 2285*524288 = 1198091427, B = 690100662034, arrivals 141/171. -/
theorem cell18_arrivals :
    iter 141 690100662034 = 1 ∧ iter 171 6210905958305 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 690100662034 ↔ P 6210905958305 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 170, value 2. -/
theorem cell18_meet : iter 170 690100662034 = iter 170 6210905958305 := by
  decide +kernel
/-- Cell 28 at j = 2285: u = 409824419 + 2285*452984832 = 1035480165539, B = 596436575350546, arrivals 154/176. -/
theorem cell28_arrivals :
    iter 154 596436575350546 = 1 ∧ iter 176 5367929178154913 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 596436575350546 ↔ P 5367929178154913 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 175, value 2. -/
theorem cell28_meet : iter 175 596436575350546 = iter 175 5367929178154913 := by
  decide +kernel
/-- The 7 opposite-parity cells at j = 2285: [0, 1, 6, 7, 9, 12, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 2632402 ≠ iter k 23691617 ∧
    iter k 5265298 ≠ iter k 47387681 ∧
    iter k 168525586 ≠ iter k 1516730273 ∧
    iter k 336957202 ≠ iter k 3032614817 ∧
    iter k 1348136722 ≠ iter k 12133230497 ∧
    iter k 10786205458 ≠ iter k 97075849121 ∧
    iter k 345152712466 ≠ iter k 3106374412193 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell6_never_meet k, cell7_never_meet k, cell9_never_meet k, cell12_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ2285
